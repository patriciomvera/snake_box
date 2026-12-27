import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s37883 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3227925) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 9150422815860589019164) (lf 125906229469349) (lf 125906229469349)) (node (lf 15302459524) (lf 129754385449002) (lf 15302459524) (lf 15302459524)) (node (lf 1908841) (lf 8191345245313766752282) (lf 1908841) (lf 1908841))) (node (node (lf 11745222791) (lf 3227993) (lf 11745222791) (lf 11745222791)) (node (lf 499757) (lf 8412724196293774934056) (lf 499757) (lf 499757)) (node (lf 184724396580942) (lf 9445372551661757775880) (lf 184724396580942) (lf 184724396580942)) (node (lf 1144045712696787118) (lf 891802890870800420) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10404368998033204142098) (lf 864783496760524840) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1564823) (lf 1008916280579457088) (lf 1564823) (lf 1564823)) (node (lf 53332555767837) (lf 8191345235418162102280) (lf 53332555767837) (lf 53332555767837)) (node (lf 141303956283625) (lf 1062971565098647594) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 122606218076303) (lf 900815593186639896) (lf 122606218076303) (lf 122606218076303)) (node (lf 103916399665325) (lf 1062947927477813256) (lf 103916399665325) (lf 103916399665325)) (node (lf 8657838161) (lf 9445624756539425865742) (lf 8657838161) (lf 8657838161)) (node (lf 9445881521099734106334) (lf 8781695128555888640080) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 729663413244969092) (lf 3244321) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 88859811084653856798556166) (lf 8265096193911231774748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575865442438) (lf 1044943977214443590) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 128108608430249) (lf 7305649331493499338784) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (node (lf 61026049810447) (lf 8264979109117012951084) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832804051) (lf 7305631303900850290696) (lf 14832804051) (lf 14832804051)) (node (lf 893009) (lf 8707755005684329529380) (lf 893009) (lf 893009))) (node (node (lf 51129505521691) (lf 1135012668542779456) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622745) (lf 9372062987713613070400) (lf 12416622745) (lf 12416622745)) (node (lf 139103053717661) (lf 693632410759413774) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114816731) (lf 8707800054874742849596) (lf 17114816731) (lf 17114816731))) (node (node (lf 35736342732825) (lf 7896161310237346398232) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808194401697964) (lf 1112503466699915278) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9445746397716005126304) (lf 8707908115977032499214) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658067577) (lf 8781695136252470034526) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 11208351879) (lf 11208351879)) (node (lf 89464347826474012186542088) (lf 9297933719155262193694) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 876635) (lf 1062963873282097232) (lf 876635) (lf 876635)) (node (lf 15906726115) (lf 1153009474127347744) (lf 15906726115) (lf 15906726115))) (node (node (lf 2080563219) (lf 3539325) (lf 2080563219) (lf 2080563219)) (node (lf 532521) (lf 8265096202707324796972) (lf 532521) (lf 532521)) (node (lf 8120885333) (lf 8781388844198808289288) (lf 8120885333) (lf 8120885333)) (node (lf 2056403) (lf 8781650068370359042084) (lf 2056403) (lf 2056403))) (node (node (lf 6241624093) (lf 7084252369413516525592) (lf 6241624093) (lf 6241624093)) (node (lf 855787295844221082) (lf 1144050658216755320) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105784551419033653416149022) (lf 8781370833098833657870) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139105067180221) (lf 9445795918614033694780) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10805813401) (lf 7895918118056491204636) (lf 10805813401) (lf 10805813401)) (node (lf 17114341567) (lf 1062947928685772826) (lf 17114341567) (lf 17114341567)) (node (lf 128108474425509) (lf 7305649328194964455450) (lf 128108474425509) (lf 128108474425509)) (lf 141304224751841))) (node (node (node (lf 13490135177) (lf 3522881) (lf 13490135177) (lf 13490135177)) (node (lf 10994736881380318609451) (lf 900822191330246696) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 5302181903) (lf 1071986461069115443) (lf 5302181903) (lf 5302181903)) (node (lf 130307833233580) (lf 8707800039481580060704) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 204809) (lf 774704902311346204) (lf 204809) (lf 204809)) (node (lf 134702859460773) (lf 8264979113515059462196) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241869907) (lf 8707709954294892953608) (lf 6241869907) (lf 6241869907)) (node (lf 16980549845) (lf 1044943972181000234) (lf 16980549845) (lf 16980549845))) (node (node (lf 52231030448159) (lf 7822176175558769311768) (lf 52231030448159) (lf 52231030448159)) (node (lf 35738221977645) (lf 806229004821676040) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371950412022486253726) (lf 1071934784022069262) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9335178535360133824700) (lf 8707908146763358076998) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1017911383462019235) (lf 7822194192156302082076) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197744801) (lf 1062947929088426016) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731273482311) (lf 8191201130125690634266) (lf 57731273482311) (lf 57731273482311)) (lf 3227913)))) (node (node (node (node (lf 548899) (lf 3162395) (lf 548899) (lf 548899)) (node (lf 125906229436549) (lf 7822284264148849655836) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504854511682) (lf 936852084572684348) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8121032807) (lf 9445723842328297963546) (lf 8121032807) (lf 8121032807))) (node (node (lf 7600842271574514024582) (lf 3244381) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7315234853) (lf 8486529186987256873000) (lf 7315234853) (lf 7315234853)) (node (lf 14430150867) (lf 6936669400828223897608) (lf 14430150867) (lf 14430150867)) (node (lf 8657952877) (lf 1044925280483098660) (lf 8657952877) (lf 8657952877))) (node (node (lf 120407194837147) (lf 1116985075893731368) (lf 120407194837147) (lf 120407194837147)) (node (lf 2023575) (lf 8265096213702441074752) (lf 2023575) (lf 2023575)) (node (lf 12839366271999406669852) (lf 9445723832432693313544) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153058410315284664) (lf 1153049056546455594) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8191075032088930599054) (lf 8264979098121896673304) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100906021037) (lf 1112519958971924488) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345490653) (lf 8707800029585975410702) (lf 141302345490653) (lf 141302345490653)) (node (lf 9408965512754617893054) (lf 9445804936808404729936) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1105927) (lf 3195173) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 9298167905236374257692) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035271) (lf 1112519963132674118) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425608) (lf 8560027928508030550048) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 945853788618670227) (lf 3252619) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 130854635823270) (lf 7896071249239915102252) (lf 130854635823270) (lf 130854635823270)) (node (lf 6376054855) (lf 8560009900915381501960) (lf 6376054855) (lf 6376054855)) (node (lf 1007733) (lf 8191291207615796346916) (lf 1007733) (lf 1007733))) (node (node (lf 4093878299) (lf 139651399639166) (lf 4093878299) (lf 4093878299)) (node (lf 16711688377) (lf 1035945575461994582) (lf 16711688377) (lf 16711688377)) (node (lf 1135028616763703452) (lf 8117261024846317568014) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9372081034554964132026) (lf 8560280145480326545468) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10625612834976808796184) (lf 9150548914451132366872) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298023808193998979228) (lf 1044933529370951694) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772459235) (lf 9445795893325266255886) (lf 15772459235) (lf 15772459235)) (node (lf 8658067521) (lf 9445804944504986124382) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 7305658333200028598407) (lf 3408183) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168319113) (lf 1144024267119116318) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695883) (lf 1071971072536854608) (lf 1695883) (lf 1695883)) (node (lf 1126030764565946594) (lf 8560136014899087638560) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10268893319) (lf 3441023) (lf 10268893319) (lf 10268893319)) (node (lf 417827) (lf 8265105209906579554348) (lf 417827) (lf 417827)) (node (lf 8120885273) (lf 936823494652805128) (lf 8120885273) (lf 8120885273)) (node (lf 1728691) (lf 9445777891021384646692) (lf 1728691) (lf 1728691))) (node (node (lf 121508719763613) (lf 8412417942723020161048) (lf 121508719763613) (lf 121508719763613)) (node (lf 1126004372998078618) (lf 9150593983432754987092) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862871) (lf 8117306060842591354894) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224719037) (lf 8560226107782356140102) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12953329817) (lf 6420223628153316507676) (lf 12953329817) (lf 12953329817)) (node (lf 12819226783) (lf 135800423792672) (lf 12819226783) (lf 12819226783)) (node (lf 134706081112293) (lf 8781388854094412939290) (lf 134706081112293) (lf 134706081112293)) (lf 1157564759124410592))) (node (node (node (lf 1171595) (lf 3227975) (lf 1171595) (lf 1171595)) (node (lf 4094009387) (lf 9150449844055423057960) (lf 4094009387) (lf 4094009387)) (node (lf 14027448519) (lf 5682236760618164142088) (lf 14027448519) (lf 14027448519)) (node (lf 1957999) (lf 8707854082677108604960) (lf 1957999) (lf 1957999))) (node (node (lf 101715631349897) (lf 864776894858919964) (lf 101715631349897) (lf 101715631349897)) (node (lf 1098979476296319140) (lf 8265006135112823734324) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967087323) (lf 8117459179931387346952) (lf 14967087323) (lf 14967087323)) (node (lf 16443416757) (lf 990906273405468714) (lf 16443416757) (lf 16443416757))) (node (node (lf 86441664369572614550765582) (lf 8486258962213521129496) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723839311917) (lf 806234502379896840) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010329693) (lf 8117414147233648443406) (lf 70925010329693) (lf 70925010329693)) (node (lf 115457138711704186634747998) (lf 9445795924111591833670) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 55528894341157) (lf 9150359765465805717532) (lf 55528894341157) (lf 55528894341157)) (node (lf 869299194305118368) (lf 891811143516471332) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 131407277777123) (lf 7674737332057157451802) (lf 131407277777123) (lf 131407277777123)) (lf 3195149)))) (node (node (node (node (lf 1204357) (lf 3293467) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 9150449837458353291292) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 1062952878165819452) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258153) (lf 9445732849527552720922) (lf 7047258153) (lf 7047258153))) (node (node (lf 14027071625) (lf 3211615) (lf 14027071625) (lf 14027071625)) (node (lf 15839232173) (lf 6862999537914772619308) (lf 15839232173) (lf 15839232173)) (node (lf 14430134419) (lf 8191047997842755108872) (lf 14430134419) (lf 14430134419)) (node (lf 909417) (lf 8191201135623248773156) (lf 909417) (lf 909417))) (node (node (lf 8043492070650799079562) (lf 109962706640940) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3825639449) (lf 9150548936441364922432) (lf 3825639449) (lf 3825639449)) (node (lf 123709890978005) (lf 9445732839631948070920) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615723) (lf 8191246184813662093372) (lf 8389615723) (lf 8389615723))) (node (node (lf 8191210140077751713934) (lf 8265006119719660945432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557073053) (lf 1112473779885522958) (lf 106115557073053) (lf 106115557073053)) (node (lf 141302345490593) (lf 8560280120191559106574) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023841377) (lf 9445732885811436437596) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4764803079) (lf 3162407) (lf 4764803079) (lf 4764803079)) (node (lf 15503581351) (lf 9298275991627431346204) (lf 15503581351) (lf 15503581351)) (node (lf 14027399305) (lf 999913478498795600) (lf 14027399305) (lf 14027399305)) (node (lf 1117020816129196200) (lf 846764694902751264) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5704687641) (lf 3449251) (lf 5704687641) (lf 5704687641)) (node (lf 3154485289) (lf 9371810775139363586092) (lf 3154485289) (lf 3154485289)) (node (lf 122609976631447) (lf 738665108498317320) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007267) (lf 9445669804630327558180) (lf 2007267) (lf 2007267))) (node (node (lf 4093911069) (lf 1117015862219309152) (lf 4093911069) (lf 4093911069)) (node (lf 9150449853405299277976) (lf 1117015866312949856) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701911) (lf 8781343811501069385742) (lf 69825498701911) (lf 69825498701911)) (node (lf 68726792364093) (lf 8560289152679581302844) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10625756967207516209176) (lf 9298167903037351002136) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592287) (lf 806232304564568090) (lf 4362592287) (lf 4362592287)) (node (lf 15772442787) (lf 7305631313796454940698) (lf 15772442787) (lf 15772442787)) (node (lf 70926620958785) (lf 9445804952201567518828) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 145137145552902) (lf 3178813) (lf 145137145552902) (lf 145137145552902)) (node (lf 828755251310133384) (lf 6641602578033813061672) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128657491869834) (lf 1062970470351863900) (lf 128657491869834) (lf 128657491869834)) (node (lf 7315693613) (lf 8117459193125526880288) (lf 7315693613) (lf 7315693613))) (node (node (lf 10671546503) (lf 837753102903230488) (lf 10671546503) (lf 10671546503)) (node (lf 1466531) (lf 9298167914032467279916) (lf 1466531) (lf 1466531)) (node (lf 8120967193) (lf 1062924286098227208) (lf 8120967193) (lf 8120967193)) (node (lf 8121131061) (lf 891816085010481194) (lf 8121131061) (lf 8121131061))) (node (node (lf 120958896808090) (lf 9371648634557661675544) (lf 120958896808090) (lf 120958896808090)) (node (lf 35738222026781) (lf 9150621006130030886998) (lf 35738222026781) (lf 35738222026781)) (node (lf 122610245099679) (lf 8781388847497343172622) (lf 122610245099679) (lf 122610245099679)) (node (lf 139104664527069) (lf 8191345269503022563398) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8265006124671624773784) (lf 8412471988117571960860) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592289) (lf 936847139521822752) (lf 4362592289) (lf 4362592289)) (node (lf 134705812644005) (lf 990876586591207450) (lf 134705812644005) (lf 134705812644005)) (lf 1157564758855778496))) (node (node (node (lf 17985536028) (lf 3244363) (lf 17985536028) (lf 17985536028)) (node (lf 3020251173) (lf 1117002670025932840) (lf 3020251173) (lf 3020251173)) (node (lf 14966972615) (lf 6936615357632695353352) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485287) (lf 8781650066171335786528) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 101165338640520) (lf 1008892087766876188) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564857) (lf 9298167918430513791028) (lf 1564857) (lf 1564857)) (node (lf 14967070931) (lf 8781541966586139164680) (lf 14967070931) (lf 14967070931)) (node (lf 2089207) (lf 1071971067906097194) (lf 2089207) (lf 2089207))) (node (node (lf 122606352326811) (lf 7084324427007554584600) (lf 122606352326811) (lf 122606352326811)) (node (lf 95507501207548606221221916) (lf 936847137911209992) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6510338081) (lf 8781496933888400261134) (lf 6510338081) (lf 6510338081)) (node (lf 141304358985967) (lf 8707854109065387671632) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10773348927599370633253) (lf 6862999529118679597084) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1153027620096901280) (lf 1112503468176310308) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 128108608413863) (lf 8707755000186771390490) (lf 128108608413863) (lf 128108608413863)) (lf 3326221)))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 1335431) (lf 1335431)) (node (lf 2751782947) (lf 1008916278163537948) (lf 2751782947) (lf 2751782947)) (node (lf 1035945575865450695) (lf 936857586157355078) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 128108608659657) (lf 8781713113267584204826) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 13959954568) (lf 3342687) (lf 13959954568) (lf 13959954568)) (node (lf 4228243499) (lf 8264952087519248678956) (lf 4228243499) (lf 4228243499)) (node (lf 6241820755) (lf 9445426594857286320136) (lf 6241820755) (lf 6241820755)) (node (lf 8657936489) (lf 7674737337554715590692) (lf 8657936489) (lf 8657936489))) (node (node (lf 1286173) (lf 864793392365174842) (lf 1286173) (lf 1286173)) (node (lf 3825541145) (lf 9150593972437638709312) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766813) (lf 8781713103371979554824) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599019) (lf 9445624781828193304636) (lf 16980599019) (lf 16980599019))) (node (node (lf 53328528793629) (lf 1008916277895102488) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100905971885) (lf 1112497969141694478) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345375905) (lf 8560289127390813863950) (lf 141302345375905) (lf 141302345375905)) (node (lf 70927023808577) (lf 8781713149551467921500) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 10134560903) (lf 3244331) (lf 10134560903) (lf 10134560903)) (node (lf 2751766537) (lf 6420241643651337650206) (lf 2751766537) (lf 2751766537)) (node (lf 745551) (lf 1044949474772582480) (lf 745551) (lf 745551)) (node (lf 8255283307) (lf 999887084515049504) (lf 8255283307) (lf 8255283307))) (node (node (lf 1243039680132481042) (lf 3219847) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 532527) (lf 1117002670294368300) (lf 532527) (lf 532527)) (node (lf 1108003719927611542) (lf 8117306057544056471560) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023651) (lf 8781641061171104284708) (lf 2023651) (lf 2023651))) (node (node (lf 51131384602653) (lf 6198808653873847435288) (lf 51131384602653) (lf 51131384602653)) (node (lf 94905178124558541550665770) (lf 1144039663100477540) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701855) (lf 8117288046444081840142) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792886373586534460) (lf 8707908141265799938108) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10805829785) (lf 6346391615862070296604) (lf 10805829785) (lf 10805829785)) (node (lf 8523341855) (lf 1112503467505221658) (lf 8523341855) (lf 8523341855)) (node (lf 59930430971941) (lf 8707583863400931000346) (lf 59930430971941) (lf 59930430971941)) (lf 141304359002305))) (node (node (node (lf 10268778631) (lf 3375425) (lf 10268778631) (lf 10268778631)) (node (lf 1044936279962468488) (lf 7895981175048344272936) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7449747535) (lf 1112518865902731368) (lf 7449747535) (lf 7449747535)) (node (lf 130307900350637) (lf 8781541979780278698016) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1253401) (lf 1008889888743620632) (lf 1253401) (lf 1253401)) (node (lf 4094074917) (lf 9372080991117006307372) (lf 4094074917) (lf 4094074917)) (node (lf 1549304248956272664) (lf 7674692286165279014920) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16712114405) (lf 1071960072789655594) (lf 16712114405) (lf 16712114405))) (node (node (lf 52229017165851) (lf 8264852997332330070040) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860085) (lf 9150621013826612281444) (lf 68723570860085) (lf 68723570860085)) (node (lf 8265145767599913156766) (lf 936826793187688462) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872513900345131228) (lf 9445723866517553774662) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6644080675) (lf 6641602571436743295004) (lf 6644080675) (lf 6644080675)) (node (lf 8657575969) (lf 999897534305124384) (lf 8657575969) (lf 8657575969)) (node (lf 15906676901) (lf 1071941381091835930) (lf 15906676901) (lf 15906676901)) (lf 3318163))) (node (node (node (lf 1216014782356905990) (lf 3178833) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 7315234859) (lf 9150539916047970631720) (lf 7315234859) (lf 7315234859)) (node (lf 14966972559) (lf 8190993954647226564616) (lf 14966972559) (lf 14966972559)) (node (lf 140203773255855) (lf 9445777888822361391136) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 32437673631771) (lf 864777999202385950) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564851) (lf 9298023806540972556346) (lf 1564851) (lf 1564851)) (node (lf 16846119067) (lf 8560226073697495678984) (lf 16846119067) (lf 16846119067)) (node (lf 8121131113) (lf 1062970465587003434) (lf 8121131113) (lf 8121131113))) (node (node (lf 122606352326799) (lf 8264916047727113371672) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557187765) (lf 999897532694511624) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510321697) (lf 8191246159524894654478) (lf 6510321697) (lf 6510321697)) (node (lf 141304358887615) (lf 8707863116264642429008) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125905692565667) (lf 9297969746852769595420) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369576581) (lf 1071946878650048548) (lf 15369576581) (lf 15369576581)) (node (lf 9076870068535266394278) (lf 8560226083593100328986) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260687))))) (node (node (node (node (node (lf 286727) (lf 3277077) (lf 286727) (lf 286727)) (node (lf 125905424130181) (lf 9297996768450533867548) (lf 125905424130181) (lf 125905424130181)) (node (lf 125358554284164) (lf 130849266098218) (lf 125358554284164) (lf 125358554284164)) (node (lf 7047274597) (lf 8560280126788628873242) (lf 7047274597) (lf 7047274597))) (node (node (lf 13892706439) (lf 3277145) (lf 13892706439) (lf 13892706439)) (node (lf 7315365933) (lf 8486511172588747358248) (lf 7315365933) (lf 7315365933)) (node (lf 15101206735) (lf 5903651732698609958920) (lf 15101206735) (lf 15101206735)) (node (lf 1144045712428351662) (lf 936838887815594020) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10404369013426501156891) (lf 109962438205480) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 2023615) (lf 1117002671636545600) (lf 2023615) (lf 2023615)) (node (lf 68725987057693) (lf 8560280116893024223240) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956185273) (lf 1071978764487606314) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122606218043535) (lf 7084360455804573614104) (lf 122606218043535) (lf 122606218043535)) (node (lf 103916399665309) (lf 1112518859460280328) (lf 103916399665309) (lf 103916399665309)) (node (lf 6510223393) (lf 8117504219226196017166) (lf 6510223393) (lf 6510223393)) (node (lf 9445881521099734106302) (lf 9445777915210640457808) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11074084997) (lf 3277089) (lf 11074084997) (lf 11074084997)) (node (lf 11342766243) (lf 8265105201110486532124) (lf 11342766243) (lf 11342766243)) (node (lf 14027399367) (lf 1112516664597741638) (lf 14027399367) (lf 14027399367)) (node (lf 136904835899593) (lf 7674584212968361459744) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (node (lf 131403384938639) (lf 9297996777246626889772) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443482325) (lf 7674566185375712411656) (lf 16443482325) (lf 16443482325)) (node (lf 1056873) (lf 8781541981979301953572) (lf 1056873) (lf 1056873))) (node (node (lf 237595) (lf 117661167083606) (lf 237595) (lf 237595)) (node (lf 16711622837) (lf 9372081002112122585152) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266232520916) (lf 6936669404126758780942) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17114816699) (lf 8781587031169715273788) (lf 17114816699) (lf 17114816699))) (node (node (lf 53328528777241) (lf 8265096191712208519192) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298023808194401697948) (lf 990890333842407438) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1153045214564843680) (lf 8781695092272004923406) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 70926889590881) (lf 9445777922907221852254) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13355835527) (lf 3424565) (lf 13355835527) (lf 13355835527)) (node (lf 92919941079177) (lf 9371720695450234617886) (lf 92919941079177) (lf 92919941079177)) (node (lf 1486246157188972610) (lf 1062963869255565392) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16846266603) (lf 7674692299359418548256) (lf 16846266603) (lf 16846266603))) (node (node (lf 84023517438318590189256710) (lf 3359103) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1369129474180087848) (lf 9150539918246993887276) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 5839167513) (lf 9445471630853560107016) (lf 5839167513) (lf 5839167513)) (node (lf 2056371) (lf 9445732855025110859812) (lf 2056371) (lf 2056371))) (node (node (lf 103914654638235) (lf 900805697581842456) (lf 103914654638235) (lf 103914654638235)) (node (lf 1126004373065261234) (lf 1144052857240010876) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105785658228184424664186910) (lf 9445453619753585475598) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 139105067049149) (lf 9445804925813288452156) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 123705863938201) (lf 8264852999531353325596) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325103) (lf 1112518860668239898) (lf 12819325103) (lf 12819325103)) (node (lf 15906676963) (lf 7674584209669826576410) (lf 15906676963) (lf 15906676963)) (lf 141304224751809))) (node (node (node (lf 13490266249) (lf 3547567) (lf 13490266249) (lf 13490266249)) (node (lf 10994736881380184383522) (lf 7822284270745919422504) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 7449862223) (lf 1071986465699643500) (lf 7449862223) (lf 7449862223)) (node (lf 138554371817644) (lf 8781587015776552484896) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 2214797321) (lf 783712106397941788) (lf 2214797321) (lf 2214797321)) (node (lf 846777897163571364) (lf 9297996781644673400884) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8255152219) (lf 8781496930589865377800) (lf 8255152219) (lf 8255152219)) (node (lf 16980549813) (lf 1062958370958917674) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882915343) (lf 7895963151853741735960) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221977629) (lf 1112473779482869768) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843297) (lf 1152999578522697742) (lf 1843297) (lf 1843297)) (node (lf 9445872510601273245884) (lf 8781695123058330501190) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1351717) (lf 7895981168451274506268) (lf 1351717) (lf 1351717)) (node (lf 106115557171361) (lf 1112518861070893088) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029942616135) (lf 8560136011600552755226) (lf 61029942616135) (lf 61029942616135)) (lf 3260681)))) (node (node (node (node (lf 1161964990027153414) (lf 3195163) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 6641602578041397330052) (lf 7896071240443822080028) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027664488512300269574) (lf 1112503469786923068) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274537) (lf 8560289133987883630618) (lf 7047274537) (lf 7047274537))) (node (node (lf 10805698697) (lf 3277149) (lf 10805698697) (lf 10805698697)) (node (lf 130304812884133) (lf 9150611973642008690728) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698586323) (lf 7305604282303086018568) (lf 14698586323) (lf 14698586323)) (node (lf 909421) (lf 1062939679261016100) (lf 909421) (lf 909421))) (node (node (lf 120407060603027) (lf 783720902490964012) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361316282518) (lf 8486457142587358347328) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441861148) (lf 8560289124092278980616) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1121531563521933496) (lf 1071986461069115434) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8191210140627843104918) (lf 900825488791437336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100906021021) (lf 1153019920025387016) (lf 139100906021021) (lf 139100906021021)) (node (lf 123710025212065) (lf 8781587005880947834894) (lf 123710025212065) (lf 123710025212065)) (node (lf 2105473) (lf 8560289170271767347292) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 1006706695) (lf 1006706695)) (node (lf 11745419427) (lf 9371954881531346681884) (lf 11745419427) (lf 11745419427)) (node (lf 114912455614601) (lf 990906279244038224) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117020816129425576) (lf 8707601881097975398432) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3556974611) (lf 3375481) (lf 3556974611) (lf 3556974611)) (node (lf 130853629116558) (lf 8265006130714777223212) (lf 130853629116558) (lf 130853629116558)) (node (lf 5839052823) (lf 8707583853505326350344) (lf 5839052823) (lf 5839052823)) (node (lf 111830139851395718072385586) (lf 8560226089090658467876) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6241361947) (lf 1008922874092453972) (lf 6241361947) (lf 6241361947)) (node (lf 12416524441) (lf 1117010368754810966) (lf 12416524441) (lf 12416524441)) (node (lf 1135030266232471708) (lf 8191048001141289992206) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2072701) (lf 8707854098070271393852) (lf 2072701) (lf 2072701))) (node (node (lf 10625756950164884652056) (lf 8412724187497681911832) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1564735) (lf 1112516660839645198) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 9445804900524521013262) (lf 15369789603) (lf 15369789603)) (node (lf 70926889394241) (lf 8781713156148537688168) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 7896161313535881281566) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925339) (lf 1112519963803762768) (lf 1925339) (lf 1925339)) (node (lf 1941613) (lf 8707709967489032486944) (lf 1941613) (lf 1941613))) (node (node (lf 14429659287) (lf 3506559) (lf 14429659287) (lf 14429659287)) (node (lf 417811) (lf 9150548925446248644652) (lf 417811) (lf 417811)) (node (lf 8120967253) (lf 990866690986557448) (lf 8120967253) (lf 8120967253)) (node (lf 9224480056518695862450) (lf 8781713118765142343716) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 103364831715482) (lf 8486204919017992585240) (lf 103364831715482) (lf 103364831715482)) (node (lf 1548349) (lf 9371954912317672259668) (lf 1548349) (lf 1548349)) (node (lf 123710025162911) (lf 8191093037137563779086) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224653533) (lf 8707800060372300988486) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15100813465) (lf 7084306414808068325404) (lf 15100813465) (lf 15100813465)) (node (lf 17114325167) (lf 1112492472791433248) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 846761396367867930) (lf 15906709733) (lf 15906709733)) (lf 1157564759124410560))) (node (node (node (lf 1269899) (lf 3260743) (lf 1269899) (lf 1269899)) (node (lf 368683) (lf 963880282695057448) (lf 368683) (lf 368683)) (node (lf 14966989007) (lf 5903597689503081414664) (lf 14966989007) (lf 14966989007)) (node (lf 8523735147) (lf 8781641058972081029152) (lf 8523735147) (lf 8523735147))) (node (node (lf 828750302635278472) (lf 109961632899100) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1098981675319574692) (lf 9298023803242437673012) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14832853203) (lf 8191246156226359771144) (lf 14832853203) (lf 14832853203)) (node (lf 991351) (lf 999913472794427434) (lf 991351) (lf 991351))) (node (node (lf 86441664369572064459407374) (lf 9150341748868272947224) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723839311901) (lf 98415417835528) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332690051105) (lf 8191201123528620867598) (lf 53332690051105) (lf 53332690051105)) (node (lf 115457138711704186634747966) (lf 9445804931310846591046) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10773132750418941878306) (lf 9297933718055750565916) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1153027620231151800) (lf 936838887815667748) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108608643271) (lf 8117459189826991996954) (lf 128108608643271) (lf 128108608643271)) (lf 3244301)))) (node (node (node (node (lf 1335429) (lf 3326235) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 9298023790048298139676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497927) (lf 1112518862949941308) (lf 118210990497927) (lf 118210990497927)) (node (lf 66527500738601) (lf 8707908122574102265882) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10738581640) (lf 3244383) (lf 10738581640) (lf 10738581640)) (node (lf 129754989961380) (lf 7084360466799689891884) (lf 129754989961380) (lf 129754989961380)) (node (lf 14698569875) (lf 8559982879317617229832) (lf 14698569875) (lf 14698569875)) (node (lf 8657952849) (lf 8560136017098110894116) (lf 8657952849) (lf 8657952849))) (node (node (lf 8043618172539944263818) (lf 1008900883859898412) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120639541) (lf 9298122889031309770816) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218715) (lf 8707908112678497615880) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615675) (lf 8560181066288524214332) (lf 8389615675) (lf 8389615675))) (node (node (lf 1318945) (lf 8412580072309605793816) (lf 1318945) (lf 1318945)) (node (lf 139101174472877) (lf 806232303759261710) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345474257) (lf 8707854072781503954958) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023841345) (lf 8707908158857985982556) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4764852231) (lf 3457321) (lf 4764852231) (lf 4764852231)) (node (lf 1384489) (lf 9372062967922403770396) (lf 1384489) (lf 1384489)) (node (lf 15638012041) (lf 999913474472263760) (lf 15638012041) (lf 15638012041)) (node (lf 1117020815994978472) (lf 891800691847544864) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5704687645) (lf 3473785) (lf 5704687645) (lf 5704687645)) (node (lf 385069) (lf 963880282963492908) (lf 385069) (lf 385069)) (node (lf 122609976533143) (lf 6936714436824497684488) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007251) (lf 8191345250811324891172) (lf 2007251) (lf 2007251))) (node (node (lf 6241394717) (lf 1135030260728823904) (lf 6241394717) (lf 6241394717)) (node (lf 1531963) (lf 1144037464077221984) (lf 1531963) (lf 1531963)) (node (lf 53332690001951) (lf 9445426598155821203470) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658419772) (lf 8707863105269526151228) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88521357631641) (lf 8486529178191163850776) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523358271) (lf 891811142845382682) (lf 8523358271) (lf 8523358271)) (node (lf 1053968771944571042) (lf 7674566195271317061658) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 8657838145))) (node (node (node (lf 145138219294726) (lf 3277117) (lf 145138219294726) (lf 145138219294726)) (node (lf 1044936279962468516) (lf 6862963506918730334248) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1695823) (lf 1071977664975962163) (lf 1695823) (lf 1695823)) (node (lf 68726792429613) (lf 8191246169420499304480) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429708439) (lf 864774700667502616) (lf 14429708439) (lf 14429708439)) (node (lf 1466515) (lf 9371954890327439704108) (lf 1466515) (lf 1466515)) (node (lf 1549304248956272724) (lf 1071931485487185928) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8389566549) (lf 936852081955274794) (lf 8389566549) (lf 8389566549))) (node (node (lf 120958896832669) (lf 6346391613663047041048) (lf 120958896832669) (lf 120958896832669)) (node (lf 68723839311931) (lf 9298276029010826690656) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699612319) (lf 9445471634152094990350) (lf 140202699612319) (lf 140202699612319)) (node (lf 139104664527037) (lf 8560280150977884684358) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1335331) (lf 8486258964412544385052) (lf 1335331) (lf 1335331)) (node (lf 4362575905) (lf 936836691409895456) (lf 4362575905) (lf 4362575905)) (node (lf 15638241445) (lf 999883785980166170) (lf 15638241445) (lf 15638241445)) (lf 1157563659344150720))) (node (node (node (lf 17985536028) (lf 3260747) (lf 17985536028) (lf 17985536028)) (node (lf 59926403964965) (lf 1144024267790204968) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714439) (lf 7305550239107557474312) (lf 16040714439) (lf 16040714439)) (node (lf 131407411994799) (lf 9445732852826087604256) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 828750302635278472) (lf 1116978478823964700) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515687) (lf 9371954894725486215220) (lf 1515687) (lf 1515687)) (node (lf 16846151899) (lf 9445624753240890982408) (lf 16846151899) (lf 16846151899)) (node (lf 2023655) (lf 1153035862406725674) (lf 2023655) (lf 2023655))) (node (node (lf 88521357582479) (lf 900814493674995736) (lf 88521357582479) (lf 88521357582479)) (node (lf 95509714830349899919622172) (lf 1112503466297262088) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332689952801) (lf 9445579720543152078862) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358985951) (lf 8781641085360360095824) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 99517145063587) (lf 7084360458003596869660) (lf 99517145063587) (lf 99517145063587)) (node (lf 581699) (lf 1044933530847346724) (lf 581699) (lf 581699)) (node (lf 131407143526599) (lf 8781541976481743814682) (lf 131407143526599) (lf 131407143526599)) (lf 3162383)))) (node (node (node (node (lf 1204363) (lf 3522847) (lf 1204363) (lf 1204363)) (node (lf 3154452519) (lf 1035937875927810076) (lf 3154452519) (lf 3154452519)) (node (lf 963883583378350214) (lf 1112503470458011718) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 128108608659625) (lf 9445795899922336022554) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 3154468879) (lf 9150395803058917769260) (lf 3154468879) (lf 3154468879)) (node (lf 6241820755) (lf 6051252706886319079432) (lf 6241820755) (lf 6241820755)) (node (lf 893033) (lf 8117459195324550135844) (lf 893033) (lf 893033))) (node (node (lf 2214830107) (lf 1116994971498381370) (lf 2214830107) (lf 2214830107)) (node (lf 8120639529) (lf 9298167925027583557696) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218709) (lf 9445795890026731372552) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599003) (lf 8117504244514963456060) (lf 16980599003) (lf 16980599003))) (node (node (lf 35736342749209) (lf 1035937875659374616) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100905971869) (lf 936826793187762190) (lf 139100905971869) (lf 139100905971869)) (node (lf 1153045214564942032) (lf 8707863079980758712334) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8658083937) (lf 9445795936206219739228) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 11208302727) (lf 3309867) (lf 11208302727) (lf 11208302727)) (node (lf 7046766629) (lf 6641602572536254922782) (lf 7046766629) (lf 7046766629)) (node (lf 876623) (lf 1044949470746050640) (lf 876623) (lf 876623)) (node (lf 7315742763) (lf 1044923081459843104) (lf 7315742763) (lf 7315742763))) (node (node (lf 1243039680132513810) (lf 3375485) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 4362444841) (lf 1135017068803883052) (lf 4362444841) (lf 4362444841)) (node (lf 1108007568553853078) (lf 8191093033839028895752) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023635) (lf 9445723847825856102436) (lf 2023635) (lf 2023635))) (node (node (lf 499741) (lf 6346382606463792283672) (lf 499741) (lf 499741)) (node (lf 94905178124558541550665754) (lf 1117019164847833190) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232641437727) (lf 8191075022739054264334) (lf 52232641437727) (lf 52232641437727)) (node (lf 141304224768237) (lf 8781695117560772362300) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 123705863954585) (lf 6862900449926877265948) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575611) (lf 1112511164086730778) (lf 12953575611) (lf 12953575611)) (node (lf 64328745918501) (lf 8781370839695903424538) (lf 64328745918501) (lf 64328745918501)) (lf 141304358969569))) (node (node (node (lf 11342520455) (lf 3408193) (lf 11342520455) (lf 11342520455)) (node (lf 1044936279962452104) (lf 8264916056523206393896) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5436465167) (lf 1071984262045827123) (lf 5436465167) (lf 5436465167)) (node (lf 139104127639725) (lf 8117504229121800667168) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2214797335) (lf 1116976279800709144) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593337380) (lf 1144024268192858158) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549304248956256280) (lf 8117414143935113560072) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16712114389) (lf 1153024867290284074) (lf 16712114389) (lf 16712114389))) (node (node (lf 52229017165847) (lf 6346436649659320827928) (lf 52229017165847) (lf 52229017165847)) (node (lf 33539064438813) (lf 9372081032898448162936) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371954918371161194654) (lf 990869989521440782) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445872513900345131196) (lf 8560289158177139441734) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2886000675) (lf 6862963500321660567580) (lf 2886000675) (lf 2886000675)) (node (lf 96718788228421268288241696) (lf 1112511164489383968) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547813) (lf 7305757414586021543962) (lf 16443547813) (lf 16443547813)) (lf 3547567))) (node (node (node (lf 1216014783430647814) (lf 3211601) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4094009381) (lf 8265105207707556298792) (lf 4094009381) (lf 4094009381)) (node (lf 16040714383) (lf 8559928836122088685576) (lf 16040714383) (lf 16040714383)) (node (lf 1144045712696983758) (lf 8781713116566119088160) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 50031738724379) (lf 109961767116830) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466535) (lf 1144024268998164538) (lf 1466535) (lf 1466535)) (node (lf 9224371956933029675162) (lf 8707800026287440527368) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034793) (lf 1071977664975962154) (lf 8658034793) (lf 8658034793))) (node (node (lf 122608365609119) (lf 9150359763266782461976) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557187757) (lf 999873892053663752) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010313297) (lf 8560181040999756775438) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358756543) (lf 8781650092559614853200) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 125906229436579) (lf 7084387479601361141788) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369674885) (lf 114361222430762) (lf 15369674885) (lf 15369674885)) (node (lf 9076843046387410583718) (lf 8707800036183045177370) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326223))))) (node (node (node (node (node (lf 286739) (lf 3326229) (lf 286739) (lf 286739)) (node (lf 99517413499013) (lf 9371783744745506291740) (lf 99517413499013) (lf 99517413499013)) (node (lf 15302557828) (lf 936852081955274803) (lf 15302557828) (lf 15302557828)) (node (lf 66527500755045) (lf 8707854079378573721626) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11745353871) (lf 3178845) (lf 11745353871) (lf 11745353871)) (node (lf 892973) (lf 9150593959243499175976) (lf 892973) (lf 892973)) (node (lf 15101206729) (lf 6051225685288554807304) (lf 15101206729) (lf 15101206729)) (node (lf 9372022478413690945710) (lf 990882084149346340) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10404369013426366930962) (lf 954855489308098600) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1368215) (lf 1144024269400817728) (lf 1368215) (lf 1368215)) (node (lf 68725718556701) (lf 8707854069482969071624) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315284712) (lf 1062977062656868394) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122608365592719) (lf 8264952076524132401176) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100906021045) (lf 1071931485487259656) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838113) (lf 8191291195521168441358) (lf 8657838113) (lf 8657838113)) (node (lf 9445881521099733975230) (lf 8781713142954398154832) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1122437) (lf 3326241) (lf 1122437) (lf 1122437)) (node (lf 11745435815) (lf 9371909845535072895004) (lf 11745435815) (lf 11745435815)) (node (lf 15638012103) (lf 1062958375723958342) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899561) (lf 8117306070738196004896) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161207443) (lf 3424627) (lf 14161207443) (lf 14161207443)) (node (lf 131404458745999) (lf 900825490133614636) (lf 131404458745999) (lf 131404458745999)) (node (lf 134155184283858) (lf 8117288043145546956808) (lf 134155184283858) (lf 134155184283858)) (node (lf 860241) (lf 9445624768634053771300) (lf 860241) (lf 860241))) (node (node (lf 4093878299) (lf 126457260105830) (lf 4093878299) (lf 4093878299)) (node (lf 12953526441) (lf 1144030867007455316) (lf 12953526441) (lf 12953526441)) (node (lf 1008927827197329564) (lf 7305604285601620901902) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16846250171) (lf 9445669817824467091516) (lf 16846250171) (lf 16846250171))) (node (node (lf 53330676293661) (lf 9150539907251877609496) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808194401632412) (lf 999897533097164814) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1153045214430625952) (lf 9445777878926756741134) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70926889590849) (lf 8781713150650979549278) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13355901063) (lf 3522869) (lf 13355901063) (lf 13355901063)) (node (lf 128104447402149) (lf 8265006123018195828766) (lf 128104447402149) (lf 128104447402149)) (node (lf 1794255) (lf 1112518864292118608) (lf 1794255) (lf 1794255)) (node (lf 16040943843) (lf 8117414157129253093408) (lf 16040943843) (lf 16040943843))) (node (node (lf 10268893331) (lf 3383707) (lf 10268893331) (lf 10268893331)) (node (lf 434227) (lf 9298113870836938735660) (lf 434227) (lf 434227)) (node (lf 8120967255) (lf 846751500763217928) (lf 8120967255) (lf 8120967255)) (node (lf 1859795) (lf 8707908128071660404772) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682651) (lf 7895909108658213191704) (lf 121506840682651) (lf 121506840682651)) (node (lf 9224227824150620029082) (lf 8265105231896812109908) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025195735) (lf 7305649321597894688782) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224719085) (lf 8117504250012521594950) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12953329821) (lf 9371657643955939688476) (lf 12953329821) (lf 12953329821)) (node (lf 12819325087) (lf 1071941381091909658) (lf 12819325087) (lf 12819325087)) (node (lf 130307497681061) (lf 8191093043734633545754) (lf 130307497681061) (lf 130307497681061)) (lf 141304224555201))) (node (node (node (lf 110512261243017) (lf 3162439) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 7896071247040891846696) (lf 1417261) (lf 1417261)) (node (lf 6375989263) (lf 1153057310131617900) (lf 6375989263) (lf 6375989263)) (node (lf 1135037413930598572) (lf 9445669802431304302624) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3825410057) (lf 837755301926486044) (lf 3825410057) (lf 3825410057)) (node (lf 9002857885867424759972) (lf 7822284277342989189172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869851) (lf 9445579717244617195528) (lf 6241869851) (lf 6241869851)) (node (lf 16443547861) (lf 1071965570347876394) (lf 16443547861) (lf 16443547861))) (node (node (lf 86440483642843358226989070) (lf 8264898033328603856920) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 68723839311925) (lf 806232303356608520) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510338141) (lf 7305757407988951777294) (lf 6510338141) (lf 6510338141)) (node (lf 2089087) (lf 9445777909713082318918) (lf 2089087) (lf 2089087))) (node (node (lf 55528894275619) (lf 8264916049926136627228) (lf 55528894275619) (lf 55528894275619)) (node (lf 141300197728417) (lf 1071944679626792992) (lf 141300197728417) (lf 141300197728417)) (node (lf 57731273252903) (lf 8707709964190497603610) (lf 57731273252903) (lf 57731273252903)) (lf 3326217)))) (node (node (node (node (lf 1106053) (lf 3244315) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855906) (lf 8265006121918684200988) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736546106338197510) (lf 999902483382517820) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500754985) (lf 8707863086577828479002) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14026924169) (lf 3342685) (lf 14026924169) (lf 14026924169)) (node (lf 12617883812) (lf 9150620980841263448104) (lf 12617883812) (lf 12617883812)) (node (lf 14295916691) (lf 7674539163777948139528) (lf 14295916691) (lf 14295916691)) (node (lf 8657952873) (lf 1071946878649974820) (lf 8657952873) (lf 8657952873))) (node (node (lf 120409073901723) (lf 837764098019508268) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 8265105220901695832128) (lf 1515577) (lf 1515577)) (node (lf 12839492372788973043740) (lf 8707863076682223829000) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153058410315186360) (lf 1153051255569743914) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8191210140627843104910) (lf 7822284261949826400280) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557138605) (lf 1153057303420731400) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345490641) (lf 9445669792535699652622) (lf 141302345490641) (lf 141302345490641)) (node (lf 70927023841401) (lf 8707863122861712195676) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1543577607) (lf 3260709) (lf 1543577607) (lf 1543577607)) (node (lf 15503515811) (lf 9150611967044938924060) (lf 15503515811) (lf 15503515811)) (node (lf 128106595147913) (lf 1112510068198965328) (lf 128106595147913) (lf 128106595147913)) (node (lf 1049465172316979368) (lf 8781388857392947822624) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3557007385) (lf 3408249) (lf 3557007385) (lf 3557007385)) (node (lf 130854635823246) (lf 9150449846254446313516) (lf 130854635823246) (lf 130854635823246)) (node (lf 52232641372183) (lf 8781370829800298774536) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023669) (lf 8707800041680603316260) (lf 2023669) (lf 2023669))) (node (node (lf 51131384569883) (lf 1117009265149542484) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622825) (lf 1144031966519083094) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 8559982882616152113166) (lf 1826911) (lf 1826911)) (node (lf 70926889492573) (lf 8781641074365243818044) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10625756967207516225564) (lf 8486511163792654336024) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592315) (lf 1062947927880466446) (lf 4362592315) (lf 4362592315)) (node (lf 15772475619) (lf 6051252716781923729434) (lf 15772475619) (lf 15772475619)) (node (lf 8658034785) (lf 9445795942803289505896) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 22541666164743) (lf 3359035) (lf 22541666164743) (lf 22541666164743)) (node (lf 128104447385737) (lf 9150539910550412492830) (lf 128104447385737) (lf 128104447385737)) (node (lf 1794187) (lf 1153035865829670992) (lf 1794187) (lf 1794187)) (node (lf 8389501035) (lf 9445579730438756728864) (lf 8389501035) (lf 8389501035))) (node (node (lf 10671546515) (lf 3539327) (lf 10671546515) (lf 10671546515)) (node (lf 1482931) (lf 9298122878036193493036) (lf 1482931) (lf 1482931)) (node (lf 6510256153) (lf 999873890375516168) (lf 6510256153) (lf 6510256153)) (node (lf 8389599349) (lf 9445795905419894161444) (lf 8389599349) (lf 8389599349))) (node (node (lf 120957017759898) (lf 9150287705672744402968) (lf 120957017759898) (lf 120957017759898)) (node (lf 35738222026805) (lf 9150593984532266614870) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862863) (lf 8560027918612425900046) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224653501) (lf 8781587036667273412678) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 123708011454617) (lf 900812294920142876) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325151) (lf 1112497970349654048) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132901) (lf 891797393312661530) (lf 130307766132901) (lf 130307766132901)) (lf 9482770506747171569856))) (node (node (node (lf 2195484) (lf 3342663) (lf 2195484) (lf 2195484)) (node (lf 7315234859) (lf 1026930677478359080) (lf 7315234859) (lf 7315234859)) (node (lf 16040730831) (lf 6051171642093026263048) (lf 16040730831) (lf 16040730831)) (node (lf 8523735143) (lf 8560289137286418513952) (lf 8523735143) (lf 8523735143))) (node (node (lf 87971199107208) (lf 954848892238331932) (lf 87971199107208) (lf 87971199107208)) (node (lf 93696104730989123072213014) (lf 1144024268595511348) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846135515) (lf 8560181037701221892104) (lf 16846135515) (lf 16846135515)) (node (lf 1040503) (lf 1044949469739221034) (lf 1040503) (lf 1040503))) (node (node (lf 88521357615255) (lf 6420241640352802766872) (lf 88521357615255) (lf 88521357615255)) (node (lf 33538661785629) (lf 846775145363636232) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510338129) (lf 8560136005003482988558) (lf 6510338129) (lf 6510338129)) (node (lf 115457138711704186634616894) (lf 8191345275000580702288) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10773348923201055662114) (lf 9371720694350722990108) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1153027620231151776) (lf 936847139790258212) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 131407277777095) (lf 8191246166121964421146) (lf 131407277777095) (lf 131407277777095)) (lf 3260685)))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 1138823) (lf 1138823)) (node (lf 8412526040113757855876) (lf 9371810766343270563868) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023109831) (lf 1153024870713393212) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121032745) (lf 8781695098869074690074) (lf 8121032745) (lf 8121032745))) (node (node (lf 13959807112) (lf 3277151) (lf 13959807112) (lf 13959807112)) (node (lf 1433647) (lf 900818893063749676) (lf 1433647) (lf 1433647)) (node (lf 981902380739747986) (lf 8707556831907562078216) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1056879) (lf 8707709969688055742500) (lf 1056879) (lf 1056879))) (node (node (lf 8043618171440365453450) (lf 1116987274916986924) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362543129) (lf 9371909865326282195008) (lf 4362543129) (lf 4362543129)) (node (lf 139103053766869) (lf 8781695088973470040072) (lf 139103053766869) (lf 139103053766869)) (node (lf 8523833403) (lf 8707755018878469062716) (lf 8523833403) (lf 8523833403))) (node (node (lf 18144022470681) (lf 9298023787849274884120) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472861) (lf 1112477078420455438) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709890896033) (lf 8781641049076476379150) (lf 123709890896033) (lf 123709890896033)) (node (lf 8658083961) (lf 8781695135152958406748) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 4764917767) (lf 3162411) (lf 4764917767) (lf 4764917767)) (node (lf 2751782949) (lf 9372080982320913285148) (lf 2751782949) (lf 2751782949)) (node (lf 128107132035209) (lf 1112511167710609488) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 936836688792338464) (lf 1925227) (lf 1925227))) (node (node (lf 1243022086335823890) (lf 3539321) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 4362461225) (lf 1008916279237279788) (lf 4362461225) (lf 4362461225)) (node (lf 1108007568553951430) (lf 7305649318299359805448) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007219) (lf 8560280132286187012132) (lf 2007219) (lf 2007219))) (node (node (lf 4093911069) (lf 1135043454868357240) (lf 4093911069) (lf 4093911069)) (node (lf 33539064422427) (lf 1035953272043389028) (lf 33539064422427) (lf 33539064422427)) (node (lf 69825498701903) (lf 7305631307199385174030) (lf 69825498701903) (lf 69825498701903)) (node (lf 114852675792889672658288700) (lf 8781650081564498575420) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10805829789) (lf 9150611964845915668504) (lf 10805829789) (lf 10805829789)) (node (lf 4228341791) (lf 1112497969947000858) (lf 4228341791) (lf 4228341791)) (node (lf 1876069) (lf 8117288053041151606810) (lf 1876069) (lf 1876069)) (lf 141304359002361))) (node (node (node (lf 1188972293469052934) (lf 3309885) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1044928033423917192) (lf 900814494748737576) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436465223) (lf 1071978764487606323) (lf 5436465223) (lf 5436465223)) (node (lf 13429788191944845590572) (lf 8560181050895361425440) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14429642887) (lf 109961364463640) (lf 14429642887) (lf 14429642887)) (node (lf 1482805) (lf 9298276000423524368428) (lf 1482805) (lf 1482805)) (node (lf 1549291054145634328) (lf 1152996279987814408) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389566517) (lf 999902477677985834) (lf 8389566517) (lf 8389566517))) (node (node (lf 1302559) (lf 7084261376612771282968) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 9372063005305799114848) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699579551) (lf 846754799298101262) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104664395965) (lf 8707854103567829532742) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2617548835) (lf 9150341751067296202780) (lf 2617548835) (lf 2617548835)) (node (lf 8657575997) (lf 1112503467907874848) (lf 8657575997) (lf 8657575997)) (node (lf 16443613413) (lf 1044919782924959770) (lf 16443613413) (lf 16443613413)) (lf 3162371))) (node (node (node (lf 1171471) (lf 3293515) (lf 1171471) (lf 1171471)) (node (lf 4094009387) (lf 7896161319033439420456) (lf 4094009387) (lf 4094009387)) (node (lf 13893165199) (lf 7674485120582419595272) (lf 13893165199) (lf 13893165199)) (node (lf 140203773485231) (lf 8707908125872637149216) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 101165808427144) (lf 1134992877333479452) (lf 101165808427144) (lf 101165808427144)) (node (lf 1515671) (lf 7896071256936496496698) (lf 1515671) (lf 1515671)) (node (lf 14967070875) (lf 8117504215927661133832) (lf 14967070875) (lf 14967070875)) (node (lf 2023639) (lf 999920069864292394) (lf 2023639) (lf 2023639))) (node (node (lf 122606352326807) (lf 7822194189957278826520) (lf 122606352326807) (lf 122606352326807)) (node (lf 95509714816837451367415836) (lf 1112510063367127048) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6510321745) (lf 7674737325460087685134) (lf 6510321745) (lf 6510321745)) (node (lf 141304358985919) (lf 9445723872015111913552) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 125905424130211) (lf 900818891990007836) (lf 125905424130211) (lf 125905424130211)) (node (lf 15369674953) (lf 1112516662316040228) (lf 15369674953) (lf 15369674953)) (node (lf 131407143297191) (lf 8117504225823265783834) (lf 131407143297191) (lf 131407143297191)) (lf 3211535)))) (node (node (node (node (lf 1335435) (lf 3178785) (lf 1335435) (lf 1335435)) (node (lf 2751782919) (lf 1117002669220626460) (lf 2751782919) (lf 2751782919)) (node (lf 1035941177416278150) (lf 999907980940656710) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136904835915977) (lf 9445804907121590779930) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 188435) (lf 3309933) (lf 188435) (lf 188435)) (node (lf 7449468971) (lf 9297969755648862617644) (lf 7449468971) (lf 7449468971)) (node (lf 7852499029) (lf 720650709988802568) (lf 7852499029) (lf 7852499029)) (node (lf 8657936465) (lf 8191246171619522560036) (lf 8657936465) (lf 8657936465))) (node (node (lf 2214830107) (lf 1008911878976176192) (lf 2214830107) (lf 2214830107)) (node (lf 12953526453) (lf 9371954901322555981888) (lf 12953526453) (lf 12953526453)) (node (lf 123709890928797) (lf 9445804897225986129928) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980598971) (lf 8191291220809935880252) (lf 16980598971) (lf 16980598971))) (node (node (lf 53328528793625) (lf 1117002668952191000) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100905906333) (lf 936847138313863182) (lf 139100905906333) (lf 139100905906333)) (node (lf 1013431976714698912) (lf 8781650056275731136526) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8658083905) (lf 9445804943405474496604) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 13355786375) (lf 3309873) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 7084324430306089467934) (lf 57727112224777) (lf 57727112224777)) (node (lf 745539) (lf 1112516665268830288) (lf 745539) (lf 745539)) (node (lf 7449960491) (lf 1062937480237760544) (lf 7449960491) (lf 7449960491))) (node (node (lf 1243039680132513816) (lf 3391869) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 368681) (lf 1144024268058640428) (lf 368681) (lf 368681)) (node (lf 9076798001593970114710) (lf 8560027915313891016712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 8560289139485441769508) (lf 2023603) (lf 2023603))) (node (node (lf 761885) (lf 6420169582758764707864) (lf 761885) (lf 761885)) (node (lf 105016045559963) (lf 1144040762612105318) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418591) (lf 8560009904213916385294) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224768221) (lf 9445777904215524180028) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 12953329823) (lf 7084261378811794538524) (lf 12953329823) (lf 12953329823)) (node (lf 12953575599) (lf 1044933530176258074) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132963) (lf 738675004102967322) (lf 130307766132963) (lf 130307766132963)) (lf 141304358969537))) (node (node (node (lf 10268778629) (lf 3440961) (lf 10268778629) (lf 10268778629)) (node (lf 10994520702001000833058) (lf 9150359772062875484200) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 6375989319) (lf 1112519965414375528) (lf 6375989319) (lf 6375989319)) (node (lf 139104127590573) (lf 8191291205416773091360) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2214797321) (lf 1134990678310223896) (lf 2214797321) (lf 2214797321)) (node (lf 103916265447589) (lf 8265105211006091182126) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 8191201120230085984264) (lf 1794139) (lf 1794139)) (node (lf 16712114357) (lf 936857579513495594) (lf 16712114357) (lf 16712114357))) (node (node (lf 34636831121423) (lf 6420223625954293252120) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860077) (lf 806222407751811080) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161129118) (lf 999877188910399502) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445872513900345000124) (lf 8707863110767084290118) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11208532131) (lf 7084324429206577840156) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421857) (lf 1044933530578911264) (lf 106115691421857) (lf 106115691421857)) (node (lf 9003074085041039229092) (lf 7674692296060883664922) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178761))) (node (node (node (lf 1216014783430770703) (lf 3244369) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 368677) (lf 8486466136592473571368) (lf 368677) (lf 368677)) (node (lf 1712209) (lf 8707502788712033533960) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983726) (lf 9445795903220870905888) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 50031738740763) (lf 774711504212951080) (lf 50031738740763) (lf 50031738740763)) (node (lf 1466519) (lf 9298167921729048674362) (lf 1466519) (lf 1466519)) (node (lf 1810525) (lf 8781587002582412951560) (lf 1810525) (lf 1810525)) (node (lf 8121032761) (lf 1153042459476590634) (lf 8121032761) (lf 8121032761))) (node (node (lf 87421577519247) (lf 9297933715856727310360) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557187741) (lf 1044933528968298504) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555735073) (lf 8707754993589701623822) (lf 53332555735073) (lf 53332555735073)) (node (lf 140204578824415) (lf 9445732879214366670928) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 99517413531813) (lf 7896044218846057807900) (lf 99517413531813) (lf 99517413531813)) (node (lf 15302557896) (lf 135803645329450) (lf 15302557896) (lf 15302557896)) (node (lf 9076870068535266164902) (lf 8781587012478017601562) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178773))))) (node (node (node (node (node (lf 548883) (lf 3227927) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 900825489059872796) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 936852088599216188) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 8781641055673546145818) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13892837519) (lf 3195229) (lf 13892837519) (lf 13892837519)) (node (lf 4094009381) (lf 9371954888128416448552) (lf 4094009381) (lf 4094009381)) (node (lf 123159329751240) (lf 693629112224530440) (lf 123159329751240) (lf 123159329751240)) (node (lf 7449976937) (lf 999889283538305060) (lf 7449976937) (lf 7449976937))) (node (node (lf 102815008792731) (lf 1008898684836642856) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023591) (lf 7896161332227578953792) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441861204) (lf 8781641045777941495816) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445854497302812360888) (lf 1071984262045827114) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7010483411371519295630) (lf 8412526029114077249560) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103916399599773) (lf 1071955126732570632) (lf 103916399599773) (lf 103916399599773)) (node (lf 123710025212113) (lf 8560226076996030562318) (lf 123710025212113) (lf 123710025212113)) (node (lf 9445881518900173848766) (lf 9445795929609149972560) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1351813) (lf 3178789) (lf 1351813) (lf 1351813)) (node (lf 11342766215) (lf 9150593952646429409308) (lf 11342766215) (lf 11342766215)) (node (lf 13490512009) (lf 1112518863621029958) (lf 13490512009) (lf 13490512009)) (node (lf 136904835670185) (lf 8191093047033168429088) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14161240211) (lf 3539315) (lf 14161240211) (lf 14161240211)) (node (lf 104465350049934) (lf 7822284272944942678060) (lf 104465350049934) (lf 104465350049934)) (node (lf 1761367) (lf 8191075019440519381000) (lf 1761367) (lf 1761367)) (node (lf 1056849) (lf 8117504231320823922724) (lf 1056849) (lf 1056849))) (node (node (lf 6241361947) (lf 136352864755832) (lf 6241361947) (lf 6241361947)) (node (lf 12953526425) (lf 1008923977697722454) (lf 12953526425) (lf 12953526425)) (node (lf 1135030266232520860) (lf 7674539167076483022862) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846119099) (lf 8191345264005464424508) (lf 16846119099) (lf 16846119099))) (node (node (lf 53330676293657) (lf 8265105198911463276568) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298010295745849426076) (lf 1112511163281424398) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504023779) (lf 8781713106670514438158) (lf 15504023779) (lf 15504023779)) (node (lf 8658067553) (lf 9445795937305731367006) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 963880282023968798) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925327) (lf 1071971067906097203) (lf 1925327) (lf 1925327)) (node (lf 16846282987) (lf 8191201133424225517600) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671562903) (lf 3408255) (lf 10671562903) (lf 10671562903)) (node (lf 483379) (lf 9371900847131911159852) (lf 483379) (lf 483379)) (node (lf 6510272537) (lf 891787497708011528) (lf 6510272537) (lf 6510272537)) (node (lf 1859763) (lf 8781695104366632828964) (lf 1859763) (lf 1859763))) (node (node (lf 121508719730843) (lf 8264843990133075312664) (lf 121508719730843) (lf 121508719730843)) (node (lf 1126003273486450842) (lf 9150548947436481200212) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862875) (lf 7674584203072756809742) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224719069) (lf 8191291226307494019142) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15100813469) (lf 6346436651858344083484) (lf 15100813469) (lf 15100813469)) (node (lf 17114325179) (lf 806234503990509600) (lf 17114325179) (lf 17114325179)) (node (lf 15369789605) (lf 8560027925209495666714) (lf 15369789605) (lf 15369789605)) (lf 141303956119745))) (node (node (node (lf 7379454317793297612932) (lf 3211591) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3020251173) (lf 8265006128515753967656) (lf 3020251173) (lf 3020251173)) (node (lf 7449731087) (lf 1153057310265835630) (lf 7449731087) (lf 7449731087)) (node (lf 138554371768492) (lf 8560280130087163756576) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 88520954929289) (lf 864776899690758172) (lf 88520954929289) (lf 88520954929289)) (node (lf 1098981675520925874) (lf 7896071253637961613364) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6376087579) (lf 7674737322161552801800) (lf 6376087579) (lf 6376087579)) (node (lf 16443547829) (lf 1153030364848504874) (lf 16443547829) (lf 16443547829))) (node (node (lf 86441664369572614550798350) (lf 8412471985918548705304) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 35738221912093) (lf 1112477078017802248) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332690051153) (lf 7674692289463813898254) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023726687) (lf 8781713137456840015942) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 55528894308389) (lf 8412490002516081475612) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197695649) (lf 98417296883748) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029808365607) (lf 9445579727140221845530) (lf 61029808365607) (lf 61029808365607)) (lf 3178765)))) (node (node (node (node (lf 1138821) (lf 3277083) (lf 1138821) (lf 1138821)) (node (lf 8412490009117514285188) (lf 8412580074508629049372) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768159698950) (lf 1112511166368432188) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032805) (lf 8781650062872800903194) (lf 8121032805) (lf 8121032805))) (node (node (lf 14027071631) (lf 3162463) (lf 14027071631) (lf 14027071631)) (node (lf 15839109284) (lf 900815594528817196) (lf 15839109284) (lf 15839109284)) (node (lf 14698602707) (lf 8117261021547782684680) (lf 14698602707) (lf 14698602707)) (node (lf 7449944145) (lf 7674692301558441803812) (lf 7449944145) (lf 7449944145))) (node (node (lf 6862900449933387776138) (lf 864785695783780396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543157) (lf 8486466149786613104704) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441811996) (lf 8781650052977196253192) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8523849851) (lf 7674737350748855124028) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843072142) (lf 7896071238244798824472) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139101174472885) (lf 806229005224329230) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025113761) (lf 8191345238716696985614) (lf 123710025113761) (lf 123710025113761)) (node (lf 8658083965) (lf 8781650099156684619868) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 2617319431) (lf 2617319431)) (node (lf 11745419399) (lf 9150620974244193681436) (lf 11745419399) (lf 11745419399)) (node (lf 15638077641) (lf 999913472794427443) (lf 15638077641) (lf 15638077641)) (node (lf 9150634525732254580904) (lf 9445471644047699640352) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5704491033) (lf 3424633) (lf 5704491033) (lf 5704491033)) (node (lf 1071961176664227982) (lf 9298023798844391161900) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609976631495) (lf 9445453616455050592264) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056437) (lf 8781587017975575740452) (lf 2056437) (lf 2056437))) (node (node (lf 270365) (lf 1135023663659057236) (lf 270365) (lf 270365)) (node (lf 16711622809) (lf 1035951073020133472) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701915) (lf 8707556835206096961550) (lf 69825498701915) (lf 69825498701915)) (node (lf 70926889361469) (lf 9445723861019995635772) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10625756967207516225560) (lf 9150593950447406153752) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362592303) (lf 1153019920428040206) (lf 4362592303) (lf 4362592303)) (node (lf 15504007331) (lf 720660605593452570) (lf 15504007331) (lf 15504007331)) (node (lf 8658034753) (lf 9445804950002544263272) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1188972293469052934) (lf 3522875) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 128105521160329) (lf 9150548917749667250206) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925259) (lf 1044956071842349148) (lf 1925259) (lf 1925259)) (node (lf 8389501029) (lf 7674737335355692335136) (lf 8389501029) (lf 8389501029))) (node (node (lf 14429642899) (lf 711652313336627224) (lf 14429642899) (lf 14429642899)) (node (lf 1532083) (lf 9150593961442522431532) (lf 1532083) (lf 1532083)) (node (lf 8120868889) (lf 1044909887320309768) (lf 8120868889) (lf 8120868889)) (node (lf 8121131109) (lf 9445804912619148918820) (lf 8121131109) (lf 8121131109))) (node (node (lf 990895282853224602) (lf 9297861658262689251352) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738222026797) (lf 9371954913417183887446) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202699612375) (lf 8707601871202370748430) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224522429) (lf 9445669823322025230406) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15101075617) (lf 7895963154052764991516) (lf 15101075617) (lf 15101075617)) (node (lf 1581121) (lf 936836688792412192) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 936833390257455130) (lf 16443580645) (lf 16443580645)) (lf 1157564759124213952))) (node (node (node (lf 2195500) (lf 3162443) (lf 2195500) (lf 2195500)) (node (lf 33538124898341) (lf 1035937876733116456) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448463) (lf 639585916695986184) (lf 14027448463) (lf 14027448463)) (node (lf 7449927727) (lf 8707863089876363362336) (lf 7449927727) (lf 7449927727))) (node (node (lf 101165808427158) (lf 963856091493089308) (lf 101165808427158) (lf 101165808427158)) (node (lf 1515699) (lf 9150593965840568942644) (lf 1515699) (lf 1515699)) (node (lf 14832853147) (lf 8707754990291166740488) (lf 14832853147) (lf 14832853147)) (node (lf 2040055) (lf 1062963868517138474) (lf 2040055) (lf 2040055))) (node (node (lf 88521357615247) (lf 6641602569237720039448) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570810925) (lf 891811141637423112) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657838175) (lf 8707709957593427836942) (lf 8657838175) (lf 8657838175)) (node (lf 115457138711701987074490430) (lf 8560280156475442823248) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10773348927599370608674) (lf 7084333436405832597532) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1153027620231119008) (lf 936838890433151012) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131407277777063) (lf 8560181047596826542106) (lf 131407277777063) (lf 131407277777063)) (lf 3293453)))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 963880281889751068) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 1153057306910392380) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835916005) (lf 9445777885523826507802) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13959954574) (lf 3318163) (lf 13959954574) (lf 13959954574)) (node (lf 3154468903) (lf 7896017206044386557996) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 8781343808202534502408) (lf 1744981) (lf 1744981)) (node (lf 909393) (lf 9445579732637779984420) (lf 909393) (lf 909393))) (node (node (lf 8043618172539877081226) (lf 1144008872681259052) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120705081) (lf 8486511185782886891584) (lf 8120705081) (lf 8120705081)) (node (lf 121510733455517) (lf 9445777875628221857800) (lf 121510733455517) (lf 121510733455517)) (node (lf 17114833147) (lf 8781541995173441486908) (lf 17114833147) (lf 17114833147))) (node (node (lf 35736342749213) (lf 963880281621315608) (lf 35736342749213) (lf 35736342749213)) (node (lf 103915996946589) (lf 891811142040076302) (lf 103915996946589) (lf 103915996946589)) (node (lf 141302345474209) (lf 9445723835731228196878) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023808609) (lf 9445777921807710224476) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 9597689991) (lf 3195179) (lf 9597689991) (lf 9597689991)) (node (lf 7046766631) (lf 900812295054360606) (lf 7046766631) (lf 7046766631)) (node (lf 1044949476249747592) (lf 1044949469739221043) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7315742819) (lf 990879885126090784) (lf 7315742819) (lf 7315742819))) (node (node (lf 1243039678521868306) (lf 3187075) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 385065) (lf 1026930677746794540) (lf 385065) (lf 385065)) (node (lf 1108007568553951382) (lf 7674584199774221926408) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056439) (lf 8707854084876131860516) (lf 2056439) (lf 2056439))) (node (node (lf 6241394717) (lf 5829873772398985314328) (lf 6241394717) (lf 6241394717)) (node (lf 34638576050203) (lf 1117018065336205412) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332689936415) (lf 7674566188674247294990) (lf 53332689936415) (lf 53332689936415)) (node (lf 114852675792889672121417788) (lf 9445732868219250393148) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 106113677910173) (lf 9150620972045170425880) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341883) (lf 936847139119169562) (lf 8523341883) (lf 8523341883)) (node (lf 59930162520101) (lf 8560009910810986151962) (lf 59930162520101) (lf 59930162520101)) (lf 141304359002337))) (node (node (node (lf 145138219417609) (lf 3350935) (lf 145138219417609) (lf 145138219417609)) (node (lf 8560118005452542083208) (lf 7822194198753371848744) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6376005711) (lf 1071978769118249054) (lf 6376005711) (lf 6376005711)) (node (lf 139104127639781) (lf 8707755003485306273824) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7895918115861830975622) (lf 954846693215076376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639461) (lf 9372062976718496792620) (lf 3825639461) (lf 3825639461)) (node (lf 12691900407449786155032) (lf 7305757404690416893960) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16980582645) (lf 1062952873400696874) (lf 16980582645) (lf 16980582645))) (node (node (lf 18144022454287) (lf 900806797093486616) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064504349) (lf 9372081019704308629600) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161194702) (lf 891790796242894862) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104127525053) (lf 8781641079862801956934) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2885984291) (lf 6420241642551826022428) (lf 2885984291) (lf 2885984291)) (node (lf 4362543137) (lf 990890335050367008) (lf 4362543137) (lf 4362543137)) (node (lf 134706081079461) (lf 1062934181702877210) (lf 134706081079461) (lf 134706081079461)) (lf 3227907))) (node (node (node (lf 1215997190170861574) (lf 3342667) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 59927477723179) (lf 8265096200508301541416) (lf 59927477723179) (lf 59927477723179)) (node (lf 16040845519) (lf 8117206978352254140424) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452463) (lf 8781695102167609573408) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269787) (lf 1144000075715338268) (lf 1269787) (lf 1269787)) (node (lf 2023609) (lf 8265006138411358617658) (lf 2023609) (lf 2023609)) (node (lf 14698569883) (lf 8191291192222633558024) (lf 14698569883) (lf 14698569883)) (node (lf 2039929) (lf 1044956066809085994) (lf 2039929) (lf 2039929))) (node (node (lf 105014166282383) (lf 7895981166252251250712) (lf 105014166282383) (lf 105014166282383)) (node (lf 95509714830349899516968988) (lf 999873890375589896) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8657838173) (lf 8117459183229922230286) (lf 8657838173) (lf 8657838173)) (node (lf 141304358887647) (lf 8560289163674697580624) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 99517413499043) (lf 9150395794262824747036) (lf 99517413499043) (lf 99517413499043)) (node (lf 14295834757) (lf 1062947929356861476) (lf 14295834757) (lf 14295834757)) (node (lf 9076870068535266394310) (lf 8191291202118238208026) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244303)))) (node (node (node (node (lf 1335443) (lf 3211553) (lf 1335443) (lf 1335443)) (node (lf 6912548903) (lf 1144024266984898588) (lf 6912548903) (lf 6912548903)) (node (lf 1035945575462789254) (lf 1112511167039520838) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136904835915945) (lf 738678302637850656) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 221203) (lf 3285391) (lf 221203) (lf 221203)) (node (lf 7449468943) (lf 7084387488397454164012) (lf 7449468943) (lf 7449468943)) (node (lf 761941) (lf 6936696422425988169736) (lf 761941) (lf 761941)) (node (lf 1056877) (lf 8560181053094384680996) (lf 1056877) (lf 1056877))) (node (node (lf 33537319477275) (lf 1116998270033264704) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416622761) (lf 9298276011418640646208) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218653) (lf 5903651735997144842254) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816747) (lf 8560226102284798001212) (lf 17114816747) (lf 17114816747))) (node (node (lf 53330676293663) (lf 1144024266716463128) (lf 53330676293663) (lf 53330676293663)) (node (lf 7084401006900703232156) (lf 936826795805245454) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1153045214564941984) (lf 9445732842930482954254) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023611969) (lf 8707908159957497610334) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10134610055) (lf 3375413) (lf 10134610055) (lf 10134610055)) (node (lf 7046766601) (lf 900814494077648926) (lf 7046766601) (lf 7046766601)) (node (lf 876611) (lf 1062963868517138483) (lf 876611) (lf 876611)) (node (lf 16040960235) (lf 1071944679626719264) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080579607) (lf 3416479) (lf 2080579607) (lf 2080579607)) (node (lf 532525) (lf 7896161321232462676012) (lf 532525) (lf 532525)) (node (lf 6510272597) (lf 8707601867903835865096) (lf 6510272597) (lf 6510272597)) (node (lf 2056419) (lf 8707863092075386617892) (lf 2056419) (lf 2056419))) (node (node (lf 6241624093) (lf 6641530511643681980440) (lf 6241624093) (lf 6241624093)) (node (lf 138001394393243) (lf 1135043458961997944) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664186958) (lf 8707583856803861233678) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139105067180253) (lf 8781713131959281877052) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15100813471) (lf 900806797361922076) (lf 15100813471) (lf 15100813471)) (node (lf 12953575583) (lf 1112516661644951578) (lf 12953575583) (lf 12953575583)) (node (lf 15638241507) (lf 6936714446720102334490) (lf 15638241507) (lf 15638241507)) (lf 141304358772929))) (node (node (node (lf 11342651529) (lf 3506497) (lf 11342651529) (lf 11342651529)) (node (lf 10994736874783114616866) (lf 9297933724652820332584) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 7449731143) (lf 1153057309863182440) (lf 7449731143) (lf 7449731143)) (node (lf 138554371817700) (lf 8560226086891635212320) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 270361) (lf 774704907143184412) (lf 270361) (lf 270361)) (node (lf 134702859493557) (lf 7084387492795500675124) (lf 134702859493557) (lf 134702859493557)) (node (lf 6376104027) (lf 8560136001704948105224) (lf 6376104027) (lf 6376104027)) (node (lf 16980549861) (lf 990900775847247914) (lf 16980549861) (lf 16980549861))) (node (node (lf 52229017165839) (lf 900812294651707416) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570860061) (lf 1112467182413004808) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918370892693662) (lf 1062927584633110542) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445872513899808129212) (lf 8781650087062056714310) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15235063971) (lf 900814493943431196) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744829) (lf 1112516662047604768) (lf 141300197744829) (lf 141300197744829)) (node (lf 1892455) (lf 8117414153830718210074) (lf 1892455) (lf 1892455)) (lf 3211529))) (node (node (node (lf 10671480967) (lf 3342673) (lf 10671480967) (lf 10671480967)) (node (lf 7315234853) (lf 9150548923247225389096) (lf 7315234853) (lf 7315234853)) (node (lf 6510223439) (lf 8781289765007005958152) (lf 6510223439) (lf 6510223439)) (node (lf 1076488969238724782) (lf 9445804910420125663264) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10404224882845128286226) (lf 783718703467708456) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1564839) (lf 963880284305670208) (lf 1564839) (lf 1564839)) (node (lf 68725987057749) (lf 9445669789237164769288) (lf 68725987057749) (lf 68725987057749)) (node (lf 113643749955258445950943288) (lf 1044957166320730154) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 105014032031887) (lf 9371720692151699734552) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472891) (lf 1112516660436992008) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010313249) (lf 8781541969884674048014) (lf 70925010313249) (lf 70925010313249)) (node (lf 140203773386943) (lf 8707908152260916215888) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125905692598437) (lf 8264979100320919928860) (lf 125905692598437) (lf 125905692598437)) (node (lf 14228717700) (lf 127555362160682) (lf 14228717700) (lf 14228717700)) (node (lf 9076870067985174806694) (lf 9445669799132769419290) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195157))))))
set_option maxRecDepth 524288 in
private def p37883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44664548800a22f08941545115847e444e0708056a223022400b8117221f0b3c1a1510d8352442e40488b71039425e2749096904b215c4125109a20e1142832c6f520c9441e32386450d9544160bc90b8a2073d2c3988f44a19b01a4866510187a606b287fc3e106161c0c3e950fda1f63d342318f46a1f7116422b8f5ea07313a486390390ab942e62c890b8a1f31dfc2ae50f78eee1a0287ac6d70ec143ce37086caa1e31c741a150ef8af2142a876c32707d120d619a90d106e620d445b8850a1d715a428550e9864a0faa868c43b21a1439e44f888b21cb127c28650e3892e1432429c89f10a5438642b87f0a1bf10e483750dd8ee21a02411c89f1045436e45c8886a1b311f404c50d78ab6435627890d38dea12e2868c33504c1433e274855ca19b0224865c0370131431e2748777218d432627490c78b121572768d0c51e2a09b476850c5850609a477150c38dc21d6a860c13500e142fe37a86f10ac142f637a86f10aad42ee17d86c70bf141c603687e70fd222dc45c88090fbe04040008052935f047483890a2901f227c40740c18206041406089af02d142e63bb855ca16f009403350b5807a109c20e50b3854e1a12858c99f09a22d02857c50d0b6a125c20143e187c20f9c18550ad85a60b4401050ab8bda109420e50a9912e20f2853c1790ab1429643f888d090210e42844f91a14a429c2b685751f21429e8528f750aca3df2852c56f0b0215dc7b650a3825e01b2850c8971139427e01384028abf0cac079455b8abe11142ad509d888e112c2ac509b819e12da810c6f1078e40823c2c6f10f0924d61968258923f0b3419082e686830b3c1a048a19142247c3d48934a133075c7f4507980a21eae3f988b70fb9063683c818d0f5624c20c8c2f505e2064284bc58b0a4d4256015909380de42463f488b90fbe014243bc8770885423e037908d8902422e3f8885710fd0d061e283408e131bbc38448e5866a04a4472425b8dde096a844c06f0fd6014c843c8a90fc11c36377870ca10b0a9c118867aa0ff0c9c83f49219242230a7f0c6ef1fc1420e1978fe0a103031c077507f87de0c04077504780d20ef4823433b858e0cea83ec0c7030e41ee17880eea0f3063448f507789ce058c080507586020fba839c1c507d941c63f388b7101241be04f8100a0db1d5c293506b820241a67e387e684b7189c12d506781a6419624484b8a0c721a445487f690c3218443188c0908722c4421484d918a213248bc3c9054d245648a8916a0c304ac6414915921e1e6448a505f845217ea82ec5bd0d95416e2f486caa0b31eb447950578dde189438350558d4e1a7c34a8f84a03f1bbc80f5053877e0fba828c6c10eb9406e1e5867e923b406c3d787ad1239413e1e083eaa0871b8c17449af85da26bc40b4845878e410a3edc7db1089413637887170f01412e28e814ca0930b341c7831d0dc60b9a490c8c5115522863d087af124120ce4508832a08f0fbc822c2f3054d410e0359041859e1c8c1a4503f84220a32457c8b1115d40f61408e92a0771b7c3ae42eb859a0baa81cc7170eb540de166831d05cd40d642088ac831b063449987a5123906363d187b1124106260c48301031940ce0d590318fd240be45c881ea05b1b8c3ae491b866a246a815c7db10c140a61e083eea04f380c08e8e66a04b1bbc36e83230e0d408e2d385fa908322fc42050218e461e1280fc6d70e0d407637382e8a037247c3d98930a033035c1855017859e1bc439186ca85cb0b3417242e9859a0ba219cc713058e0ce23d5c7ab12690ab638b878285570aac17f82aca0270cac809501592f6132c4ba5013819603c2401c89f10051d8e277811085c70b34171475f8ec61abc3af500f859e1c741a34a798dea032c24484b6932b1bbc36c89a493270b3c1a049098dde403a482c9930c9e265242cc9071212132c482484785da211c42c4a698dde29e2531c6f3045a16bc2fc43f194d229942608a6281eb1abc36084a481db03d417a80ec87db0fc417883eca0231d2c3e98523201f0cb436d870aa01b2aac3cc8ad2a0171efc1e08784a0130bfc1f5500786521c324d7c8b1109526a6377825b865a1c3212ac25505e6096a4d2c32d0e15268e4d189a5135212fc4d75005865e1c3253cc32f0e1529de53b8a7f150a12fc53c4a77a00a29ec2608a76a00b13142658a74934726844d384c11345268626284cb1341400e11885a70bf1400636c8704924b240c30689249fff22dc41a4ffd80e2142c7fdc7ed1ff3227c4454ff58c7e3fd400981e10bf6176433d84050cbe1c843708ff789161b2a7fac22d045619fa3ecc7d910753fce00e846d1fe318fc228482f912e20ba7f7c63f0cc120de45c88369fdb0a7c03d4fc39f8620da7f5c4f508a13fa67df806e9fcf08e47f2c03100a53f8e31e829d04bd3f8636b87089fbf0cb41284fdd8656094a7edc8bf11453f6645b8864907f0bb441f8847918a211a7ebc0dd03553f5641a88b70fcd3f4e019807a9fa301ec7e7c43b04bd3f363f38fcb916e1fca7e4c0e706153f1e45b88089f8b202c7e1c8b90fe93f0644e88970fdd3efe0f68fbd8fd620ae454882a9f7711dc3414fb98de608a4185420388f602220fac1f504060082032c32b019612e47d980f108e200f4032841c9f6f08c42ff4a8d8c0618445464fb5845217e27d9c0cb096d) (ReplayFast.packedGroup 6 0x98413182b70006013a405ce4f1e8e055486081350fd222e440f8571220117463958283068612e429d845d1ef21a6c7bb845d1cba0f4c61a8c31228201a4229843b013244fc86687ef052a225c7758291107a20ec161826121a2097c11983331bee074c0eb84ef1d52045c011820b041e17442e080a705ce40dc3658771229514ee14183431c9e0f4c60d8c191e8e12e48a0806908a610ec86690c1052a0a8c15287ef1dba0a4444b883d10760b0c13090d104be08cc1998de903a6075c27781171d32004405380a3041612f4185831d155214ec51e44b9a1fa117422f8f7a8687115422b86a11eb9093e127830a85070d0c25c808b05061d7c8c08455118604ec626914110160a444f581c5155d202e22a8c4d08720b041ea8cff00e200c43f887e910ae22e444687df0a16143423fc4cd009d0a0e25c808b02f2064c1a1852d00ea114c3c5859108fe04ec405845f05061ddc85c9141089613d4279829122c6264c41a81c5039226e44f6893b13b602fc1da86ed113520d63e790f50fa10a0e22f843b1ee63e1467e82830e6201c43f787e9112e22e444e883b10aa1f7c32a85b51fca08cc15b82c104720ddc75782d508763bc4148825f03a60832405c1790276114c862917b22061ddc85c807109ea20d43f78edd1bd20ae444b883b21a111fe25c859102f2114c22a86a108fe3b448bd90b9089613d41488ee322c6264c8c18df089730d0c25c918108aa44bc1e99141118604e44054c4d8e5e1cc47c348c39ee21a7c7ba480b87da0a440a989dc89730d0c626845521de12e23b7c8b9101512e6626845522820d0c04c84b9030202140a7829113ae0adc4e3806313bd12e625c8563189a115481791410eee117c1a18453219a0a94148876f11860f4c0a989eb0f8a2772461c4391ffa396a3b7c2910f1614b489883d302a626e44f689dd0dda0ee43b787c707d2230c4f4830d064a231436689c71156185437f51319cc21cc472d44b9a05e1ddc1a18453226212e40c180850d021a0c22586470de6456c2ab5111a22204b409c8db2a223396c08f8df48973114c1a1902f22621ddc2ae855b089613c427986f522c61d8436b87d107d20bd425c50ef826204fc72d50af864a0fa2817cc4d08be11541a190af1ee5221e8178886a15f117c22a8f850d363e041418e6302721cc421d8439013244f43f787f1112e215c2198025113a22348578654989b0d0c626910321de3d1241ac453089613d43408de9052a20d476e50ef9c9e04e4768843900e21fc442b888d21dd31361a186a11eaa395c09c83d30d4a3d8423f8ed108a6026401b80710fde1fa444b88b9107a207c0d881ad01b205548668433216e0a54428c23305850d0e034845309d221440bc858b217e15741a1918108aa117c8888c4d18824552626d18108aa117c888845309d2157485f80690d3e31348aad12308a240e433a86e10dbe022400684048687114c2748851011644148bd845508be33f4140806f0fd222e43ef8fe5056e117c22984e9220a1154624858b02f215743b9877b00d245540a283430225455622984e9220a115422f806f0fde225c41d91551bf9444682a8f8890a3214422a9187225e04d44288455230e44bc888856307a645048928070a25f398434f8e64a223461c1f6917f10a211548a091111cc23e1c1e9912f0f361e9c3d68291155e2ac4556877d0dae1d6a897c3d3225d44468c3917f10a211548a084e900d2114c34f8e6500e20f4c3f7889710aa44441b9914308a206042ae867521994446229872b2221461e8bf84e908a616243bb90c70aae06040c19065230b052c2924851a2fe04ec8629181052216242299181218e06040aa91310e561cf41a288510d4211fc6f88ee323070cd455048519c9e37a476e83d310a146068c08f4b0d4e3da28c0c69f0d423d3a8bfc09922f6115422f8f851cc60a0434d8f81026a01c43f588a9100204d4219802508020ffc2e984971d5e0b6406f80bca2fb0a4410a517ba2f63d2c22c8f66a2f71a2c3508f4ca2f31f7c8bbc8b90fd145d60ff8254a2e70a141358ed6a2e3009c200511189d2149c03484510296191c0c0855d21f219d4888516f8062457a8b6c4e90a4945ae266850c91371dbc44d8168a2d31c843c25167893e02da8b2c2f10551458e3bc82a50d010d1616783c5068945863f488b90fbe457e0718050a2b7456c3b04851866a21428aec6bf0c8e17ec342515b8d6612e28acc2cf0689455e02580928ffb202405b88b70ff9447e3f488b9103e447a8aad0d11de1454e094843900e21f9c45b880922a3040c19a8eeaa2830a0c8a0514f81b202da8a6c4890d95452e38187caa29308fc7f248a391461aaa428c43910a145161bb91450a19451e64683351991451605881a8a28737fc19a8ef291970064107489b9196206644d881894171324505514184d23bba428c37302063f1c428513f88ba11548608e5ca27b117c22a90c11cc544c63bb9130a27708fc89cc0e300ad44de0ac8fd78ae23f5a89ac3d90b0a037c0d85133a1b621ea898c7cf0f920ca41f48185054a15742258680a25f0a44555512d8fbe1ffe45c87fe8fc322a43f08056a25710bc243512986020fa2891d1230a45449e25184a1220d449606f87ed104606c2891c4a322431284884511f81be06a2833c6f520cd447606f80b6a237155c37a80d30971)) (q (ReplayFast.packedGroup 6 0x1d8403987e71f8e1a7c34d868b1e4a3c7c79190ab1ace22f483b8f1d08ee2684787803d085a42e62f6841ca157377446288571e3a139c853ced30c76201c1f9909b9e1e420e0218862a0d700cc205505f85423b4a82bc02b0fce3f2c03d50398116359a817c3f3100d408e03d8ff58006097a4d0cfcb11723f4a462c15502f2275c2738f1c917f1564253840a917b33647e5802b00f622e614d8ed2916f11147fa48b188ee40e2454c6b722b901962448064914f11ec8b148a58c8e4372451c47721ed227e23b90b8912f11ec882488f88ee43e23b6c4d113411bfe37586fe8ddb1bb43b647698dda1da23b5c6ed0ed5103e1f9840e88130fcc204440d87e6103216dc2c505b5102e1f9840a91070b3c87844b98972115487d486388e642aa42bc477218d213e431884e9037218c40d484b9162212a176c8b105d9204e42b8812900b215c40247fb90ae1fea414c8b91051220645f88a290eb22fc45e4815918a205242ac89710a921ce44f8882818722a4061400b9152002a438c8a9110121a64548868900f22dc4034221916e08823eac8b70fa921be45b888e8d57229c355484b914a1aaa221c873088521264388442906321d4221480790de110a176c84b05d91f5e42482ec844320c411040c3900e030a005c7d700151f563ea800a9fa711847e9500b804a1002803c6ef21054016379905ea007124484d42ad8de20ab2800c32d20ad3f6e37990229f6f1bc4805476380d61d8a7dac6ef20093ece3779000989b1bbc80349a58dde2692619c6f32005044e0358112821f01ac087411580d6045208bc06b022d080e0348202811301a404447818de21e021a4c2cf06910d1e16783468f131bc43c447838de21e0a088c06b02211c2e377870a8e0f1bbc38347058dde1c123c3c6f10f0d02a616980a885cf0b3417345fb8de617ea617c6f31f6d17fe37985fe8bef1bcc2fb4a438de63ed22fcc6f30bf117f637985fc83c30b440f04a418dea3eca25ac6f5096912f637a84bc896f1bd425b44bb8dea12ea51ec6bd217526563128994912b227c44a49d78246275a51dc11913af027c8358072935f009c25185db0809230e2398450913b13b462648019152200405b489b8b7e173c3654865886e100241dc4a709523c7441ac47909d2162c853480b8c763b4a3f8c0390fe1202643288b70fe71f741a147f180760c2a3f4c03307e61fc43f38857116e21b43f9840b081a01e425384a90bc6055478e8f230fcb11dc274858b0ab11d8613c8ed28a6b014423fc8570fc90dc63f488b90fbe0d0e0708050842b1b7c3ad41e581c615e40d840c18182079479084531e1e117c791869f1e4a117478e87771da609b434d8f1f1816301c10a81790b2242e4863844b09ea13c427982911e3619ec6ee8835025617a40e281c90d96279449d870109a227a210ac0c103ca3c3c22e8f1d042a05540c08ddd1c860c4621c89ae842b117478e8e4308a6117c7918f210d3e3c948638f1b02663b4c136869b042a3c7a141c2ed0d563f6c42442159da6114c21d82910132433403882950fde225c41d825f03a6075c7478023049a174c10741e588aa1a8478a40c185060d0c060918108ba3de434f8f7c81830c440f28283068612e48a080c108ba085404281b502de06f46f482911135085622e806f0fde225c3f388b710121fc442b888d107610e41b882151e8a0504285850d0a6a14dc148847e8ba3092c185447f948226e452181c10ee2254c3b080b10dc628ea10ac06908a610ec0a284ef0ec6044c00b833301120a541308edc81830794045831105060d0c8a08f4719ee00c4060815502de202a060c43b1ef245040458cf700de1fbc44b889d0caa16d43f488b90fbe1fc442b888d10aa20ec0c984390182174409d8f6d0a16143423f8233058208e41bb8ea905aa0a44106c215002608322e8c06908a610ec0a284ef0ec6044c00b833301120a541308eea818301bc3f78897107637dc06082b90ba1226e09489dd0572275a405d1531bed0c460f2845305060d0c25c880b0b2e1cac8a080690622117460c8c1b00de1fbc3f38897116e20ec4048a3d06e310ec21c8de902523b7419a88c286230794045845305060d0c25c880b0b2e1cac0c9914100d230c461a8f4719ee01bc3f488b90fbe40bc51e80c180de1fa445c87df0fce22dc40487ef112e215441d8c33185e01d421c8df702523bac868833505320a5c1b8889b06220302817c0310582014a29dc6df0ec1079614183430a7640bc22e8f6d101607940aa90c4a1eb122c27d50c588ba397409c83d3228210e489f87ef0fe21fa444b885711722154446881f2289079614183430a7640bc40581e4a05f0d0c405914108723d1c7278f450ad604e47fe488b9116227c768c7ed00e1202e881845d1eda1cc47bc45d1a1a23baa29dc283068614ec40585d0989b13ac365480b88ba39741e98155228244fc09a911e8ba314ec141880a8a771744141834303ca14ea461c263107b001408241e588ba39741e98f792282114c21d913f219a04d43f78295112e3bac148889d107a20ec42a825f0caa0b0c1bb81d303ca16d411982d5041a3aa22e8c283068612e439585d102aa202c22e8e5d186a30c48a0806908a644fc09a87e70fd222dc45c8809103e44042b188c31bee28f62779122918710e48a8480b86864504405489b8876) (q (ReplayFast.packedGroup 6 0x466403787e71f963f647e9840b052a12a446291d2a3ff058c03c51fd99b2466403787e71f96470476951d780ee3c3c74785d923fa3c8c31f866104ca01bc8eb8ed2a3fb3364787803123f7038402887dd1f9603028fac40107fe11442e185d5091613cc36551f39f9a3f4a8edd1e710cd46be8d78ed3207246bc8cf811900ee476c78791f323ea3c8a8fcc7450d9547de3a5865ea3eb00f4213886323de402c78f8e8f0b6a075c11d8fbf9f7e01ca8f9c29b0c7a119c03990238fde1f9c3ec8fcb204547c6001807aa3df109c2ec900aa3db075c03991eb9faa3f8a8f4c7f523cf45dc03851e5813e47763ea916280ab08e40708054a39f0c7c37482e6a1e71c6c87951afa35e473c8ee8094a3bf08fc02b82c300a61a8c18a8003005a00bc12e9151875a45428eec47500d2467c08c807723be3c8c31f8451051a137401385d900e610143f684970a2e3fe48ee51e38e56197a8efc077051a009c2ec8401084a1a4478f51cfa39e3c8c7698f0f23b6359c8ef91aea3c3009c2ec8404a3bf01a403b863f08f6114426e919f023201cc3f68ff9051a009c2ec8405092e145c8eec65f23723c6a8edd19f0232476603991d78fce47567e591c2a3a7118466c803123a319fc2ef840ca39f3b4c31e8f0f235e33648cf811900ee0a3414e80270bb201cc20287ef0fd6125c3ec908722323f9412f8233000a074c10891cd85aa02ea8e5c1b5011147261e387230f1141762e4905ca38f169c2fc51c580ea02528e1c29b1fa53f3e7e790faa383119c15090faa36b111c33051af9da601dc66c919f023246d474781d700e61fbc41787d923823f8c8d751c18b6a172c0f6823d1e3d46d603b8cd9233e046401385d9080246d42128f1f237f08fc8dec07323771fac8439112a3731cac28651b7891212da8daccd9233e0464787803123670dc403940c188ce03028d8c5b50cc146be7f78f22a35b11e42ae51ab8dd2247a8d4c4df0a113f260748fc8a14f137c85351a7a1c201b28d2c7eb210e3f928d1c89510d546862ea86650dc210128cfc26b1da546768bb806ca3371b843ae519984e23b4a8cbcc071816190c3208ed304e23a3c01389af0bb21b2c8cac4a10809464e7ec87dca323123405448bf913e1ddc45f518f8fb2097a8c6c7770aad462e04f81270201034606680d1004146267e58078a30f203c3fc8078a3071cac32a518183ae097a898c5ed0831429e2b285089f7711dc7f548c588ee3c72423c31507b602fc423480b87fe1d8637285dc852f00f401040fb8fba3f6420540c180563fb203bcf2101f63c6c4058439087603043b080771ace05bc6ee812b0d3e0a5c0394077918a3c8c3b08155087211842328f0f1e3a05c46ee812b00e21f9c7e58fc702021a7c34d80011e4a3c7c03b87770bda0a547dd48c588c6119c78e81791acd0306790880b0d163c8c4628d670d3603048418f1e918b1a2c791845308c211947878f1d0d3e1a6c7928f1f0eee227c2f688bf889619ea405cf2101f63c6c3b0912f118a03ec78d8f210ec245fc405869f0d3601bc7928f1f0fce44c4853480b9e4203ec78d8761101644ba2e0c1df0b81202e790880b1e4245fc6b388bf1e1e46048178cd8a30300f4431909b8d363c7a817c04b012922fe79080fb1e3645fc3f3902f0fda3fe47ec83f30066201c26e84df1e3a04f484d88bea05f11dc239902ea2ff3c848bdc68b1e45135e37b80d909ad0cde150825e852f05bc6ee81550fde1f9c3ec8fc70202040c00280a1052205bc6ee8193180a302476981b5037206f412f83371276277414b831522a1458e3f38070a2bb1a142ad85df094e103a817cf1d1e1e137c817515b83ba00828aac5c70bb61b2a8a9c4f5113d454642383daa297070485b51458db2185c89fc5a70bb944f63bb87cea263137426f889f1e3944be09e8070a23f125c284509b8ac61644792872d093e143a3a3c09f020914de2f1840c81fb00ac02840fb9e4214dc07d909b0d3e0a1434d868b1e4a3c7c79180fd0b2e114c6038c0b08c211947878f1d0bda13a43bb85570cf612bc84b8747220d426e07d8f210d3e1a6c3458f251e3e3c8c42b8f1d08ca117484d8d6681fb03f46b350f1895241aa07dcf2121ba03ec462cf210fce3f2c8788d6702de377414288c4a20b11cc2f6867ea207139c4eb5101805601e207dcf2101f64376142806e81f73c8407d85970d3e3c92866c473083503ee3f387ef0fb2438429b8f21180e302c3b0869f0d361a2c7928f1f1e4643346b380fb0ec613bc08980170146080c15282a3110643fa866cf210d163c8c34f8f2510ae3c7429b87e70ec21fbc3ec90dd219917062e090fd8bd216ca86ecfcb21b943ee015807a81fb05bc4628ddc81f73f647908ddd21f60a541528ed3132603f431d826104be03ec0048876a1f7377423d8f21040600a40218f0f07e643ec78e84e7101621da87dc4e9117d43e623a8043011143760b190dca1ef1fd48bb806ea1e3055486ec8b900f943366ee84ef02260ccc76990c78c76431614d8260a1771574855c723078e443a51dc29f1fa526860b1907711c3000403c40fd9e423b4c148863b11c2276c4dc80fd100d22f62c584e908ee157229bcf21028a377445e84390d3e0a143458f2514763c8c2cb815510ae3c7423285371ace022c1488cd9038203844bc48bd828a377404f81191e42) (ReplayFast.packedGroup 6 0x390c097928500d2302c27790a30fde1fac3ec91192536019c06c929f1e42467c91c84511e463b4c05392930bae469294fd283253a49446b3803724361a6c78f90b922f54a6e9288d67250600dc90d8475253a3a3c20e928509de01a41268f1f0d364a6c790529da436109c941529ba47211443208a42a533118c4035285a43600b47218ddd023a49446b384751d1e428c94292629127047427381590a822244449876f10d20404000840aa52f139424f85790a1202dc402c80511194a561e1910e9da749446b39283006e01a40108ed303a63f8a949c01f0136084416a80b4a51f114431f928ea5230a8c152830aa51f3c8c769928d8fce3f643f787d90a6e4a2e0018fe2a437486c7475289898606aa943c183030a0c2a93ec49121a546a62b591a8a437486c931cf1b005a390c09b806d0fda3fe441187eb223215e424f80df0a1206ac26e84e502aa498c6ee521b805a390c0979283135e3c3c01192511ace01a40168e43180e302c90d900b07fe174c2e384970942037c78f889d00da1f9c3f58fd9223249f405b8451000211ec29b8f22a4373c3c90d928308663c7c4d7802324a2359c0348c07181601b494284ef08a24a1c2ec9195a32a4692943c69b1e414a163f591190fce3f1c6ee9283135e008c9288d6700d200b4721814b01be027c93b80b71e3a125c27485250a52101422885890e3217643ad521ba50610cc78f92511ace11e423d8f1d1e4612a490d919d10cd4a0e0168098a50347f48b740fba2de00c422e84a901f549fe2748522896312c424a527d8bb23c846038c0b220e1a1c791527ba47e45ba0fdc1fb0041465e14491971e4149e6178818aa4ef05642738100a4eb04bc8fe915ea4e700fc020830aa4e3009c27c84f722aa101229bc45f0a6d49be8d28450a21713940ab8101221606aa8b0c02b22c1498e0168e431e3604dc0a99262a4db026c05b526b80320842934d1071f75499e2b0855924cb1ddc2d25179a2f245ba931c1110136447624f911ca4c3057c2b8925fa4ae49760d588230ff1496e023830aa4af119492b50df82ae437c03c5259813e02da92bc15f00f149561e2910ea4a709f40395251805a493e03a8096a49b00cc2308157023a492e03c8fcd00d9492604d8116a48f18fc7ddc06b1f7549161e28882a48708f47f2524181c603f291fc7df247b45dc851523ba10e457a85cc47321713f462b4850681570a6c0eb8fd08017075c13381eb0156002a91cc63f1185489e03688b990061fb23f4c27d00dd01de36e9226805b01dc01687e9117243da91bc16313ad43de2e5900aa07343dc7e948b9805a40e401687e9085a22e478752358952486a919c4a91653178c594521388ca058c03e47e980ee1fa49118e8f005a402c2da8f1f04fa08ec9098fe88fd300b404587e8911312a48538889243548c62cb8526a437117c2f18408a34b190c879c6410d9522e645c90f31fa541de37382eaa0bf027c0919076980b103414a85df0cfd1fa66b3802d084e3c3c3f48f1b11723f4c3fa9177233e44ba19bc271066d222643488888fd3359c01684271e1e118478f80770fd23014019919f20be01cc79181230c7e377466cc06b09de1142602cf0f1e3e00cc23088b920be3f4c79187f708ee21a478e883b8952102a19bc63d03ae0cda016c07719b200b404a8c0510763c6c8d28f0f08ea010c90d522f84d618f40378877a1c221da916c26b00dd486e20e85ed1e46488c747827d027a47b476951a590763c6c03b92231d1e09f411c91a5225d20ee0348077180e302c41d84750086483620e85eb0b960ff425084a3240b2274365864308a120ee41d8f0ea3bf01a423d91af8c7e173490d483b80ee01a49028f231076302631f847b08a130160168c051e3601dc66c8f1f047e488c12a91af027a2732602cf1f012a01a40168cd900ee064c6028c09241a3c3c23a80430836467c348806f1e461fbc3f5863f21521f6484384511da613ac27491df096e0a540b98202a41b336478f920d229148ae23290faa45318fc88251ff88ca47fa913c3230e11489600f820ea44717648b85221a3a63f9290fc32305cd417e23085e320be231620690631fa500b64628425005948768709202a43717048cc520f84fa482a879d0f30fe945461b8806e805b3c7c4628cd9241e11d4021823f24363c6c0168e8f04fa03968dd806e805b336478f823f00ee064c6028c090bb2009c2028497233e01bc3f787eb0fda42a43ec90871ff21a4402980571e46000c016802f01ca3b4c90e8203052a0b0c12e86a322a148760bc816f1e3a377409590a6a43708fc034807701c2015c3ef91770d223c8c31f845109de3774091919f00e548660b78088a42f170c2ea83f5113a14a490ac65708a1483e78f920f1acd484e0eb8ed2a42313dc365520f99b200ac11f8053241b1f7c879d1772405231646290f31acd466632f8751113a1142879ccd91e1e00c48798e8f2332482e11c9088907720ec274845d1e3948261e18882a40f474c8a4506f824641ba879c07700d2301c60585d9004e101421b92071e4618fc23d85c108a2197c24590f2a40f3364787920588be20ec9008f1aa407467c03752018062424609e80e1212201b241dc0311076202420545358a6a21b28fed17900d9475e13e8fe723a745e403748c580ee3c3c2308cd90062475c8fe8f230c7e)))) (q (q (ReplayFast.packedGroup 6 0x4ae425b5381896e1db29b2d15506db009c202435b86ce0db41ad8ade95232a441ab89d9069a27721abca9106a20d5c5494a6fa6ca29c43048a6ea6f700ac8c480529da3115c2b684809547027c76881049523276c5488363153d2a7616782cd26f503260648aaf153a0d3455140c981922a7c1ac8a9281930d4c1b28a90818b03240628020a6ff116c83cc02b20f201ea9bec1490e9e14aa9bdc14907ca1d3c1d1536f850a4dba4d0cfc71f9611944d0537984760b640f853778b7a22728f4d1e924254dd606780209da3203c76853738de61bc434253718dd20ba29b7c28104fa3a524cec70f0ed61cd443a88c693334dbc9b88999098a26729b8c4c9098e2cc29b7cb27132e1344595536d85de1c2a9b5c28513cf279c32789eaa6d308fc11d8cbea43b1b4490e53678fb6230245dc84d11754d9630a860b16752d262258445168f1bcc378867a968b00ac02949a3808a10723b6c9a30eda2d1426384c316912d165a384cd16991db6267876d09922d129b1c6191fb54d865d68fd318491fc63f8806694db29b43088615166d29b6538860f14d94d7e3f3806ea6bb11b4243535b893e4d5a9acc1550ab14d5e09e933126ab3fec28453538d423b129a8c87b26914d3e01e841aa69b1a84755534b80661032158c2b100dd4d262ba84809817046c6055347823a0a140385345895213529a1c32b04ad4d060a28762a67f13d40b88558a31713948c5533d893e429a99dc45d0952224a158c02b21f60ac402953398fde01ba99bc63b04c54cd68bb90dca66745dc998c13d00d94cbe018840a8c0f04ac036421f843e181c120532d8c4e2692995c2310bf14ca63128252a64f13d40895325804242b4115830aa6471c6438d8450a643003400c8212a63f0a74130531d885a00f485c531b932a242420153198fa21f3c36b89a48ed71c3c3b5531787620f6a98ac39b123d181698a8a7114de18145365315a62a184c3068b34a62b2cec3038b36a62718fc33153118e2e1e12875c4df21d54c3e274930d88ee1142432c02710c94c2e144806ea11704dc84592d2a613111c84e8557079a1e0a983c63f0cbd4c1627492c2a607112c3305301828a13bc29252ff8e961f4a97ec44b0a494bee2c4918ca47b48f443d52f9a1c2429297bc13700d94bd622a858322de21fe43f8480a5e713bc08a52f1a10e0d0a977c0310685463623b918ca31346243ee50f38cce198438c90f2a3bb09c40eb91dca5db0bc444152eb8246027c03687e70fd63f6488c8c06a5d3172c7f74c078816301c26380b6a32b009c4d79194a5cf1d2c2cb92e58a4e4b8e225865ea5c301bc96ad17725aa21ec24052df8a464b76321864125b7128c96cc4a10d954b5601887e70fd63f6484392d4a5af038405b52d580a2131c20552d38afa120243fc47f10fd4b4679f8f411e663cac3bb847709d2155a967c7770ab54b361389098a5971d2c29148658bb22192964c1d703d94b1e434887ca117422c03652c5a266143a961c4790ab14b06845806ea35b05e48d652bf8b56169c010841f083a11c480152bd8b12149a95dc47114f14ae6238841ca56f3f2c95052b5802e019a959c3ff08364ac625084b6a53b1b9c94e52af83da000c02952ad852a0982955c4a90a814aa62d386caa54f13cc2788e42a54b08ac0f052a38c76201a950c03308c201e2424c86910914a7e3fd9256a53b081c17250f7886643da94dc47322114a5e14f807ca5270a6c12e528f8c7609b412f528585364a0e31d825ea4c704549228110a4a3001412f4fed88ce3fb291dc72d0afe143a90ec3130dfd486e1508fd2a4070c14154517fa2fe02da4a8c76712a1465e29385250dc21c64365517f800201428bdc09f24ed437e39183c70f05426e880923b0fed3c8e277818f078a0452790c8750e653c7e439886a9e3b00cc29b886d0ff628ea78dc48909493c3e07a86489da713e427b8e438b8617543654d67813e459a605c02b22be1f7c3ee876f1f96437a603c4bf0815203611685af03c100b693192511ace00b423a9283006e01a46038c0b004a109c20e83ff2016169c25184a1113a1b2c2288643220e45fa016c02d1c8604bc4064e8f89522b226eec0d3097520369319283004a37744068e8f03c649446b3803700d200b47218c07181613bc90184510fde1fac8cb80df105e4464769900b07fe16d437285a9092e128405b86cb01360014392802103da045c0f0823302fa0bcc07780669da737749018e8f24a2359c034880d09de11448cb8f0f250610cc78f8ed3251e3c82769d2830866426a6eecddd005a390c9288d6708f23c7478d856b09be127c284921d1119093e123824e9bbb49446b3847b08f23c3c9418ddd1e423b4c7878f1d09520094791900b07fe43dc2e184a11e3e17dc25a8b289da700b4721928324a2359c23c8f1d08f63c8c769923d10cd37769288d6708f645ea406c02d1bba052c787880d2506009404f802d1c860ffc24b80df016e44643f59202901b027c0168e43101a486c78d80df252d486e901802d1c864a0c06f8433004a027c74781e324a2359c0348c0718161f9c3f58fc7223249dc05b8f1d092e13a4202852908a2485c2d4919f8dbe1772406c09f250649446b3802d1c8611e423d8f1d1e4649dc40688691da710cc91a8f1e9d1f498c9288d67250600dc90d8475253a3a3c0118c07005a) (ReplayFast.packedGroup 6 0x305c60a85d9135e0db425091a5068611443ee806926b235ca9f2c68f24023c629a8c42f0b96100297cc0310fce3f6441d482781c245fa347c68f1e5e209c016920d8aea4cc409e849f25f13ffe8bb9350904f1a3c79784690846488c74b920d090e158ca358edb104e4f94007806b07fe379c24b84e502564d52413c1d70cce4c4c2da85cb1e863cf411e92c9104e3ffc7f153e588d24c8c3ae919b0dbe4f52906c42324460a32347d46d182e305434784a3234a4834234842324460a34243851b0cc54836070802d241a11d42398d731e864f9476d520da8da1a3c60b8c1528ea3cf421285cb08020034007920ca8eb08fc60b8c1509464694a3a845109da390ca3d547580d651d40918de6a8f7145432f546da3c251e474b8f3d047a444c3ef917728d951d603494391ae51a3e36284a109d6478474b94791e7a08f43478f2508d2108c9e293d5001a003c76d841d24721144521865904e22952347c4a123c23a5ca3c8f3d09d651d46b9806924721a3c7a15479884a51de2e583fca8eb00ac22d84eb094208f402987dd1f9601ec14a868f1e8618fc91c84730cfe006c007849508220ffaa39c025084e0ffaa38c2b700a551b6037946b84e23b6a055c7dd1f961f7c41b80aaa3f700ac8fd5465891212d22dcd46d1e5e04f42dc828928ca01ca9b5c23b28d516e6325946d0ebe3cbc0f1829308da16d42dc8f3d085e121c09e936b28df071c0a9546d88da0a24a338ce5047251b403787ef105e51ac2dc8f3d085e04bc24385951c9951b6236946719ca08e40f1864b05260a2403987ef105e51ac2da85b91e7a10bc24383fd0a3614749b5546ba5923b6aa34c0911c99519e218900b0b6a515c3f494658fde20bc3ec8edb03ae4b2415b9282a8c7488c2e98f410d363cf2a2bc28504fa3d049118e96a4bf057c92f46838712482233ec683088e19f281ad457206a48728adc04722b520ee22e883aa8c304f409d8cdaa8bf032c077545d8f0e40841e083a48cf319d433c84508e6b1c4c39a504b80d6412aa2dc6cf0c260c6c37f5085889e11240349085055551661e182a6a65b1b6c9964861862e1b341a9871307b6218439954578da20b6aa2ac6e305c9514e3e183291fc151461388e3ca89f09e470f544d829250eaa25c6d70e0951260358069024634ca387c71306751bb63c9870f0dd9511e1d1944587860d22a21c3c30d01510600e800f00ee26a4108483d8db229a212ecfff1f8e098412e844110793ef67de81eea87f162c0e8543d87964c42a1dc74f0a4d1c5638a86eca87300ac8fe8052a86f0c7c373820105d150d61c68290a86710a485c542f8dba50ba7e7c7e71f961fbc3ec8fcea863027c05d542f86461c2aa16c3230dba0b92602c4611809214e42987eca06f07f414649338dd240da47ac8f512661414495542ba10e013aa14c7570cc5509e135829b27d201f400180f904b941b60a4906ca84b489c05a51d984f201ca497c26b23b123d647a85010a0624ba47ac8ed09fe23d2209c0d508264192a11c7b51fc1413e19487bd209d508636d8a68a83f1dec0bd855ca83b08a4129541b87220fb2955c4df2555506609b8070a82f075c7f154118eaa1b2a080c4e908d65042050c0a1017e0402a0ac0430041504e16e824b041550462c3855ca81f04ec03952f180564bc43fb510188ca440298fc63d263d5036192822504b1502e1828250a8130c841715407a10e44e2a02c0df0355500e0f08020a80300cc29b53ff81b206c284dc02b213546268c48050a7fb03844af4b318df615dc59848cb801a232a9fdc01914c610729fcc46908564fde01e841ca7eb169c2fb53f3a3fa013a7eac271066e3f5489753f180623f948c98536887f13944eb443da6661fd2003c43d000e10fc9f88335102320443ec8262a7e30cd4096810482db028c0b68110a7df0c7c17153ed808642e29f5c24303ba082a9f4c29b00f5175e2eb85c50d954f9e0df8088a7cb0a849bf53e3804a100a9f0c3930ebd4d662309358a7bf10a4243854922614f763ab85950292199429385d70b8a2272602c0331f963f64602807a9063083c10681df05c21b2a221c63b04ee0cd42218831101e1f640828005266d4a7e8788033253e21b29edc4e5024204029ecc58109014f5e219900aa7ab108c1fe53599fb23f2c019906b00f2129c9ac53d3806210329e8c3d9271d4f3e2e185d5279b22742915281826e4a029e5c4892793034c25b53c78b9a199a9e2c42307fd4f0e09b93c18a16469e8d3888ca77f029c24a53bd8b1a121a9ddc6e109494ee63a68666a59713a42c492caa76f04dc9aad35500e14ed615c81ac8ed31c3c3b4525b808a496a9d9c05f0abd4e9e0c08116941328249d38a0ca76301840e080eca75f0b6413d89d8a75b03b43b653ab827604bc72553a9825226829d3c4cb14214e960188050a7472b3c2678ac0a71f16140d84ae5890209949604983a71e260c0578ae4a11b42340364ae5815a2b924c6c02b0685260e4a08983016626329d0c04308ea106a898c47322614e7e06590d2a73b106c24184710b454e6e015845b10ff21fc028526b801a49aa9ccc455272f160c2405395803e08422b9c57309014e4e0128404a7231184835538f928227cc0588a08a71b116c240538b8fc21faa880c16322014e2609d9387850e01ca9c2c51b27071b843ac52b9a1a6)) (q (ReplayFast.packedGroup 6 0x2daa66c68b19f9528e1e980df2945532e1e08786868f1c941a354c9a65e130c9d252bd8e9e4af2a63c1d705b207aaa62c1df0b65530e34b8caca9831a8465552bd89d24af2a5fc6971a3152f62c485228d0b1d9434254bb872e0842a5cc4bb0ed9480e1809202a96f0bcc8b244ad86ca0c4a1e8c0a300410b8e16682d1042106be0fe831f072e0b8a06dc2d91529030e18282f301dd02be1e88161035a02bc0d74035813a00d406d84ad018552d62548540a967031c18544438c7609cc8c0412d89ca04b422154b18d2e1a947d554af87860aa2a56c01f0415518e23a9462a95309fc31d94a8a957316c01054a98fb220bc96482b72301529627294a4910f06c4443850ea39b473410954a7800a02eaa52c1210a11174615281850405091612285d0a94704c40d847fd81ba45ec08d809f0ff915060ac84e70a8152862778112a93f465c228549d828e044a6dac069006e008c8564209824604bc09e8db483f708240fd522580224892a4dd3df022a029c8d2549984ea0a1c741488b8256222ca4bc4e50256142aa49c1810406524600b8116a91b1bc437a81790ac151a62258662a8c71bcc37a8043084151760b781129c8b04f409d8e44a8af04f473354418de610828d4c1372351509632f844b0a45507e2738806a533137c31e9298a7d7139426f8df6a7bf0b4c1678114a71b38940958daca6fb16d432f521189f248429b8c44b0cc94dae7fc90eaa6971bec26d53158dc60b9a95fc47901114a7e16e820c85cb1b9c17252938dea034c18552378742041c1d451ed8e9a4c428d8c7570292425a8c3c72b0ccd454e23493dea2171ae495f50f18242442a449c45d112502ae13380aaa18f4134a2e48618f4a21821adc461253d0d5e1ad8356a18b139c91b4aa382462a8a81ac26b23d922fe23b88be80cb1bd40324313862640d247ac11911e9406e7d99440a0071644a0f40078012001a800c46121e13d0e13690c6859316c416446ed80464faa1d9c3b30dd91c56230934a876f0edc38a4f4188d64ef279ec59726f93cde0b891529e5f11e40c283cb0111379e3e090069ae70c849b84ce58dc64c52630c0cb20c9170632285c098b71bd48014c558db24002629c4470cc50b8636582e10425311e173820c97cb13bc0a28526978b160c9c64b858eae305a164c7250c910b1e80d867a81730b2462382c7170a02e40978be4817301b41638b850592311c3f5911901710b2e2d38bc48173009421883ff092e0b2c16280b901be2f960488be4978b186c52142c785960b141638c53266204f43f5911901c202d2163c02b05960b1c6308be518b6137427784e9178a3154091810508ca058c8c34c61825e3cbc40187ed2145316e62d811901c2339262dc2c9188e165401582cb058a149424b80e10172200c3f18342980713a42c5852497f3174c84f42c99bce0b241628d7318c2300c62d8bf904fa1fa43f7882f236207ba62dcf370d4a316a79bcd7318c2300c6f385cd0cc1300e1638635180609ac79b90c49ae7300c1428d729e6f1f6499c4f2f85960b1406e80b49e4b109c8054edb8862402a74bc593090d39362768e429bcf09946018d739ae61f643f7922c9ae70b1c164929299cb0b2c1629424982f13bc0a38528982b05c427a8143022116e660a8c170b72339476d8f25004a10c479b808d1ae6402c1ff86e5092e024472694571d2e3cbc250812f01be01cc3f387eb1f96446405b8001013e3fb47a18de69d2f3b6c79285b919ca10c4a2b80911c9a402c2da8f411e7a4bdc3f7882f28c64dac74b4f43a4d23d0a92fc56b09be4d5a79bcedb1e4a16e4672948d1e6e3b6c79285b919ca497c0468d7302be51a292fcf370b72339476d925f1e49291e2548a46a4bf024476d8f250b723394218802507fe125c726808d0ae2037c6b9925f0356523e000881f0ffe02daa46c12f28d1519e2b884a908ba15027a0cedb1e4a16e467290f728da3d04a338e96a8d717fc316506b865e1c2278cc87b29293b6ea47887b29223b6c3f3948d292639342dc8ce51e32022c6b94f19a91e21ec34b8f432922219c3fa94931c9a16e4672845b0d4a3cf498e8f19006651ac83580790a663cdaa4ac45b2691524ea47887b0b06524634b8f430b72339435284811e7a115498e8f18a91f45dc76d548d8aea3cbaa45c469083552262388450a90f20ac41c5485805220eaa41d38b00dd3b6e9168edaa903144c228547f88ae159c240457388ae15caa3ec4df0a15501ea0387eaa2f7046c8bd525982364962a3ac6db0e091a3e2508511221116e63478f4128ea1a2c34d8f431e7a16e4a368e96a8eb1a3c7a086a1005951b621793e4a5c3115497053e58ba645c2977c3f309be11744034ff18b6a0ff2347d2ef0d1e3c647f8802d08aa00c43ee8fcb1fb24cbc25393e51c9a51b47a194751e5e20ec79b88351ae6486c76d54758d1e3c647f8802d08aa421c43e9348a8db1a3c78c8ff1005a1154843887d28da4d24797546d8c7e1a3c78c80311fe200b43ee8fd927ca3934a3a8d7300d24c3ca3654759fb251aca36c83b1e6d51ae274858b08ee4d629f2c455210e21f49cb4ff19fe23cdc9f2886d08fe4bbe34792ef1e314f963478f19248700c441d4ff1a7ca3cbc3478f1909d211ac2c3912b1e7a51ac74b9243047a1f749f893591e8635cc0348ff0a8d713a43478f190062) (q (ReplayFast.packedGroup 6 0x2fdc97095da97af09945eb8be6984b4bac8464bf785a20b342ec821084172db416882d300d2008401495d11702082c9078bf684172db416882d300d200840218c252ba22e0410595fd84ca4b82105c2fb05de0b44166820aa14b15d485255fb8b96109420055f982e2045a026c00300992db65b6802517d311f404a4b6d804a2fa45c08025004e2da43f487ef0fb209f45b581d71fc62e1cafc828d16da3ef42da8feeabf318fc01282ef05f60be417e86a52a9257a43a686a7171557de16782d302de050c08755f58e9a0a325f4c02717d22f9e13e826b17cd2fa6013806f2bea4b54af98be8abeb01bc3f59087004e57d421291152bed57d6013800d2bca1b2417e93a1096e539cafa86a52bef57cc5f955f5801a0bec17c8863055157ce07095188417084c10585d304b157c60138210abdf09ac60055ed88fa025aac3c29b2b0d57ae3c487c8a197432c10155e98b96197a24cc4991095042628c8109029d579e01593e8abcb11f404b80992ba301a4ae855e3804e0a2c5eb55e18162015aaefc5d9051957767e18442833b300487b8bfe833306640ce8195141906664c881991281576e5b7823917d157663528ba8abaf110428654fb859e0b4ca7d55d583ae07ba95bd2b70fcd2f5e16882cd0bb2084a5d8c119027a048c5eb95c91761574e03687ed1046501214bc2d105a60a5aae8c03713e9284e509835913f5573e0a395c8ab9b1474ae455cb81ee0532ae4c4ef27bd571e34b8b86aa3f43cc3a88666a807010c23a80692a3e107462d85f1280552ae021847500d2547c9fd94aaa30716d48c18522ab8b20740d555c38b8e1922ae0c42527c956fe2d685f8ab7b1acc36284890bba0ff2addc6e70d95459e0029166a6ef3fec28745c98b924ddaadcc4450a5156de13c806eab6b060404455b380624542961c4f503024b0aad8c74b284939362758e4ca97b13a4a5e55af913a162429187cf09421dcc36555ad8666045aad5c15922054926199815524915246a488088ab5321ac44a853eab4f13d40c0811090930fcc26f8849248556962d48648ab471b8c17555a1a2de0a248e9559fa34a55d2409c81322f54e66851917710f64e62acec2711de1566e09e912f267b4cf43f649f5804a42b244cc13b13e9204e2a08813113114de0008536ab3318440f55597982e00b23adc6c10eb5565616c80b4a72f032c25d481189ce049419a81d70c7a09bc408874683df0b640f7523da47a4e5a7dec13b05b23ef403940ff84ee03fa99ecff926792d4653e861516a120b6401882cab270ca43b64ddf8246377a99dc57126754e3609b938cab0b04f4ac250518d664142a7bc6430f05286608b81110286443a440c7572a391f5e50b8a1d098a286216bc88105ae1f5aa08c74f2a391d0e3a194109d0353dc14482791d0156464f289b90a66278aac7c32701dd41868308137023a323aac6c13b02463222ac5c6030e2954e604d8c14a7b70834912953891c3055c47093daa91754d4706532586fa045a54ac03d0856522a0f3ca5503ce2a524fac2d913e908be992822f061501360f58001009a02d2ac4c74b0b2e5092ac3c15700f9561609d8f2aaa6b11ac2c39534ab071b5c3ae558189522e662b78767169d2e5e5cb8b990d954b5622a92d4aaff112c294557d88b23672a95c63d2a5555ee26789e8a2db161c8b6557988c21194788557784e2356aa28d4511c5555d63ab8664a0c341846524a87950e1e745335573865e03baab8c3c10d0155be1e2818eaadb1bcc3778630aad70c2417b80eeaad30b34168820aaacf0554950466f9fa619bc38a5565826a04dc66d55639d2e1c243195561814e1b2aaafc12f00e555762d68450aab73f8438486db0a5153c616694f0aab3051c3b140ff866a4cdc00280feaaaf1f0403b5487a90e4b22aaac141025237d2aa9c4fb08a1554626e8116aa9f17b489889a30cf60b1c25b86c10f09410e821839ea6d74dac3f6554d807a107aaa5c6c10eb155265bf8b7d0615551e2ca8526aa8b04ec7945543827600b2aa0c13b0b7146260159188aa7f1bc433e553d89be141aa9dc1231a4d54e61c28114aa6f0b34167839eaa6b13a49ac5533a81e00b2a98c6ef0de21f42a97c52b28421f4aa96cfd9200154ae23395298542408e811806ea3e301bc3f787e70fb23f2c8f89282aa4f1fdc4349000aa4b159c847425d866a04a412e9162aa470bcc07855218b264d72a8fc0430835547627781470a4d49fe2c3927eaa37048c036551984724e2c3f455178ae252d2944c4bf251151f62b5947c917f05e445f54e1a9c2346aa8ac33504b9544e2c590cea92713d4a49551188ae543e2b6908eaa1b0514a50550b87ca050c0e8545d828a13bca2e55099eee440c6fc541f88ba507aa83c23f27e15416345869b1f01540e1ec81b0aa03077c01054ffa9523b72a7ecbed17e2093aa7dc4ef022d49de08e927686630b7419854f9829214aaa7bc27d1d4153d60918e12a9e709ac78254f1863a0c2aa77d22d1e1553b61358ee29d1709f41358e8a824f038409380b6a9d7162c274888ea9d30cd498f54e788f205e404454e5a58e20eaa71c6f50de2156aa70c17910ad537e3dc82aca9bb05bc9a054db851e0ea2376c2910dd953661de83eaa9af0ef415454d59fb2490aa69c3d51cc9534639888868edf1dbc93b510d82b244348bd54cf8262) (ReplayFast.packedGroup 6 0x23465e81e52177108c8b78e9ea07b1a4c6e3962f0fce3f2c2bf8e89207a353485d95871c5142ee81e8d4d0af63a24b1787e71f9615fc85d503d89d215ec23586931b8e2fd45f98069011e114471492dd257e40f20f2c57b08d658bc3f688231e82121c764858707b207928fac42b090d45e60159178978b190c223803d28e65804244841a8af715ec31f962c8af73aacb17917710f61fac843857f0af63a7c2388bc5084e32f49a48eb509d21144034898d1a992f162bd8e9f08e21a4c6e3962f22ee21ec2bf8bf517e647d420d84af25163ad4274845100d2003c6a684010baa170c72181230e7e4f645e288eb1d9238a40e295aea51758bc8bb887b0afe4d228fac00d002a47d22bdd62f0fce15ec9458d4c8af758bc8bb887b0afe2fd45f9806908f2114427492a71d6a12042bd8ec9299f1984afa865ea5173f647e58fd30e2a19bc14a85df1d8e11dc33f46938d263534744962f0fce3f2c2bf91c3053609ac74f90230c6a522285dc0912bce32f2349ce892c6213d4b1787ed10461fbc3ec847921761a4c75a94cf1d56023c0468e2928ae32f406e826b2a063b242c6855d0eee49d49458ec6a99f1a4cb078eb48d2722042c385891d563b249238692a1770a347498e89217638a41e9813108f258c427a962f0fda208ca679633197a03740d885630aba58d68558153264d58ce0468eab0d2e58caa67ce931d1242ec71483d32c6258bc3f688230fd64464a678cbd011a3aac3538ec90d2e57bc76354cf826211e427a806b01ba06c42b1855d2156045c00b809b1e5e491c22894cf0c86125c9658782a17711e4744963109ea023c755960f1d6a162c85d945cac1f58bc8bb887b2c1e58ce9238ec6ac6313d4035962f0fce3f2c0aa81811a9a15fc03e92a105423a7c91c8ec6a91313d40359488ac5b58b475546938d263b1ab17d3311d6a01b4b1790a31c5158be08c813b212e1d5c749562d8d2e3b1ab15cfcb1fd958a696e8450ac4f1fd4433866eac4b003402391c70801588e0b89340ac431b6c385561f83021572954c00d07fd45e69f48e88a27b164489e512789e213cc22584770eee4c4c330867b0e8a4aa2823d127261d23e63a693128aff587c714857f1a9a116c75584651d7a119c76391792c2e3b242308e9f08a60f64049803d08365884762863f1f76121c6e385450a9615240ab92390d02411c47c56218afe35342338ec708b63aac2328ebd22f25856b0b9614ac3f15fc6a6845b1d56119475e917908a658762c78486ac2f16349ae51798afe35342308e9f08b6108c755457fac2e3af42318ec708ae3aac2bf8ec5050a45e434f8ec92a42566c75a5179ac2e3af422b8eab084645e2b0dd3531d555866792876128e5585eb0b8eab0afe4d4ab0bd1790afe3b142298423090e1634b0ac69f1d9158462bc935aa8fb023c71451799d3e1154755857f1d8a023c0468e29197a45e486e457f80d25844714857f1d3e117422a845f1d7a3aac763808d197a4a040ce8eb48aff15fc75e84571d56118c7638069247218fcb088e2917ea2fcc89b8dc709de13dc27c8eb5026e4bdc3f68ff928fa1cacb09ce430cbd15fe03484530afe3ad40ce8ec708b23aac2c3960d8846121a2bfd6111c5204dc2bf8ec708b23aac0468cbd25ee038c3f688230846540c7a08ec88aff5844714806908a618fc91c8fbb2c26371c87c82951d1209aca0a87ef0fb2434474996150cbe1cac3a6960d0afe3b22b0acbf517e64a9ab09c0850aa61a02b08c08f1d5601a422b84591d7a3b1c0ce920d1d69583e22c9348ac1b04aca4b888d21c201c41358e8883cb079475a52bf8eae49fa89bd17b023a3f1c40e808d226e32f281ece93023a40f41e990c10fce1fac3f6908710464afc071916f03523a7c0aa90f9052a545474452bf811a32f22d7c037257d08b611685af0bf5582e36d8f1a895b1e94256560783364c5a0e6c1cd064e517a548c5d91db50d5e54883572c0e27c41a789f2ac0f0d841aa89faac0b5814b038b190f3a2d52b04c347078a1d8ab03c79b0f662c82b02c7af0f5a1e5458e56038c8216caa91c3052a4558067218f24a0cf13a48c6906710ad515e09794568a9b15342a38450abff1764afcc027041d57be3a59312abb704a4aecc28100e5540e2bf9502ab8f124406780a8a84f1b6c384541584d650629bfc04308ea10725e0c23917814d8611c8b44a3a3048c8ce4c0189ea0b3c16995f8978300ac0558b4496db09aca9542d180d20b44169941491c70514ae4419d8c7e4c3a041c083033a2f0403a8b6d0d6a1b244718c5118022e0499887e71f964d842139089894a0ffa600c19d01062f045ff48e3810606745e088e317fe2e02471c083033a2f0403a8b6d2bca238c9b087f522ee48b46004bff81c24dfa5e0c29b1801238e03a82fb05f20a5c0358c012bde0a9c5e0829b1216048c148814911c50676041819d17af01d45f4420b85f60bbc12c8bf6833b2db40ce86a521ee2f5c5f9419da1ee1a9417d82ef03c6094c041845b00ea2db4af282f90fd21fbc3f387d91f96082c6108297007a01ac153819d177a0a6ca1388e3084e452a105d1c317fd020e0418bad04162d7487b95d897af488c0318bf68417012c5f4408396da0b4416980692ba20084014804304160204041908917ae2dbc03787e72b8e3f6431f845523a142265eb90890466))))) (q (q (q (ReplayFast.packedGroup 6 0x116c85d4f3388ba00c42b691a29e6316342d64f19a2ee3c6266ec26b198916b666e85ad005a1a943508f3121ee3cca79ac5d31e493c460ef85f32c05337666e85ad005a1a5c35286a11e6a3cc47998ffd00de3c9c96a8f109e4f218c00695fa90ff115443f4e918d8a1772723c2c7054d35ae33d82c722d116b67488f1123e633742d68f271ad64a047234d6ba3e63a4478885ad1e4e023c6b58de119b90ac6433886d22ee11fc3fd82b09dab10a47644e91a2723cc421484691d223cd485c85ed001a3ad41ff4e919d221a2c7994e91a2723cc4a368e91085211a42d68f2728f23ad42f68f35027a40d476a5139a2721a6c799528b8b324d7289cc6911e6a11b48f98cdd047e4a2c74887e90d461fac2dc908722923c4421184870b3244e4723528b8d223cd431f91f319ba08fc91185d9084619847888265244149161ec85b8a437402c01285b507fe195424b95d6a3e710c480585b523e63cc4a3690f71d223ccc3f487ef29523b528f9c431201616d434d8f3315223a4413e823b1fd2075c76a509b888e197a74fc6c50d6212926f0c033212116b674f8e470b5a024466e45ad9d3e391c2d68de1011e35ac8e887f501823cd474f8e470b2a426c7989137885e4d7284dc5ad1bc23a7c723808f1ad608fc09194389ffb09ac76a4fd788524d72763c467252d3af61ec80e3271d3a7e06f85ad1bc23a7c6b581570326062408d814b032624dc0768061137d3a7e2d68de10326052c08d819301be023466e80ed1d3e200c92c84971d7a1fac843916f1e22108c4a14ebd80e64d1c13e8f3323c23a4274fc11b0fda1f8c039934722de09f47998f111d22303e2119222981b09e484a45ad981a33742d68f1100623a7c93a8e46981b01ac2778ebd08a218d42d68c0f181a023401284311ad60ffcabc84a309424b748838f331e6a3b5413c95289d7b16b4788846f08da35ac79a8ebd1e62500443687fb24363b5275ec4471d3e391c21780df1d7a3ccc87b85cb01da0ff432f8521025e250a75ec46d0d163cd22d6ce9f0846303c6068ec70b5a4e8404945ad8b5a003402292b1278916b662d806b09de11a422884230b5a045c3928ebd096e0c048874ebd981a303c3928ebd004e11a420e84891d92164c2dc8fd71e6656f485c86891e693f5e392863f28f2443c17f95be8b5b3a7c72385ad084611a406f811902aa034c95980271d223b242b181ab103e45dc03982711da93b2623484869d8f01ac277846908a2009401e8ebd2566106c39280a301a6045a2d6c06b09de11a42288e9f181e30347638ec9022a005c2d64ec989de30346078e9f1d8e01ac23484510e4a443c18096091d9216b60538c5b084216b424291969d8f13bc7eb8ec702293f5e2348ec5002e029c25b841a9d8f11a47628ec71fad3b2600b80431d913f5e76293a10836005c764d56f0ec53b1e27791b718b614a492287629d8b0114051841b01a61d8a75ec42308024f1437285a925b13ad620c8eab934646da74fc4ef00d6303c6068595028a14940b684a1096e3a7c234842308a210642d691969d3f023c6b5957901223374070907905363b52745c2f1054d3a261428e8a9c5304f47fe4dc782824e1a6a6d063272132f6a5d820e97eb0f2c3c14bf38f223b0a5add1f30fd12b9613e82851d6d255e36490d28e3b1ebc38e48098f2a1e743c78b1e8e3b1ea45ad457f85fa1b2425b4541864a53620f2c571280901e603c8eb503ca3af429ad331027a4cf203ccae51d56255c03c8091197901e64048ae51d56255c2ca85411a9a079475e857f17ea2fcc0158e2900f244040aa8dc726825434035814509de004400b80a72a8e149420086e10e3a0384365910b1d3e12a429a932e9c5315049788d4c92af079475e85411a9a38a40af857f12ae426c65e49579c52079475e85411a9a057c4048ae51d560d6c74f8469007a106c0129473256629e406f80d312ad20262a08d4d15ca3aac0f28ebd101238a47628cbd08563a22762c54122ad20262a08d4d15ca3aac0f28ebd012232f4015842310123a7a749c03110132024921454195ca3aaca3e928b197a2b9475581e51d7a15fc07180fb0ae23a7c21193a1094e316c7638ec521ba1f9c3f6886f104615046e3812f257e3f5c0d88eb502aa0f4c3b181471d253b1e5728eab03ca3af489b8dc7251632f407d8e9f084615c42378069090e4afc75a84ef0b2648e476486951d8d4afe26f935a8ce719cc11895bea5172b940468eaa95cb079475e8ae51d6a137c2b6935aa4633c94213803d221658628f8c1232119468ea728480a0d341bc834951aa2f320ec8d19466931b421c4c650fb825e40cc8514ae5a6a6079475e856d0afe1a9c76486971d8e2b94af750bb8ada12049639000a07b1d2c9184e8986b63a7a412c15f0ace137c2848885111a3f2c41293b500f92386012900b07fe1b942d485dc8af70ccc98f41e583ca3b149a6857b197a0794762857f011a35347448693850a0a6c8f8457b8d2615ec0f28ec5050a01bc3f590871c5242ec470868b1d8d23860f296151d891a4e0f2961a8af70794762828500de1f9c7e5857f011e45e46a641e58afe58bc3f38fcb1fb215ec23581e51c52023c048858f1a9a32f487d80c1052a3b1c31f867f090e177c21187151d3d07963498dc7207a3ad42bd962f0fd6421c3f38fc71f9615fc47081211a9a) (ReplayFast.packedGroup 6 0x289c514878d14552a363d08a1a940b1e8450248ed91da23cc26088ee83bb07741074a8b827604f46ef4a89aa9a106c2398a62945f1bbc37887c8944b17343194a1b94621e5451a4a0594621eb451449d3940a185430489d2940b27543058a2e8c1b27343068a1a93ff180c3078b3a938b2cdc3048b34938327fc5008797140914f65448a8d15162d6229cc3bb221d13fe27f8539144614f451545398a7214cc51244ff9386270429889c485cb0b9c357910e844f27944f584ff13c107ee0fd82e48447089c111540b86564ecc02f940a824f127c0934a718df629c2994c32d265126860ab89a12b8920767e3881d03c9520e2258561213a19d41e5858d0f0551f63238450a8cf10e49ad54558b1a44aa8b5c4e522d6525aa15c72d21d54b4611e92d0a4af057c930948f03c947c697591f09f9b3f3492b541f88c24e4446284a708964632a0bc4ef25e950063828fb30dae197a763c15f1d8d4f7695093910a66120239cc1fd0e71088e1118020a76b16ac01046cf8d9e183c37f53ab9bba316c25a848f022d4e6e38f878089a712a42b784d2a5a745549b286cb0dd2084a604c06918114b162be92c525a54e3e194955a9e431b4490e8f2111593cae8bc8f2b197145e611d82391a052246706815f1a5d1dbe2b884e702b21174a5a9179112200043b753538b560782578caf1069a2c6a9a6c54b1bb94d1e36286bf09f5212622e8848a67b1f1c2cf4b1783c21b1435f85b12aa52c2e58b8b0b097e2c3a545c60b15154c360af81571c152a2630a86090c1e2a2297ac46908a1105e62d8021082e035425d52f185fe0bc412852d182c64dea937d2a724dd4b1e953865908a14afe31f930ca0bf1a0433d82310bf53f1682f8fc522014ace97b87eb2232421c06e812f093e45fa958d107261d4a5e9ac844b180949f60af81e4a463161c8f9c46b090d474606f9258a3470a94101519d891a122c08a51978fd645ce843911922fd22ee3898733067722ec19d4739863e515239bc4110bfa0c1483246a98e6e1aa439c51618cee30ca8aec2cd063e0c2a56fc79d16ad0dbe1b7835d15bd452e0e783e8a27311bc2434ae381260254491c595090d1ca622284470e5123fe49384c912450d861b082bd056623fa1b0c8fd056e242a1a7c34f06d20d8457150fb8b86481285cc0252461404602194e701313cfe0128427007a019a659ccb31e7308e4795c23f00f132ce66f823b19653c5614091728417009c1054f11862a581a76bc3f3283d3a56350950482b71a84a58403582b600d2430c3ad10c1392e13394168b8b17147884bb1825e2ec25fbc02717ed37960bd94ea9adf11e4a4640cf819e49f25e8d5e517a131060418c4099c311dc8ae4c13aa624042608c28b27b920c617188308fc3112c8cb46ed8e3e1142337c23f0fc10b263378ce1059200b48b986ed28da3ce411f8c1129051bb637685b522e619bc6708e95047242e47f44c118cde03846704a3984721fa443fcfe90fd6000ca1546ed8cde338437695f31d291bb68b9866f19c20b24016946d22e23ce4211823f24423c52337d173059200b40468d6f0cde4eac376887e922b15e49aa46ed859200b46098c11011a35bc6f286ed1e7e11b43378e4b004a10c41ff8edb0dca00f49fc841b0b4e17d424486cb220e3b5c148829b147213ccb0b877d08a216e41f68fb3122928e62d684b702be0c0406982a714711bb679c8025059200b421883ff1db602346b786691e3a3c5401e93f90b4e0b2c8e39619216e46ac3764de5859200b40488e4b275601cc3f387eb1f964464164802d011a35bc012843107fe125c06f80b700023fb479f931d10ff21fc78a466f85920244016458181be136a22cd16125ed0b266098c110b0219bc725845919c2009401e8f2b28e6125c25184a10b06037c09790a321f61fac0aa911924b202dc6f2809b00d613bc08b802125360b24228948908ea16b40af8d6e910700942e9824d080608348d590b688b344e43378e4b01c6160c2c0939b090235bc22c80431e7e218c44151398b0219bc72580e310fa421c02b8239047e3a54ae08f38a0d31b9425248838d4a3ce2337cf2b227219bc2d6858b09d216042388c131822220c670808b084e51cc7928d6f083a128c25085a708b61b2c76b914b0aba05540b88de520d245cc220829b2045452e2388427083a3c943be87170596452c84b4883a272160433785ad08e213a42c588831ade01a40bc94e708a2157433a86971e7d220e2c0866f0b5a162c27480e108e2116c07e91890fbe421c0aa917710fa546c03693d91bca04642dc950d0a4e400c44151398b0219bc2d68017005200f4b118ce11bca0d0c8e887de8cdf15b422b848110f645dc33745819e2a16049cc8e4a8b031604795d20d1e5521fe4978ed68b03160478a887f19c242ee96a806c90ff160478a845510fe05146f2908d25d600cc0458d6e90ff16048ce8f1508aa21ec24093d90ac615b42dc887f0b59160678a84550232160467093ab0cde45dc43d848127b2158c2b685750b7216b4795887f811613a46b785252c4e419c79f466fa2e601ba2c0c1191e2a4bd472590bb2b0a3c5401884fd09de05b407083431d2621fc3ee85ad0ac616047e58fd92c4649f441a92d10cde35ba85dc1231bc942e60eb8ed6918b00cc3bb84770d0219ec14a85df1189418e83187149ffb)) (q (ReplayFast.packedGroup 6 0x37ec6e4c2852125370603491b10eae37dc7498de908ea2ee45db8dc108a2304627584ed2c252ece2808aaf025e048c641813b023200a40188bb32a7600b46f48c111bf237246fd88631ba31a2c6fe4dc988ea01a45dc8bb70eae370422885c90cbd37065dc8bb725ba55fa608c23f22261f7c8bb806f04d6373a5d9c0311766304486e87eb210e023c88a8d2c9823023c0188bb30b2a00a4070804b1a462e446978b8f1a4a34b43ab91b108d208fc293844b09d6304412a8423083629044af4bb38b2a023c76a8d248a032abc0978123190604f46fa80e1176614041429095011e34a25d9c0e10096023c694802b1766380c11f91130fba3f2c7f68e0708da18fc6028deb0846121c91181cb17ff09544af4bb3976637ac2348429090e16647048f270d2a381a5d9ce931c02163c235912a955f048c34e813d17662abc6944bbf8d42020a5dec4eb09da226c1fe84a3177928e613e8a38977b1114225889d0bd616cc00c841c8d3b048c34e80e12be61a5c6e48bbd00de1fac96a90871be6015cae0823f1c292ef61358dd89767038456acbff0566425234ec0e1025e048c641813b15aa425403790930fd64b54014908700ae57cc11f8dd100d211ec5d98de3177a2efc03c8def135e1a74225889d0b8e2ed62f994c48d3b2efc5de92392536384c250869d1e7a385a5d9c86317662ed46e09645804e44864d785d30b8210146ebc89d2241374669288631a592b56091813b04ca0a141358dd71b9618fca144aaf824604f434b8e071ba248b435292d51c06420c6f54aad85ea0bc40c747938f262abc3c68aac8f271e643c98ad4ac872b6455887a515ad523e3ab948eac774a9c95f563989d216248338522aa570c741928210a89b347c0374fd189be1cb47e853fd847258f2861d32321854f2617f82f104b115462a893c8a6830efc0c7515786920e8a882c63f28014266274944c9fe313d40884e31892e3fc26ddc7650d0136e601e842d00cd36de96e91f69b6753648824db1804a402c9a083ff091a226a170c02722aa0b826d7c14725e5347e13582851a3e38f26d6c46b09e2114268fc26b1a3e09f42ec8e1e9a3f0a0413582651c62199c3a68e411fde1a5471f4c839b5e09ac68f8db719061a6c6dc4c83aa5636cc68f8db71b5a02346418dbb240e36c26ddd52b1b6636b46dd8c091a3e36dc0468c83047e11bc21193a12446121c24782550a8a29049fe4dbb9a3e36dc3488dba9b5b54ac6d98d1f1b6e455c6418edb152216d46d6823b213236ba87dc7e70fd117d625090fa808f011c2fa841caa57347c3528db6a9cb11ecb174d1faa5636c4a728dad28da36cc68f92e11905347e68f90f71b71347e03787e71f9658e4a958db1011a347c8e18daeaa57590c98e8dbb2c760234a958d1eac77590c98e963b1b75590e04c94e528da36b2a72d4e51b72590c6dd863f2c8a36cc236964b1b6248a421485ed083a4fb41638047054d592eb218dbb2c8a36cc23694e51b7218fcb25808d1a3e4d7e602935eac97475c64156498dc2591e24584a4ac8b591cb228db0ac8f1fa4a728db925aa43dc6415645ac8636eca728f271b71590e6d796419c961f64b1fc7ef0fd158f60158b450f563fb2b1dc6971b655396a728c8300de08e43f590872c7636ec0298fe50052218c6d8563b80de1fbc3ec8e4b1b5d5396a72868b1b755396a7296398d4236caa72d31d1b62023468f94e51b5d54aea958daeac6f15d48475633818a03bab18c43327c958be28e85170a42448a347c4a30d1d58b676d85a72c3158ae9e2800d0835586e2178400907f540436542c5858a0ec441f9606ac2b0c5cb07c197262d58261948706a9ef0674a7b854ca9670f24a5956078daa0d9416d506b8db641aa816c025044642da1cdc39b20594dd6195940b00be4ecc0f183050626180412c521f879e1f2c38e85b88dbb1b7490f4341820e0d02191c6dd06460ba206ac0d526e9577624492b8abaf09a498f51f588d247d2ae2c72b278143c604f90f0ab7b0a841389022ab5f13949ab559d89ca4d6aac3c49712294e9e16782d309ea4e9aac2c575292d438e39590e28c0f181c3f591192af3027c093556f805642428fec12323fa03f2aa9c8090e3a2c8a9b6c6b526d947062fd853c9f8711e42c58179219d0cde19b8fc32381415e82b806eaa93108c9bf552980c60962a8dc0332c55541601382e296d33ce417d82f905de0bf4aa4823b16d153ae5ce829b17f5539614d95dd238515562aa83cd01a61e1436084bca9b3218c00684252262191c1ff84010912226a937c5d524dd52ee50e861513992816a5d8a05144d52ee3d687a7146152d617f83eea9630bfc129548faafe50a2a28c78f1465513e1de83ee9d0b09f41358e84958b567475747bd87821ef41f746bb8d7612920eec02303b90a26a288289289d14060918e04844f089c562850115a12b162828503158114062808ac4a91b113c0104fb98c663ee4314499d8f1a2672813c4ef09d602a26efc27d2a21090e97883ee83bb090c0ee4b59a04e2d6409b8db696b304ac8134a01827a4cc445c80bc86bf0d7c39a433b8e260cec39a435d91d6008218dc5cd0c5509065008a3106ba27a210dc31b043609023c8c7a30f2228ca306c60d143927fe30085fb0c0927164ff89c4966f11342924a35827635a212ec27504b91e5e3cb8a34966b) (q (ReplayFast.packedGroup 6 0x2c145a087af01d6019418b851b0dc206bc57681c3243a02b445a899f2056583c5248207a1020cacb2141c38c021854307860914e62ce459e81ff0cba44fa0d7cb4112521ce41cc91ab14e6267c30a81a11c9218c431984c9253a070c59682f50d821c6438d90d3082a1142075c065160a2d040d78a1f01d62d0c1a88afb0d062b6c1b18aed0e720ad453941c38cba14ea0d7cb41160a0d2c03280eb1686059628f946e81d70d2c18b87a506d60d941a98a1f15da2bec075899f02ca40dc53941658696059459c86e7040e0baa0b2c34b28b622ac40a81af05e60bc415a8adb216229244c983b1017e066c07b816500ea0a9a0d7d49f06960f0c17240eb859a24a40e1832128124a7481b81e3040a07dc59c8a73018a516c30980eb1166012c419821f04362cf456d83c325c90196582806515da411415d8abd06720d2c1b38b4306d60d4c50f8afb123e06bc3578a73056a4a5456d436799ca1ce450f8a7306a2522a19cc2bb157a0194576904516822ccc19c839923560eaa19cc2bb157a2d040328aed202622b443a8b0516661ec45a187cd0d9a16e41c0839715f6287c2818734857741145a0806515da404c45a902b115a21d4455884d160a2ccc3d8831706ce0e145a187cd0d9a16e415d8a1f07062bec1d68713067209b439942bb8a061aa415d865314e650dc59c438586ce0c841668ce5143e0694b0783db14920ebc1d682bb15b62bec5398ae3070a06e45e5436786d20d9c5a18ce5143d42c6341958d16860dac50f5045a1622cca809cb332a8e2c1459987b1202629ccacf82bb1579404e262885b830e2cb2032cb41166601941d5c4cb1649061e02f901280cb2d045828b3309a2267c3d88187098a2cb4065921d2b961b4418b806510821f6c42d88c10756064c0d28579143e53d49d98b430f9a29cc39a85b905762bec1c38abc80cb180416d81e3047629cc195941d00c90eae58284d1133e572c3d88317262e0f6c52483ab075e2b6c0dc8085208a52ca0c3cb41160a2ccc268899f2b961ec418b88b52056061c50f960f1492031c0dc93b32c85061e5a083172b9622d481584d1133e1ec40c3819326ea590e1608a72830f4c5c1ed8a4907560ebc1d681b3018e2b6c57d8107010a061aae5c36306ca287c5a194f589962c9426285210dc253d2acfc4cb28b62c9459c82071ae554be2678b250dd21474a97473987321ce2ac6c3870681551e268899e83d3183c0f4831291770d4c1d6864b10c222ec0c995caaa5f1324a7ac4a509122cb2a59c4d1098a267ca2f8b2ca93f0ad456d548b856a2bec3418adaa90f13a42935273a4e60222a1dc52701e94dc61948708a5cf432c04b431d863a0e341f552e58de608c418552178cf608c434051158bb21982817c22d00413b2631f867a9c371cec32f4e13a90e392a705c02507fd1e4e3c9964296c717246044ae3844a52ca557c28b0ccd048e145959e81fb04640978123190603f45578ae3172232347028b630d4232525b1cb6316c22eec3538c989c0b03f40918aaf172232343528c929bc709ac6434dd18b2e50ea5c8caaf1722048c09d802d17722edc571812f190604646e88dff0b2e36f46f14bbb977640f20c8c1d10e16022c0c84de387ca1d3c2cb87d30f9e54bca1781d107460f348204dd1955e2e44091813b005a2b8c0978c831ba246c434f8dfa9ba32abc5c88123025e320c6fb86a31bf243dc6fd8dd1263a022c6f48d2708ba1a4c6e74bc3839e149a5c8cb9115c604bc0918c83027604646f18bc30d421a9c70d4bc38b2e1a8404182c9178636f26f1cb910d4a1a84a7a4dcba8e612842518f25007a109c0128445089a13b46e0829722161b2a6e2cfb328ea10126dfc3e5227936f6012843327ae0ffc2df85cf094222743a18526977717249734b91824604ec5dd90f717212eee08c8123025e320c5dd8ae2978345dc43d8ed0977746c43ab90f717760994145806f0fde45dc417887b178216d47688e0b1b8a374c11d92c8978343dc5e0856325c92f06352908f08ae382a5ddc7570cce46c45e0806f22ee21ec6de8ed1177536f63ab864b0106348c29492dd28512f062ec827d04d636f25c8c6a51bc52b8e55780fd024604f46478df515c6380c35090f71c092b8e091813d155e1a946fa4aaf81fa04bc0918c83027a2abc0488c8e955f2b8c0978123190603f408c8b912b1a2abc6df9097192211945e04dbf8e9e1a7c64c4bc18d26321a5c8c12f024602446414ae3825e048c6418091025e048c641859501fa04645b0958d16c632543ab9547088a11342258487242e197a557c08f18d1140637d84d281fb14040978123190604ec08c8aaf17222b8c07e8dbf1782372a07ecbb301f9376e744806e9767108c2ca8ec881fb038407e859517661d5c6ed8e09aa8e11142434ddb8b2a1d5caa394f908960fd4aba826521292b8e0708ae30bb2488c21180fd0fba376c3ab828b26e2551a6edcddb1d2654d42d64ae380ea012c704846908462b8a704c02b17660d0a6f5c4a11b932274a4f4dc18dea1bcc20c4d239c9a4dc25d9c7df0fba45dc86e8df11d26522a5c8c075205d2e3e37d856f09b12abe280812f0246320c09d8119155e2ecc0478d2317222e3c3ab9547089630425d9caaf025e048c6418bb301c2023c6e48d2e955f2ecc0708501155e04bc0918c8302760464a9d802d1b82) (ReplayFast.packedGroup 6 0xeba89fd28724e544c622a9348a25313ac25093bea23b13a497d5111851a4c0a886c6a121b31a5c73d50b18d2e42c21b9c77706e542ce3528e66a1631a9473b50afa41a39425b1c63f08f601a45b19198a13b05540c0918b1905426602590d8a0eb17a476450678d2e3962822c6a11cad40e6107820d03be1ba43655037a1561f42174c6e905d140ae03685ad0fd60b6445a880ba232529a0ccc80b2015065e0cc819f0336065c4a3502980d613e494d501f8dca453280bca9527f23b6c49482cb14f23cfa580c2d9294e07ba57fcb031602131457f50158a3a146c1d44bc5884e2f14a4450138d4a01e2804d0df033a4082117c3cb045d0ab63da82ac9f9b45a437687849f7b29b47ed8a6e9e4303f40394e458952117429f4e1b9a2a08ec6604e05884e4e822a9c55322d1374623484230836589420c4db18ec21002399c3650e6524861f287d28dff07146d843b3a10e3f9a18bc6cd062e1bfc49083b29b630e440a94ce599ca3e4c3488f9899cb1a2c34d8f9498cb0bd48944c2582ca052a5e5c08317d92e462e68a1e8e671b543ad93670e652cf6888802c96730bcc17f914a96670c9485781ff29612cb614f9038964b0c0c1f74b05849e18ca57dc32520512bb617b830307d12b8e37786f10f952b6e14f829d1ab12a2617a830504b129ce86980d30ab929262259308943f190c70d426984d253a2509c1491ba1280e2c4909893ff0bcca5a436f807a2a221b4c36906dd1c763ce871c93ef1174a8b499f88d651523dec3290f790dae36b836a925310c47054551891e1542023c473008d23161e094de916f2d2445b400b9056002a460c461118922ee239954e916b0a1c7de48b3849a53f2441c433110522be099911c915b162483348ab89fa4e3208dc11b221921d6225949a90b709ec9bc416382c6320a426c2f507d50ba618f82e89067189c1084195877a55c207cc0f9032a320a40ac3cd05591f6e0e783ee8faf06f404447cd85e640223adc30f2c0d1c1e17786b50e0d1ce6135829b20711cd623086928e470c94a27471ba6fa4b22389d05d0cbd1b9e11485fe84870c9412146df8dd20baa368c6f306060c1c37890b28d9f1a9434d8f868d5300140f5469d8d4a1a5c7d74653847e58f2302c4cd099e2a121e3cc650e850cde23c8069040b13cca3e41f783ee081401042d3807a00e486942bb85ea41d20d9cf1f09a903a601284f1201641a41ff40e793ee1e844fc40c794260d341b28a028027072c16980e701d200940d9847108ee402c1ff80c7019e128c24680a9028a05c4a86909729c6156c391901728460aec72185a700be29bc0488e950122012c7b080131efd06ce169801b01ce009480583ff018e128c24684e908a202a485e85a9028a3722063c02520160ffc372848d0949004e00984a109465084630858b09d2031c19b84770ab24cfc0d98b910fad0cde2509421066e2e44a10858b03821f5a19bc58b11c605140b8950d212e538c2ad8723078e0ab43a791551c860a4c9b780f1956a2acc2628ab8818f115441a858b0d522dfc63d803323e2324c0a281712a1a49a484b855b0e460f1c68a82ad0e9e4554b138cdf00f245dc9c440138942128ca108c61106a03648b884012016004400795232c464d0c30280790d52004c07882f72562031c67c8c9319da31ec702845500663092063c0c71bde47f46bd40c7818e3e046c383371dd9031e34e90ba8027402c35484a30942100400795230ca63184009858b09d20c24063855b213a16cc3658717038250ea354c2fd05de03c2329c6f30bfa194c2fd46058802003c30289ff0de617f4329c6c72561184e03584ef247114ee359875a8a0705d4832441582860f6e0b8932687a318fc2368680878711b41d7d2171fb619ea1d6d3312a361f9a1d5c6f30dde29ba1c2c45d27a50dce23b867a86d71f0cb04436789e6175a1afc35f15a61e545674363850216e21afc79b0f5a2b5a1a8ca5305822a7a19cc7b5203e0bc415642e58cb2238210fc39d043d0aee2198db0856b3f348514257884a44c210fc5212335086e1de81c921d9081e72f86a11ce9080680a84cd09a22b0a0e1ce3504f239820ddc12f1c8906be035803907a1061e42a837282cb13d423c961e81d718649fa40ad8866109c2fd406580ca02b40758b43073a0592075c1af030e2bb405680eb16822c1425681e303762bec1c3828c83771e9425681e30e263c84325828e835f2d040c38aed015a03ac03281af0c2a2c141ce8b430f4a0e1c57d87130da206ec3ed88c10d361cca0ddc38715f60e745a18a7303762c143d286d1062e0b6c0f188bb051d06ee28e8b250162267c260885a835f03ac5828b410386487a0c3c0ad072e03ac0328b41160a487c672952f133d02b60758b41160a0c5c50f81af16861b343d280ad15da487c1c08afb075a061c37f88ab115a22d4426887520561c3c1af812107b5061e30086150c1e18245398b39167a0c7c100941c815b2d040d78b43143e03ac0328b050f4a1b3418b81bb14925854160885d14e6210c45782db0d9e48740f180ad16721804304899f167a0cac0c382290b4e0b2c2fd825708e64d3a0ddc0ad133e06ec10341af943e03ac0328b41160a0c5c3d781c3043e2c940d7821b15da487405688b5133e40ac0dd960f1491087e0598aed04371ce4b2141c38c1e070c36f8b38835f)))) (q (q (ReplayFast.packedGroup 6 0x1154252848b00c618fc2ec828b0cca1d049dc847d2bfe083400e839b257e4f6c7c880fd21194e5607e892ea6cf1a9caa05349827a24ba76cc28104d63b629a1c6a50e723c12984c6a701163692557c757155d448623d9120a24701a401394369bbb13bc0a384510c8a441c6eb80a7092a3774088511d88ee13a488e85890e9e1bd489152e5851655d296fcc09012d22a63be88a8a5b326bc0138405298a4b62962c5672a7947f60a1833f022547c625091e0a3ab13a4b1451af80224e52321c64326851bf61098a8922b91be624784b48b03127c2c042838dfa1be414151998e964c942cb85d50b860fd49e64d4d90ae44740aa84a71a9a4a82899c4550fea219c43d93dca08b1d2c2cb9469145e4b7c33143e78942390c3b887c90f9e0f9c38540db8d4a036a7fec13725893f9e1358cb09f1b0f348d14125813e049405d4e8d89de498c28d8011080939f62cb814509de4c042938a132331376e276845099c30b6409d80bc8b073fbc7c6865e8a071cec3e540db8d2e33843f4917710f609f48eb850308aa101c06d8d151bb63e548ea93d9211e056c7d08faf0ac6160c3a584e9025a149c04581451b46385401991f09bb709f473e40db8fd245dc43d827d23ae11542038ddb171243dc219900b0b9e1a848ea93d9247a3e947d8812d14060a4c06d82c8971311542038b8717121a8468c85cb27b248f468e812d1b6e56226edc27d23ae1154350908f0aea341c87b8f9899c3140c34b86a11d964c24970826b1d192efe37484a490f300942198f328a07140c22a840710f209f46ed8ce10fd245dc43d827d23ae01a422a840723aa4f64350908f177e160c0968fe70b924d9a7f3d4e11a193cce23d806907fe100425185bf1bad376e43c87e922ee21ec13e91d708aa101c44d8ce1a11e2dd62c188bf811604b244dc455080e47549ec86a1211e2efc2ba85831a0a340c5ba8d011a1204b431f8c092bd222fc19b84f1208921e622a840700f221e4670889b0d42376c65f487988aa101c43c889b8116226a43cc47b08aa21e4799863f25d257a4132872b25c232e465d8575248e12048998c849e67376c9068cb89bb74b546ed487988aa3ccc2b68cb9090221e43508fd910de46bc65f45038a0611542038ffd1fce4b943f4827d22ee21ec8ea93d90d4247f46cc8da51b421d2cb1c51fd804a43dc2198da923fa366a972c04b00f24b943508d4e9fcf4d248eb87e90fd6421c35086a71fce4ecc9928c80a69301e463686a125aa353ca3e806e9ffb11547fe91d70fd209f48bb887b26924ffcb1b8d90a7ff115487b86a1211e15d46c9534988aa4d2463b51d588aa543a7fed20d1a91338632580830b912f5e11982c127fe019a281cce10a0601e422a87e90fce45dc7e5887b2542470c0aa8ffd1dfe215c9ec8f088a0733845eb90f7004a10cc9eb83ff0d42140a44dd23d0259140e7fe808300ea11f4203889b012e11dc27484a10a05226e75f87e923aa1f9a281c58b217a226c3be88bd0a06155aa3ec26525d13e363ab828c99c3483467080790fd21f9c7e591c31ded33869068bd721ee2b943508ffd19c23e32a37c33301365542a2dc63f114544ce89994969e333c643f44bdf80663f2c7ec807b17be4a82a2ac4f111364f5aa27c455211e33849c885331a0121f643d887d22ee421c03782bd00a550de23d8deb224210daa11c51b2bd149962c49264a83b3ff468653c78efe1a029d9cc7d0b9631ea2d9c6450b654e362748477217a411a9beccdf066a333a9bcc7d50fe5136e43884daa6eb1a9c6845367833a342a9a7c74b145e2eea8a5c477229547568ea8f009fcf31f47f38d4e840b11dc102534389e6114290ec4792b69220e87b8291110512b625681b0a223037c4d345c988f618fc6048b472222172490e47299b7a1d0c19f85a30ee21ca2992c63f23ed4c2603c90f719814bee274847908a14b9687b8c6ca56b026c4575297854e19f2580c27b160107be00281ee960304c45804b4988ee2d2485e4b63906e2d8a922c0112569447e60484dd00d243dcb1d924727262d6488f51af89be12a429f84090eca177c76450af8baa591a7cbc6a71f2d426616c80bca0cf17a4b01505b87a64912822c74520b5048609c812119112f3634b8d0696c7392c665412d8d4a04b45b18d3508b62f340968e55213243dc6504bcd9cae1a4c7194b638d4a04b472a904500d204b45e695e520ce11ec31f90af235e2d8c88885bd243b1d5c32f50af825a42ba833c12d20cd42ce19f87289cfb1154b1b4e6f8ee21f3a670c47708aa01bc84787e70ac64a5a096c12d2bd918be37986ef0c5d2f7e0aa829519c1081e99184fa825b487409695e51cde081c35286a7181218fc5ef8e7909d613b472191f69cdf347c22a9637216504b6096843321ee00943508d1f243a115484786a70aea15b473e8e691cde47f645683fe825b487484c812d2982172c31f8d1f08aa423c35391fd23ee32ba90ed09929864874886529d89ea4c947f8529585164f1a888cc090b924442934d5992ba94996456852481b70bac06d420788fa1a94103521f8c7e230290ed0f7216147f62ba8ca4825b1a946544007800e04b26f5c9af08f601a420083ff0b8e53943478deaa3571d3cb1c51998e7a498c250801f220e1b2c87ec89b21f9462e379953ea2d349942b0514d87821ee4988514b8eee) (q (ReplayFast.packedGroup 6 0x5ec447400b8736036c45b90f719ea124c6c1800b1d4e2f347748d4d0059002e230803101b60fcc774823927d202ac00587f68927036c45b8ee9116e036c1cd863f2bd230242498ea700d211ec99190f719ea00c49748265185a30ac0eb828d073a1d341c4875317be13dc43e90750d952f7e06d83f31bea03f48f248b797be22dc06d813d125e37846644bdfa6621fac88c80db116e3ffc5ef8d272af231d25efd3310fda3fe409e839b08f601a45ef4fff81b63ffc92385351b093ffe23d806b26621fb47fc813d07362f7e31f95e908a21cac26e90e4916f43dc1cd400b8016013a093c09f01c2049c89680568a0f1144af48493ac9247821cdc0db09260e6c06d93490a6a127c775921f248e3bcc6e785772b5d124e1cd87391dd10e6e06d84070736361c8d080790fd21fac3f690871ff2124c67c889b1fc9124e60484dd1ede18fc24993930cc2197c24b828d0e561d3428385771f050e6e31f80db0736360c45b8d4704fa08ec3f487ef105e3ffc5ef50bba1c6197a7ffcd471ab24b242da94ce97bf1a8c6c648b78c7e17648f08bcd222a197c24b802d04ca1cac0a080710fda3fe48538bdf0a190e6e06d91a11ffa44c420380db23423ff460484dd0c7e124c330865f051a1d34045839b21763ffa249d5d1006e009460480690b86448445b8492a17742ec3518e64a17704dca0c87ef105e42ec11d92c90b6a561c9c95131a262481c67a51319812137431f80db1ffa481c65b87e90fde20bc65b889b04aa332496485b50cc2197c146872b073a0e4c3a6813d1c52272c3d98cfea24318fc23d8c092ba22d1c1d78721254e3b4c27d50bb8d463ac248ac13712292f7e6c284e517bd3ffe3518ef29ffb09f41358e828927124c0104f09979a466c8f04ed184a63ef2723c0610ed933763db9310905308ec019846127d21fd43fb882910d2562c9644c5d9c8e19fa410c57901be04cc37d9503104216025efd2471a4d2e360358ed308a12086438882097132e24016489b9e72226c67c4b89a0b6534a4d3c4a9134d2756108822d0a7927464e8860f13a9226e79c823b196d21f6923878502fe468c00b810e8e831d048f04481a3724c1a22ac7770b1a15721e3c2ef05f60964ab442c785fe3f6c163439b8d463dd206dc6a111363c2406d889b07361a5c96a94ee8737483444d8031080e49ec096887d0d2e4b5476892e1245a3c0c76c91b11df5036e44d839b01b62e345ef82c881b7036c1cd85c10ba6020c906889b0062009c22a887d0d4e2f342408563171201b491680fd1df21014a8e84a10e9e0f1a5c4d2d511350e6e44d839b01b611f42038b8917be21941644b89880e1a94041920d01b6009c1cd847d171203f40358bcd1f26368462c9436979b18fc62e4b8d913657f49744b89a176226e3508bcd171a226c1cd80db08fa101ca5f88651ffa429466e806f0fce546c5c44ffd81b60e6c43d917700de429466e4bcd8d422e3444d839b01b61a9c5e685d9264a42942dc8cd51a9b04ec4974bcd91360e6c68d8d4d28392e367fe839b08aa2e34240857517993ff6350839b1ffa33745c6889b00661154037946124961f9c7ec9495289d3ff65c6839b01b644c48994faf85163fba5c6c87b22ee0e6c9988fae91371a8406d80270736020c44d91211136020c7fe80db08fa101c1cd88650bb245dc43d86970d4e2e249928b8c91370e6c95f8cdd1ffa45dc43d8fff16ea31dc5e6860111353ffe22a8fff1ff94afe3508ffd22ee21ec06d80270736020c8989133214a448663e8b8300d21a5c3528d192242344a899d13305163412899cd0526ea17649dc4ffda1ba0e6c7fe8cdd00dd3ff61cd8ffd211748b46684ffd8736036c2ec9331155e3ebe9168cca9e133c2403782bd05663f943d58fd29e1300c43f387eb1f96421ca388fd2971b32045c691de99bb0a0466e4bdf85024b825bac6a51a0528d62258bde917f45dc916439b8d420e6a206c14907ba07421cdc697081a020c1cd80db2c624d0a206c0830736036c22a8407081a58c445f82c9050204ec03891770d4a21ec6d08b75090122fe06d9631080e22fc09780fd025a13bc5098ffc917f036cb188455080e42343528b751b411036041839b117e10cc06d85d327c6125c1268455080e28d403687e70fd63f6488c862d0bbe10340148001229e42da51ac12f027a04b40458d92917f020c1cd88be8b67077c2d948bf88aa101c3528f931b42422c45f439ba1ee0e6c7848faf226628d449786a51e0d44ce06d90a58bb22aba7d7d0f707363c247d7826b0d4a4b04a4a8f949f5f483477d4f09a1ee3ebc85280db0bb24c949b3892f1e1142967d790f721493c2635286a71e11429606d91e101ea4294352813d2a89429631f80db23c21764497865f0dc21d7490f911504ca01c4352917722663bfa7d7c63f01b631761459114946b04ec3528f3a8737036c1cd85d923c243dc51a90f723c217643528c5d0d4e4b748fb8fae946b4c9451a8ffd8d4a4c2251ac63f08fa51ec96f439b8736101c9cc812d011648346ca439b81b61154203839b1ffa022c852920d1469429606d840708aa3ff4045863f23c2125c87b911504ca01c435290e1214a36427fec63f23c2125c87b85d9025a468432f872b1ffa1a946c851a18c7e47842ec8c090e83122c25286e10cbd0e6e06d92230c7e0a2c8f080232342) (ReplayFast.packedGroup 6 0x3a6c2398eb30d4a01e42f68ec90eee1a9c75d443b86c2159c906843b121a18045ba490d921a377c680490d88e6340c2f68ec90eee4dd221dcddf087521ee7429510887710ec015920e88771a941b08567241a243448d9011052a3a1403787ef215210ec2b1887b21063e5a48dd0831f1524367938d9090f711cc3bb8ec902ca17b470191791dee09741618f29079e1d343e7443b88e621ec21d8d910bda3b243bb86a71b2d10ee2399011052a10ec77b85ed0d4e3b243bb8efc90f73e2c914829508763bd2405c12b09ca41c221dc1d704e201bc84787ef0876463a2bac3610129159e2b3800b06c257cc67445679016159c352857500d221ec23d80690c7e04f4427487b8c96020c005863f18463d6c3f4963b248e1fb46f78ff923c6525a2b3c56708ae240a427c4512bd21374ae2480b86c2002c3f487eb210e202c67493611aed202e00587e90fda3fe431f8ddf1e3235e47dd8d250d4a35ecaf4872b2b091f9613e959a8ae704ac6e7436186c21f942b9836100d2002c74c827d10160ddc0ce8de91e8e2434ad58e4e9017002c40585738ae643dc80945738ae60d843f2c47b00d218fc2288dcb109d15ce1b0890d00d2002c2b9819d10f643dc3f2487b801604b43f487ed1ff2192c041857d0d4a43dc034819d1846447a2b9c00b121a04b487b87e922ee21ec35285731eb524360458360920709f484744d581be135245ac01d162d213e239863f28e63c9485784508e1f213c38748b38af2037c878482d85e60fa21b0c361012d1aa636c870a87cf0a34333431d85b204ec18e4361a1ee1aa41f38427007a11cca398dcb219a011c6e084a1247220b48d88de5051a22cc153960105de094c1b048b38e7e0a3498943e78d52009487b800b11663d2460c8c1b07ce20a2459d0f711661a9461148b3804a43dc325808307ce1a9c454c6a51ec90f9e99291990b2e1d2c2ea83e707fd1aa63548427007a51cc79290cd0baa3c6a42dc047105b29e479f825305ea12da354c00b0d52202e74c8f4504fa01bc3f68ff9001643dc7a480250a6a3d1c9238de909ca04ac40588298d463d3a405c4770c7e1ddc1d790bb08091aa600590f70d521f963528f528d53002c87b901321ee1aa422d86a51af51aa613e96368baf21ec86d92c4893b15a4714426f83ae09bc16c92688933127424c45c185b24e2445a880b0fd5142616c885b105a02ea280c74d1b7d134e603850888170a2c94f437789de302218ec6a901750c6e3d68a1083db208c0f24187a48633220b1c15f02c5002e06d840706ee002c5358c2d063a07b40c384ef11c6051481e831b0816361425485d68817036c269828104d600b45c28eeb092e00cc06d883b10d621b443987fb23863bb42808ef2863713bc0f1863f0b82173432f831b25ca1d4439f956124c5061e0f6831d185a29ac00580db080e102c6c28d270952061c2ebcd850c7e47842ec9465264a4b94a3a8d8d176e00b42b783d51622073c5a641878c7e17342eb865f1ab24c94972806f0e56363401687ef07aa04a419a8186881707b400580db0c7e102c14088b30059102e18e80db272a102a269c0db0fc9102e77590c51b9d07b618e8c2d14d60ddc00580db080e43dc2698d871b0a351c2548025047607b4277814502da40f425d8bb71b8a2cac0318a7e83db036c11d827d08ba54ec03987ef0fce20bc7ec840b0812000c30181ec89a70ddc0058a6b063a43dc41488a909de051481e890d01b63ff4800886b10da3f6443987fb1206470c0168e831de62e145ef849709a5243606d87391dd920a606d8ffd1d523ddc4148eea9153036c7fe8377001629ac18e90f71152165c3a595ef264a28bc1468a9d1c9a284a481c7e7281d22a606d88a912063dda454d52d0fce3c823f2c06f0fce3f6439c90011dd5175e13282810bad0c766168a6b06ee002c06d84070c7e11dc9878de523623eec274858b001e00740168993217a0a04486828d063a47842ec9223135e22b4a3a891b00c62fdc10882e705ea0bcc83282a70fca22a40aa92d92542177c831491b9a4e35645db891a863b0074007863f0b9a0934992821100ee0c7448e935f1b1924366f2863f1f7646c44c9802d261e162caf7890d22860f5448781bd20e60fac3f28b3705ea4192616ca6b01160dda5efc0db10521bec7794bb79b0e1bec6c64a6b812e0ddc0058c0909da13bc275863f00d24c3c23d80db080e12d45358bd517a2397425480251c86101499294e50d1e39942b780fd144529ae1bb800b21ee29ac60484ed09de13ac06d84a90ae2224c6fc8bb9176e390c99286a31bfd29ae60484ed09d618fc034930f01b63ddc6188c351c864c94481c6a31ef922de8ef85c891671d5c145866290a70a34af745d7a85200b2249d01b124d0e6e095916a86ef0e6c0f1800b01b6101c31f849306ee095444d843712064c3c04a8cf7181212a427584b514d50dde13e863f0b9657a48fb872b0eae33fc016813b07aa0b64039885306ed124e8eb839b81b6124c00585d701b6124c1cd45d7996e2dc45b9863f1992302413584dd09d613bc27685d7191a4b945518335005921f606a84ba90cb0cd455144938016036c203863f092610dc432825511363a4c481930f1d51124e01880db0c7e57a43ab802d25d2099409d91b2873731d439c8cc886371bcc18483030dde2fc4459831a8157))) (q (ReplayFast.packedGroup 6 0xc1c1b547b9a1ee0252258d59b1e890dae18182a7231507ae05284b0815b00bc48688a90e964684017863f115217648f0849700161714486874b004e02b43dc872b0c2611dc4ea836b03d527560178b2101290dae1b5904913a902b601780ad163e2c860319222963f00bc454890d0e96468404a4a31844a19f2056c90d115200bc056874b234102b658f802f115228c400585c5121a1d343a5872b012a2c848f09223092e07ac011853d13aa3a7c98a82f301592c864548b1f06d2025a58fca310b8a2434454874d005e18fc3da8b1f00462c8423d867b045a1b741084b21805e28c458f80230b8a243445487b50e8a50bc385821105e60bc41169296963f171448688a90f6a18fc0178a310e9a025423d867b045a1b74af84b1d864a54a23aec6b10d7e1d7258bc2f7060e09620f5cf531e9207ac7ad4afd8106306254ccbbf235d27be0968e4e921b18fc518865e9153002c2e288a90d461a9c7a444bd892212f2461c9c9121922a64548f4e897b035425e45c59e4e1712383c1c5178517164f785c48c27065434045c59462230c992863f0c26192c2e282ef05f6020c38382590cbe30e407e8a990a320d3a2e2ca31118618fc57e85c50ea2197a2e2c02f1186171458b4afd86062bf258bc89d15312bf6239863f060e518c153937295f34e8c4bc4af781fa24aa578c0ef0ed92bae239803d1016011c7e4806695d3060494e436789e20d9a570d025135208324e4c7a713912a66604809486372a643d9831a9533289c3d78a0c94d705bc0884a318bb200ba516c3570059282e38587ca93f30044a5649c7938e0b044ee48c3805e176446149f398ca563a2c1c0470b0527c65508a99069a2aaa4f7d1ef005d230e01791ef012a4c1c0348473264618fc461802f0b8a2d1c784874504163fdc8f049d1ab8e00824e5c941141628424e4c7ad0f662c7a495c92b05720adc4e5492b93920b044f7491ba156510c4c9490d921a2d4c3d78b1a921b1ea43d387a1163123663d9879b16450d4e3c787a71639031e06389f113f20d4c4f9485395a22b3c3d28aaa909f24ac49884cf11b1211e1e68fcc8f2f24ecabd89e08f232cd43c88797146120a60bf91a290171bd4a2048098a0647e43e547ab8f562bc457e47ab8f560d941ac8af68f572b841a98ae88d03485c15386808e3b555401643c9879a0f2434045d7a42204421b4c7770b221f421a7c34f13a10d56513879514550d3e30a8611145903261a780c906d22bac1aa8af88b932024aa9871d0f422c821a7c3cf069e03222c1d29324b643322bac29b005611945a287ab00f510ee393910e86c3352c14d8e8683d7175ca3f41058d4a3d6a072c17b0efe156a017c361012a00bc21d800b01ca3a643258bcb0ae900be21d80e51d4e04f41b0843b01ca32dc0178d4700163a64793889b287100be1b0843b0016039474c8f2704aa01e40f58ea70c962f2c017812b1236370a017c43b01ca0d8465b8ea7181213740058e991e4e095444d807903d60d2c5f58bef0c962f2c48d8dc300da1fac84387e71f8e1fbc854805300ae202c000802f02aa041487c83b501320a547fe81930d46211c1614481879a4c420f5c43b01ca3a9c1b08cb700163a64016814100da1fac8438f27113607ac5a28d4683d710ec072836100163a647938079005a0a0444d86a31d6209542398bf10c962f2c31f88a71d060a343308b8d0b92370a072c43b06c2002c31f80e519ce07ac24087570cbe08e42c141eb88760d8400580e519ce09f403781eb1aea3b7413e81d705363f3a0f5c43b01ca07ac240847b00d2002c7a2863f027a57a4427874d0aee3d3a38dc33308291206072843b001600b41b08ce71dba09f403787ef105e08e4a6341eb88760d8400580e503d63d1404a800b1e92002c60484eb09da306c60c8e43264a20a20f5c00b087603941b08ce704fa3d2411e806f0fd6421c0f58b451ae907ae0058c091dba002c7a48ce704fa01bc3f587ed1ff2421c3f7882f047a075c96681eb0b6a578409e84dd0901160e2da92cd1db903967938361012a03942c1875728c6302438d826517ce348a38dc06f06c210ec072858311361d5c31f87ef105e15d438d8bfa8aeb302427584ed28c615d22c1c361012a10ec016828701ca0d8444d83610876184c429858301fa01cc3f590870d46444c67f4583981213ac2769463087630e42bace430b0503961b0809506c2095421d889b04fa039467c8cf5121a32340958a6b00e61fbc41785750d4633fa2bac63f0e9a15d432f4a6b887600b41b08c8d0c7e1a8c67f88a70b923322486c3610876226c12a827d01ca33e45b8891b04fa2432072c3610876226c0724a538086486404c491b8c7e11cca318b8d1812197c3a9874d242250042f9853c921b01bc3f7882f2152302427c804308e610ec1b0802d0132486414a82a5221e0a34529863f058619842da834d03e1172619a828d1326294a2bac5b5259233222b3c7eb210e2d1221dc64b010610ec2ba85672025160e31f85828acf10ec1b0800b0ace172448686a719e6172c992490d86c2002c2b385c90d4a33b22e4c43b0c96020c1b085c906c2025421d856706c2518c60484ed09d61a9432580831c864c943538d168b93172404a45758b9215d243dc0e12129159e1b0809504fa10ec32580830b923ce4072443ba41a21ec21d920d0016) (q (ReplayFast.packedGroup 6 0x25a01cc03b048e00e41d98285178610cc86e87ef201616d41478327095253fc74c432794b207241608aa88077017c01cc3b3050a091c25e808b0c9a18940128433064e019c01d8039081e402c1ff85bf0b9e128486e86cb0fce3f643388f4f07c2165c39e8e6e8ce35214033440f88660ecc1428247097a022c312864d064e00940338039007600a4142808b0c9a2f0c312843316ae437422e87e71f963f642548bef081e01ec2ef82b9056e18c43168a650b9e0f849b8464da3162fc45d08c1b052a2d6a312cb9d17da3064a758b5a864f0ecc1238bc3011618941938bb48c4b091c1d98285097a022c86e87e71f963f645ab864d00721892326c45d049e2fbc25480331fa6103c14a85df0cfa1de4acd8f748c4b2f0c9eb8433004a173c3128999037e035c0529088897b1a2c01284331d5e3e246258c492b363dcc805859707fe16d42df85cf092e128444e86cb14261cf40168be501fa1702197c6931de10c9e219900b0b2e12f2123c3b3050a091c06c8af30866017cab68327012e009421995d11e650c9e04b82470866017c9cb802518624f5c32682c10b3a03bc193832f15fd1936123805f050a173c2198025076603645798c3108f601a42ce939701de4374193832f0c6229dc252864d09161f443388450986301a418280c526a620343164af38d16398c7578c310ae21fa416087ed104604bc0d84247848e025a25ec6251331091e14280250866574401b8067046630c4123900b1e6616d457942478866009401b80670b3a091ca328c231331091e2198025006e019c1238069080618949a98021097a1db2618c68b004a10cc7318eaf0fd21fac88c900b07fe16d424b812f01be02dc0028fe895e72fc49668bfc8c9b1f9c7ba8f4f25de04f43268af2985b11943494c23932a4f5a603d59b1ee52fbeacd8d8296af2d5c7a24bc388662f0a5ebc05913e92f0e012946507fd2ed66c684650d263bca174cd7305d2019a5abce812b352d568dd90dc950f441c5da47679f964fa478041f5807a29e4ae381f51e7d0ece1d98a870ece1a947cf4b4f812e105e213802500d2381423a841726fd2d3654e8a1307ca54c45904b4b884a17b42398eab04ad2b1607a8b36950f0ecc543876701b63d74562809495df12240b9c4b705ea0c040b98adfa40649ca543c3b30ece036c7ae931d150d2b168418a878d2e3e92540c433004a4f5c2df963128051d9e35083b38ece3df47bc8a81050a2b1475483b3150d2b16ae096311e8e56cc67b43b3958a2b7c67b90dd0fd60ecc7a3908315dd2b7e61a8c31004a10cc9eb83ff0b6a16fc2e78497113a39f450980fd20552b1672e8adf1d522b145434adfab8258c47a3927b19ed2b1672e87e90fd6421c56f8d85158a4d8467b4ac59cba2b7c5628d8495bf30d461890831e8e21e456f4b1b900a1432579c7ef0fda42847fc921a950f1a2c7bd4a819eda2a045438af31ef52a1e7bc8767163636145438aef986a30c42f6847315dd2c6e841808b1e8e480467b4a8195022bce3458f7895033dec7bc8767186a30c45408d851dd61a4c39a84531e8e17b4577d4d9084a011c62e4ac5a63a2a1e7a387351dd52a067b68e5d050a50643f68ff910461fac843813721063d1c5628ea9150e174c0138e5d1eda093401b8433213e167424b85790a1e2f5c3278a80958b420c7a38f6d1cba0a14a0c87ed10461fbc09b8ac515bf568467b4ac58fb2397401b8eeb0c76460414a820302aa15e4a024a87a2de33da515c74f135e009c1f28a131e7a165c27684eb113a1f4c8aa81df285e24241084417a7f6105a3b3cf790d363dda282d4670d250d5634a8bef0a0a002c3c58adf21ee1a9c6248c4b19fa15bc07087670eae1d440168a2b23c2125c2908354945700b41758aee8ecf172caf492dd284914163c58f910d2a1414005878b17de2b7c87b86a71ee633f43b38a2b005a41441ea8b1b096a3d342548b4f161a1e54a298b4c94571e2c005828b07263abcb0282391fc20cb454347678b96198431a8ac48a0b1e2c7c88bef0b96199caf4800b0f162b7c3538af30ece2d5c5e183530f421cbc5aa802d06520e44a138a2b0a0a2d2a579c63500162b147b94aef8f1633f475780e105b2261457990070f2a2bba5fdc6f30dde18a2562c00b21ee33f44248f4d2b822b14acd4bef80161eb25f5c00b04d63bc25efd3cf28492f2e590947908ea58a258dd3bb28f10d5609d835495f3175432f4adfa7364134af4435386a62b7c58d4a218d4e2be21aac78b06aa2884835894697871a547b94afda7361e04390845095f31a547bd4a3385363c0a4c9c8b919c11eb635386a30f5908061008af88f7319042ff47ad8d2a3e022e2cef31f122db46c645078286044a1aac3550f5a1e6c519443b8876264c0358450815b03f4502402f88f60a949e3400b8f7211ec056802f0c7e1714325800b15fa01a45a388b70a0d1ee63dc80ac92370d1c48d4bbf888a35aa2c0c5790b012ef62799454976f18047de4b759e72386a5a9c179213903a627480e8897b004425e4ae19f662b8246cc7a711b10d4e3d48352968b17347d74b378dea407a18bc799062d16f62de9066908b211480441eb89e207aa59ac02725a52cae51790fe858b0c3c1624b2380d25392590c42517792c7e01d902c951b1624a7b49d5ac5a4fe2486c6f7151922a6223948286d7) (ReplayFast.packedGroup 6 0x242e5f58c0692074fd42fb8e9f0809224e7b78d831e3a3d12403cd271e3a37e23f2c45b2af91f467a28f1d1edd1c4605795ea8da74adc03846bb8c763b5a0c8cf3d12421b6c1f2874f15c605242cb8dbd17ca50840c8441f8de6107a2e0c4490b4e42d22b6c0710fda208c2b894a2896307b43fc449ba63a3dfa204cd7329b50ece1268db883ab14e481b404985fa0bec02490ac825b1a6c3458f6f263a3dca057c7d307821f2201ac1d5015e0ecc01a840901b63da422b856d247a423407e812d027613bc50982c88813075405783b3006a036c7aa80db08ae53b4b1b42d781c2037c65541d5815e00d40ea82d7084e372c80594730b6a125c2049631263a2a0404b86971f623b2c5098247059110260ea82d7015e310401a83b308122d3ca3984a1084e402c3728dcb08e6370404b806925351026a3984a1084e402c3728dcb0d4a056c62c8fad2536165c509856d05223c5448942d7815e00d416b86972b8210942588ecb2be6346216bc035015e0ecc3528f05178248b20f8c395021d07560ea81f1006a02bc1d9931d1e6a115c34b8ecb1f3209f4a9241d5806a1a5c0f880af03aa0ecc22b8095084a4fb4ae089031d9507c601a80af03b31a949068f9283ab00d42b683b2815f1a8401a403b8d5a1aea01cc03d091a12241b78020806b00e41d987d11d5a09f42e08e6100763d2c22e87e5004a00d4219890b20160ffc2da84970ae212a409780df102601cc6fd87ef0fd61fb4417911910462c0405b81e50592026c0aa9558806b3d2c7308ead04fa3dfc11d80351ee22ab42b884a9112637ec09780df14b2051c4e7940b128900d611d845d25ee1f9c7ec80350952180c204403589be04dc2b593c125ee1f9c97787110fda208c3f7882f0fd609f431286d3188630fc7f481f103aa076424d80af006a0b5a3f2c03b1e96398407d8cfa80771f9404c803b100d1f967308ead04fa3dc4312849728e602622e0c0390fa23ab413e8f87188231141d987e51ee22d347a58b9d19f600942548a9708664f5c1ff86e50b7e2274509802d05260b642e04a978fca2bcc7b84a59805a0a4c16c8a5927de2a5a579cb4d1e963ab413e808b1b124004433917715e654ca5cec03907663e1c3e887e51ee22d347a58ead0472490c8c98fe4969b3ab413e8b4d004a372c01e8427011651cc5098d8905d200b4149813b00e64ebc3f38145275237ea5a6c5971d5a09f467d8239173a10945a6802d02760b6403987ef0fd620bc88c81f11c620c725cecead19f609f47bf8597237e04ec07e82c90e9e2f92515cd890e723bba3f2c7e51d591f4601c8c41188a0ecc3e88e61121626bc5158f4b01f633ecb188f7f0ae212a4449835b1bf6362403586911f0a11ec6ee8f15005a550c5abd4a323ce207a515d5c1100e0262485c03912160eca3e8c0391f0e0ecc3e88f4b173a3dc47498cfb2c6228ac0168b57050204ec8ed4b9d876600e47c387d11e963a4c67d813d011619346c447d1ab821f42485c5351ee11f466208c451efe1a447c284730a6a3dc44d78a2b005a0a447778f15027646fc67d87d1007a109c85a8f2528e6362486685f309422cdc14d84b71bae1dc4485830121092d5e800808b1b1119364978eee80730ecc01c864d0d3633e486e87e71fb22d5c9218f4896af1a6c86e87eb210e1fbc3ec82851dda18ec5ab8c2d1b0d2d5e67c8b57052a3fd41a14b5b80920082515ca9d07ca165ca988a2a96af11d487c8a5302aa5422579c3e512421d3c0a4942f29b528b616c8ea68c9b193401c83b30d36022c5164aada8ca12d43389392945b361c2328a2c800f3d146f480071db928b63498eec9243165c3a789208ce31acc748464d813200e4338864d100f025c3e8d4730942109c80586e51b9601a4ae894632536105a338c09900720ecc33887d10942128c142869b1d2a30e461e8e5f1e92441c2b8845d095201bc09788130fda37e4411806b09de0794228815f08f6361a3e8c09700d219c401284050b6a00e41d9869b1d2a397c7a4847b095215c44498df909de114431a828500de1fbc3f690a110461954a51872b2b2d19c601c864d876614d434d8f6e873f0e7c51641878d163bc201cc1872b8200e2312c4df122900e6326818700720ecc3128671012a43743f59119084a518c9d090830afe316c59094dd0d163e247578dfd1426038407e809f2b2a00b2338c095050a420c3458c068c4b061c01c83b30c4a31d423286708c4b420ca6644b190c62d2c9544187876600e432681870fa2174c01390dd0fd6421c88c84b1080a125c3128f4f01c245fc07e813b09de284c01644b1876600e40c387d121ba1f9c14284b11fb2490c1d947d1804e2dcc6738b71050a1de467a806f0fce3f648008c7500d250dca664779850a566a2e0c4a328ca0bac54b418780720ecc0c38cff1d263d3a0c3c64d00720ecc0c390dd0fd6421c3128e990472444a0c3c28519ce32dc3f4959b0fce17043bc84a3030e13742738a13191a00b414982eb028a04ec9d741879fb211741f988070c76061a3bcc59726023cf4646802d09ce451c55146e78c521b9c31946718d263322193c3271b05193601c80988c4b4be486e45c19e8a3a4c67a44bd81ba28e2207c68b1b150cbe5569080807358c401c43278d263ba201cc68b076600e498e803b0116362c232832e848f04ec2e0403b9502)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x202e29495b91016227248dc0fd00d922b624b91e0912741949b24831a2aa20c2432d3530041201e9e491168223316c25b84f702211a16253807b9f9621bc03d853f052a1a12402c47d0d4e00d2400d59d192909be1378cd28e4b18f4ade45c58e4a17123a4c5d50e911f9621294790b96582c319443ba21e1c9421d47d19d0e488c780477ba77657a23a4d1a517191c7600884008d03529440292588c9b35fc0058d7c8bfb3fc499380a713f2489419f95ba8b8b1c9c22845838f1600d22b9d4271331126e9fa85fd205e1014182919088b7109c01e954d2bba51ca22bc2910401113e3fd9566887b115c3f242ab85560a3c5474351a95258fa05ac2d9027602d2127c0210d8a0782003c24f00160d4400343e1827624aa1a8d0f70f59093e00386a706a2093c00390550d46126a1a8c0070d4e093c7a5824f011628aa134c41501f9093e34f800683231a943508f92808f1a943508f60800f001c023800b032243dc34e4191808e064400389cf008d05d634b86a51b45041634b86a51ec5011e003810506a231040ba803d04d211c4213803d083612cc85a80e91016011c80183e102b505d606d808b1ed2309c6be859108b61a5c3528f671ec211dc3bb8f3708662ef4801855d01fa05540ba81b92496093c01490b6881f2db477143e18be2093c7e48f3e86a31a84003430b80022002134c6970d4a3ec44318fac830f0f8c1ee830a8027106c9fd89d0800f001c0828187002646c4aa14013830e001c0828013027a3dd2009d543023216443a683e50f9e1f4c3b9877b21ee004c2274187800e04140458351030e002c2e24187a36200b42c5808b25961d2c5178be5112643dc00581872bb6027c24b87ef0fce1fac3ec8fcb223202ec16c83e104d23b7451d8d5887c3002c6248eaf25ba17648fb4351800e002c04585c506a2001c0058105011643dc0098039030e002c87b803907c2360c3e88f7287c343dc00583e1081e362a1f0c00b0ae610f41f0457389ca3d342308033093e4bac9ab444fa85e455a1a8c02d000e022c01c90f705020d44a0787e71f960f84207c6911b0d0f865b683e086a300e41a843e194763b721a8c00b1b163d344978ef0830f37a44038dfc825b460c20240138b2230540b8950b00c2004a07fc72b1b7d011e2c8842701fe011c7e480e9015503fe98e8777007a16442138f3f219a011c98c84b307c1001e003808b1f0e1a2c7c48a59263a1a6c7c14007800e03fc7c2808b155903fe082800701fe04b40c342498fde4372096c12d0d16280c7b94187805a04ec07f812d050a1a2c03887eb223211c47b981871bfa027c21390b5201651cc1658497229e3cfa0c3c47102e20514a5090ab219104b6045840f027a04b4016828500e21fbc0c3868b050a01c43f68ff90fd64464096802d07ca16446fe84e5093e027c28680b70e5603643e98025084e3cfc611931a830f1f6420a83331e86061a096c28502821cc403887ed1ff21a2c0968dfd09ca4392096c285028201c43f790a10d1631243f68ff90e6200f4238880b0b2213d40b8933f20061574259849f0a1a3a54220842d0caa4fdc2da85f1160a1ed459540ff81161a2c54b4007820a164423b8b49000e03fc6208f7110ae3794096931d004a109c85a858315d617cc1248198825b215c0aa808b1b123d2c45692a11e7a1fd4016857322ee576207fc007020a03fc01e877708ee022c0128427216a43342f9812d1bca402c34083ff089e191c4fa8b36864f104433d40ff811603fc1f2913d0e9e0c9a07fc2851e6e022c016857306a2360c693885702aa503c3f787e70fb23f1c07f8d5886a300b4142835100e115ce79b80fc86a31f9c7e387ef0fb20a1479b8a351e8a37a442b815501fe3b72003c1050eee1644003931d06a20f941b4913d26321d245348f3e86a30414003931d007a3cdc3bb8591169211dc01682810ae631046fd8427219a12cc02383e10522246c7779319066a0d422b9c02d0e620a0427e81051e6e1c74003931d00e21fb47fc82910ae60e6c21389730382277a2b9c69b1bf1001e79b808b000e36247a58dfb02561932003cf37050a001c1f2913d0e5621942b98de909ca04ac571c07121ce1fb2432c3e5227a1cac1428f370116349c272812b1ab201c431d87ef0fda42847fc86550a1a1a6c2da84971b0e10cc9f14573850a3cdc39a85731469001e14284fd1e6e022c016871d10ca35d46f480710fde1f640038edd05364342432c02d09fa3cdc38e8285011628d469384e510ca356251ac7770b221184369807102aa1f9c51a889e955b36245b68eee952f3e147a68d8b0e6a3bc2193cf711e8a360c230832694b33e1c7a78ef30e6a36320c8c8930071041601a8191020a43dc00589cf11261a724e7c00b121743dc35280db0d2e3d8a082c191006a43dc06d890b00720412485c0db21ee00e4352890a922714d476f490b8a6a3d4a449cdcb21ee165c3a5903d0e0e07046098f3e8323224c0c880350d22242a0c8c03521ee30e47c18c3d0b2e1d2c0c8904517be4b74aef91f6921743dc0058f891f02312c62485970e9606445ef8be5005a125c96e80fd1bfa47dc04f85b50bb214247574893806a43dc005803911263dec7a38f771e3a022c6c24893806a002c87b80391216022c29a88928073009487b842728e63c9401e85d5094a122401c84490835) (ReplayFast.packedGroup 6 0x31260238c48973f011c5cf4bcf808e2f3a5e9c04717a5312e0238c4a986b011c61a4bd5808e2f526bac0471efd33ee0238cfa9ae7011c7564d6b808e3d2a6acc0471ddd35360238f789a8f011c7304d37808e3dc2615c0471855349e0238f6e9a47011c7ba4cff808e3db267ec0471ef933e60238e5c99ef011c67b4cf5808e3dea673c04719f9336e0238f729993011c7c44cb7808e37e2651c0471cc932360238e5a97fb011c5fe4c75808e373a62cc0471a4d310e0238dfa987f011c6fe4c3d808e370a61cc0471bed30de0238df49863011c6ff4c29808e3232613c0471bd1308e0238cf89837011c7bb4c19808e397a609c0471f05301e0238c3697e3011c61e4bef808e33225f6c0471dd12fae0238edc97d3011c7754bdf808e3bb25e5c0471de52f0e0238e349783011c6ac4bbd808e3bc25dac0471e992e860238f46973b011c74c4b9b808e3d225a7c0471e892d360238c1a9693011c7a74b2b808e33d2582c04719fd2c060238ca295e7011c7544aef808e3ac256fc047196d2b560238e22958b011c7414aad808e3a9a54bc0471d5d2a060238bec94c7011c5f8490b808e362a464c0471a6d21e60238d84904b011c6c34815808e351a404c0471b0520160238b9a8fe3011c6ba46a7808e31d2352c0471b111a86048800685973c74a838c7681974fe4a398f250596169c0658f3e8d2f1654b064665808e1a4472f457d9d3e2b121a2d0df068a544a26ac8150aad11f6a578116887b2db471d419186460e820adc1571b99036e34a8e40810748740a38181155a5282023d20d08fa020c00395e502b6002c023931d09aa107c0c8404781b6056c350857d08fa020c00395e5001635f46138f5510f2011a20fc03d084e107c98e80251bd610f224cc4991191170623d818122d24b0a2bec47d0106135e003924e89ab020c23e809689671fc49a980c488e3001445743b3825e49f21b7c49f09a905d698e843c82b7056c1b7847082b7020c0ad81750765056eb18815a88b74e4c96e8664889341dc17584a327250dbe04190f7004a11f4213803d1e4a004c04bc007012d032e213802506de1124a2f80cb05e617e422d4449807a553420d91c708921a9a009c06908ea004ca554175810605d423e8007087a025c7928dcb007a109c012806908ea38149bf8a8108a212cc40682cb0be2523479f95c701de459490e436fa7f64aec1b7443d9e4a42e42e0961882eb10f40ba84719216020a21ec1750767036c34b86a11ecd05d6238808321ee05d434b86a51f2905d60418175076643dc26b90b08767135c88641758766020c213802508e243dca55808328e6125c87b83b30d2e04cc21e81750d4a20947d04471900a0ece350880907661a5c7cc43b39012135c35090d909ae1a8440486972bda020c2be8427007a11c420d84a71e1650543f588710d4a3eac1d98471216a3c2ca0a87eb223201a401e8025101a4ad401048939c4e1c9471c48098072020a353c2f32c65135e041847d000d0ece2138025049a174c5fc83b30c66125c26b469d8d3e00d2342c69319a50dce2ae855b09e20dca326c47304ae17b4342886281071a84041437389e6224a009d37f002630cc90e430b84ae15fc579412181c2256a082c0f5094a19242458450810704840418a9701b611f4005808302421a5c678408386e6041406d81210616309c041847d01c21a5c7b3912315aa19321b9c10501b60484af98ea08617036c0908105241a3d52082c37308fa002c06d812101061a5c082847d0016036c61485cb2be6038475191f1135e478409184971dca3b6478b922d212604ec185437388fa002c06d81210d2e48347ab41d98bda53641b98034824304845f441738d22340a090c04303b2020c0b986971a32218c090417382e611f400595c10d3905ce0b9946300d22f2c35347d784fa3f9a0b9c1730d4f11f4005869c82e711f40058173160a404234ec6970d4a34520ecc47d03b20252173c777114619f422584112319076617381d9100910869f387d72c09076623e8099084211f4808806903b23f0c33a930e83b30b9c210804310c60762210c2e7084257040ad442185ce1a5caf98eca85cf1a7404186a708fa002c01395c1013247842ec8adf008611d4a318e9f05ce2bbc21042e794c6290c2fc8211041e0bcc374828b05cd07462a881d08d4f1a9c34e869708fa002c35280791bbe3e82353c69d010605cea3c84252742122423e800b0132518c23a81728d3b11d4034847d0016010ca31808320222c040138adf0bb24784ae088071d3e4cac21084af2c162a648ad82a91e5e0ef423e800b0d4e202434e4b0188fa4044005808316021a5c90686a51f2a2c16212937f274208c43f292f105512c0623e946300d22f2c58041218d4a344a08fc12119b6329408f8c8e824305040908c9e8d0b00a4342422f8de208ba56fd46308ea010c4d7802700d247848f892dd240a1144a80902705ea0c040668ade9603010c23a901100d213a42288673084212bca31926f234a02643a891b107cd2bce4318257084a003400a86f507fe411c5a54aeb8292300a556c33325592a5e06d8cee94b34b74980489182ae224251ac2d912dd0c2e18587ea836712a40d9499380de03744c94a2b828e0b224c6c98d0fd527d60b8950c883f1bd420f491b86e2246a4e8cef705423e524e7d5771a91)) (q (ReplayFast.packedGroup 6 0x3a0c21882a10cd21a2c1d6840f019612bc78e92311f2512be21892311ea9103e74c8e83056a1a2c334946d081e12bc51d87f522ee04bc3fcce8900e512be750812f206a3b8a207c9291db61b9454a8dcf095e12921d6cedb0d1624a437284fd094a122454a83ad081d12c606f83b3a062540a15ace991d0619a480b868b096228ec3fa87f922ee208c15a8f1d07663e7a15ac03328da0ad475f812f24a512c67ae815f1d8e04bc2584ea7804a2a546e7857c9d330a8492742af81860abc748c30120f53a362358fea9d0f01d40494e8380ea0a8404941ed825e428c0af81ed0fd939f60f785ac9cc302d42d64e5f884611a46e083fd08024b74288800f25e915f621193c50afa1002717c1410e624ddc8ec4e29894e0dba713c943090a251a711cf310b71380e2358dad24dd0a7ea36829f1bf537ae8d390a69baf389c03c4dc3a0aa00d26dec13f25ad36ceabc8c3c8543064c03a82a080f7119403d431d850e0c7220fd5d1083d0dbe2bc836e998f462c6d94cb588ba4aaa658c597269d1cde3608736977f108c70143558a5a0d525ddc44b177d2d8e71a8ec8953313dc9df43d187a2002a4e8d35d0015224e7f9800a8dd701ac07e42838dd60a0a434c51f1d1921562518dd68fef0b8c81c47378d6e40a2392c479227d194e0138dea8597123454c42a1818213e415082cb28da19a46fd8a910d22194c6de91fb19d9194e8fd8d0a85970244334946d1bf647ec1658cb11b7a342a165cf1d0ca632c2150d46d0cd2024415084fd053e55bc5b68ccf1e3a331a150c0910b1e0a8439291fb28da488c21182cb244651b410591e10bb211ac33489af09d247c485e91a50cbe1cfc26a873725b11c96a36858f08d6121c211809123f61c92150c09108d6163ca3682a10bb2488c8f0820b08461cf48fd82cb99d20b2c681473d89d247dc85e92dc85430244235858f28da009c39e82ef0d6a0f1c38584870522108c49082a08e7b47ec048858f28da009c33487f722e20ffc2e387251ba20a7c59b84e90e7a1dcc6e1943a8fef0244a3684230e4b1a2c5dd8d128d134c8c3ac4467a8ea3ecc1b64213841e473c10942a18cd2119c15089d11996541c76f446788ce32d47148d0289f3001c04a443d8a6a306a14fd46d1c45036e27c91fc8183036c060829f087a14d42338892887b2db471b429f853e030470d885501820a7c21e899f08ce1c9471e84670e4a1a24720443d933e38bc3448e2a85571a2c5b68e3c853f030421e4173a0ba1982060c85501b639840b9809101820a7c29a8091085e0aac9a88de9001a39f49fe8ce914762d8c3fa429f84fa0a7c2338b6d20ae3332060ce830a6a10bc65c8e5f005603049a887f7001a421c434924301c23a6c0278469083608cc3f24e8396da3a1a73ec469083a39be20d8e658be246dc3f282f504a1398e2cc912a9cc321542c7846b225605ca155d3fd1cc105ce42a809102e60aac9fe809116da396e3488cce85570244ab782aa82e7036c72d93fd02e5396e72d8cb89cc31a2c6824e5f8d163ada727d59b1a1538a63438d04996b038483c41b3a486127c07085650365215606d885515aa32347ea8bc290ab036c003885526621f9c7e58cb501823f5466bc00717dd32d60608ade90ab2ab49fe8b2a86eb1cc41cd8050824b127c09e802d19ae0a1c16c87ef0fd6566c42a9119196a049405d80e11852026c67d8cf709ea1cc40b895ad06e9335e6c59387005932d66c59099005932c63458cee97773c746774b2d82aa462244ccd751a9a4b4462142ab96da32c206dd1fb165a036c7278bbb0126165434588990556172c895875721350aae334829f04fa10bc1554899885e19a465a85cb1bd244ac84d92310946128423485210e96413417584b5113216b466b95810b7132d613e82c9052604ec16c9389016a1f9c3f58fcb22323fb400080bb099a2ad25ddc42f0cd2326c71485950b9637a48f9848721361284234874b096a413465a4b2d81b6393c5968ad527fa2c02596d1fb15be2dcc5b8868b19f60dc61b8802d02922eea1b8c13b206a2fba05ac28727121fbc3f5882f2232338471880b483df0dc49c440b583de02d206dce4f1cbe10d40488b2d08d23a5c5b680da965b347c5b68b2d1c65397e0038e5d96da2f0a727ce4f0d2201e49fe8ca91846165414f827d0d16344c72e8cdf2362220468580fd23d2324a72ec13b206a333a72dcf392c79393e350843d8d2210f271ac46d001538a63458cbe905b0ef441646318de60bdc18386ef04a218c24d0c5711341389e7258bde946b037c51a4e23804e374421193c5095e41a48b84e1ba1ee024a701c469083a3ad400693c49bff064c0494dfd8b0a4d2a6fdc469084645c40138dd1278a171c24484b71bf30c142fc89a29bef172406485b89beb164ca084de9885e51da6f2c587290d377e34a8cae9bbb1a2c6a34dcf885e48c480b4cb5997632d4ac08cc29b9b1a2c67d4bbb97761a5458244d589aa15626e1c1b502011fcea9a87f29b7b549c51d4047808e45021cfc047073d28b60238a2c9b73011ca4c489b808e226a5c4c0471711368e02393ea9b1b011c7fe4adb808e2b6a59ec0471679070e02381c29b17011caa14d89808e43ba5b8c04716e1361e0238f849b0b011c7c04c3b808e30ea5b9c04716e52ee60238bb8988b011c622402d808e00b26c1c0471cc5) (q (ReplayFast.packedGroup 6 0x1f41bc924f00ea024c0358dcf12510de606080c500fa04bc06f924f00ea024c80b81ed00664984188c92f1e0507b60608f5f081e3d5a0d3c5710af23e3a08ac12f1255044e06c81a7034101f6089924f018a030403a807d18c60c4203ec0c1018a044c09780df00fa0f3c92788d521ba1fbc3f587ed0fb2446441181a927a2055c369411380fa493c06280c109de051c6fa82bb271e563c08a80df022504566fa814709de573c035846b0b0e3a346f2916d217a13543aa837f091241946e48115084616a438e41138576051c27784fd069601d4a65934102261d8c19e837b06fe0de41f7832513f23a244bd895312fa25fc366815d133901f692780c5018201d403e8c6303da0c4670c924d1ece024c169cea7019507b606f812f1bea233c1ec8fb080fb0b4c25783d9249e031406f812f03da428c3f787e70fd61f647e591190da6055c18882b900f91b4e14280c11c3a1d3c93f8497016e00149428dd883db0304062812f249e01d438c8093050a07b436990171ebd12be169924f018a030403a80df025e2354235809321461fb441193d10352055c70e84af0d36385246ac12f0e3206a499a881e8e33055c0af8e0e85a7493c06280c100ea01acae784ef028e037c46a83d91bea319c0f690a31f521fac235858722da3a346f2911909aa125c370871909121b2c097806b012602dc0128edb05a6026c9da48d580ea037c09788cf828e25040498061140d04e609c857901be127c75548b5916630fa448c2930401221e34d86a31a3521962c285791a111f4623095e68a731cd467441ff83fe2442282cb9b04762e72249c37b0a710d6e27492648343256452281a113850926061805903c25232099c06b282d0316282835b0492031406f80750926024c0998edb125210c43729617094a122454a87d12a063c344978f688fa34ccc40f449380ea024c6288edb12523a7c07a8b37152a124a282c35b018a037c69b857921e2310c138c49f026615e406f935b14024cc413884e30fda078c4118ff92a0606c4399850e86b7493c12480c500ea024c06f8edb125210c437284972c2e12942448a950a0a15e4099835b110e04cc2bc80df1dce43743f387ed1f96208c7564505825e037c2828efd21ba40c49e845058d3e1cd47ac435b8af21412124ce87018a09241ad8edb12521b942528489152a124c099840f1eba24bc78044939df2233c7aa435b9a6e103c6a6424984923a1a197c5710af233fa124c0c501be01d49278edb12521b94252848b091a122454a8249065e08240a68189126e055c0af84931bd90cbe76d8025086211b406f807500d6114458f832f0fa20d6ca368e89051e4d4c4b6948d056e016c4ad47d185362602197c91728b2045a124c0c5249e24a476d86e5094a122454a848d004a11b4061824904120534197835b28da016445a8e890fa10cbe012843112523b6c236826d185a0cbca368059116a1f4614788df00410cbea108fdb02b6017c306415b82b63d6a124c075065e030c4948edb0dca1294245848d004a01ac08b833304920d6ca36805910c90d6e0f68c1c84933d0c3ec82488333108c91840c59d0e493c078924f018a037c44881990fa20d6c9268e0c8fa3037c7ae8df1025e26820ccc43112523b6c236807500d613bc1d6845111c2078c0cc835b0fa2233e097892e912324a424b8edb00ea2a540ba8c5b14f207d40c48891119d1ae62c384e922360402249c7351ba50eb6717892900d6573473041998942125c2e383ad0d6e1b0c42a415b8e6a3bfa062d24f01be01d4062843527ca3a24147891112e62f5c73040c5a49e0314078c43124610316927846d01be3abc76d89290862125c2509521183e03141ad812f21ba0a14369924d0fd64c347548e10818b01d4927846d01be3abc76d84311252125c2508c1f03125484372870528ca009424988e103321b1c2d580f10d7203140ad88fa818b10c4a9089291db61b94382802508da1144347899900b20314813802081e309b414786d112221a3c078449380ea0624250849701be171c1d686b70d86215446a849311f6030c02f930d0bf6249260fc06b09de114432388e1075a0d6c39a8c1d8d363bfa1d6c12f075a307460f91549d5f11b49fc8a9508561bcc2f9857f1252215453c88d49d5b3f4c15c81b09d570f4ca684ea990e237f2443c3d90e5a221a74cc5871c5d316e236842b18b654840a391f51e2a0a4482d83ed0a3a2a9a62dc42b152a3b1462d8f230221113e3bb858d089d0dbe9c88f1f06dd230692e92a0889f2304a0f844b10da113c2ae4e83825e0eb2730c92908da38bc1b5868e9cbb4c744ea445988b23242703d23f1cb9302e7038c0b1a0d39760609241192d38be21a935c9b9f1fd47464c0da06601c25b6ce611d811fd674f8f0e84e335cc09780df0af24cc49ad87ef0fd61fb46ac844109ba1f6488c882304e2075c45781ab2492098a332d26d00410ad60608c0d17790aae2bc8e2e854343dc33240c1856a0a8403a80c105561fd472e42ab856a0a841554a3b8d1632aa3fac2b523f60a845b68a91193912be21a8e96881f127c09983ac856b01d415a8e990542386c7418a91081e01d474c82b51d060a8470d84af152204bc3488079206a3b82257c075056a3a641508e1b0cd2032c049440f9e3a28ec03c87f504fa45dcaaf43ad81be495a15ac2b51d32) (ReplayFast.packedGroup 6 0x238c2df4697a8ea3ecc9ea45e1807a11b434b45cf88465484236802722e2119c2e393c512622152269c12b093e44bc04f87e70fd61fb47ec91191ff2134a13cc27917dd16fe03593010aeb336432288548acf215c0da835a8a8f18d46dd4539851e0a0a27bcfdf0c5109fe29c8cca83ff024401e4059931a437201ec05903fe030427b8059018207fc01e8d831db62a4487b85b51c5a39dc1238e3e807b016406081ff1cf6151c73b8d8328da38b401e827f1cd61a7c73f899f2b3639c22a3c059018207fc34d8e7a89ef32b40ff8059018200f4ab78e6a889f437411f8566875b347c9038e56851311b42274283956625cc2648ab883ff3a1c9278025007a01640ff935100720a0c71d87391ca90a0e01e924f03fe18fc01293511db611b403a8059007216d454882830da218fc1448e331c3e301487d42898b6a091c5e38e21171a22ac49742839c6e399c712824784764b320ffd24f1db616d401e805903fe397412384f705120a0c9278059075a1cd434f8e41133e14d471c43ad9c420d44719429ba9521fba144ce371cd21cd472841ffa49e00f402c946d048e2f740ff84f6848f493c01e8059048e1a6c141ce3d0e72395a123c1ff0d362f820ffc0250afa2a520fac0e1195d06266a3869b183105d6951916282c71a6c6544133847e15d2098c69b195500f674380c100b200f46c180f10182016401e8e711a3e11946c1944d0fce3f2c7ec90011cb238fc14d92132046320c31a8132807b01d401e8092822b00ac48d40d981b2125c266884e807b016403a803d21ee58c498e81151906058c74c8289026200cc03787e70e723f2c8ff8e3882c7320c56a89ef01fa027c1f9803323ba2f0a08ac02508660ffc250849727ae173c2df85b52c6201ac1d68bd117aa2b5495886cb10aa091c01681470e5100f608a924f086248c4218892908da00f431f8282807b01d40c484312a4224a4a3a846d00b2320c01e94650262058c7368bdb17b239cc07e86fb143a249cb17416382c6291a098ce531a3e431201ec43112523b6c02c802502ea00f454a8a7903ea019c68f81fe822b13f402c8131249e11b4218892924623364322806b00ea045442a8bc917c630b45ed44f79cea38ec39a8e5489ab2a9415c8a8e864f153c193435d8c7e002c2368b4720ba0f0a15ec0c5029d073684283d08197240415e890e8037005400d835c818b18fc7f7839d0cbd016e179936318b90166743805900b607340a680c521ee493c21889290196125c91880c11d06383c9268f5e839b03140e6805b09ee13544598e0689ab030460541cd80b6031409784f70a8e01d421884d5025e037c0e689428a8f030445a8cda89ef3a1c9278431246204bc26ac0c500b6030403a81890e3226fa257c48b03510c4600593250e96164ca9083f50a55055e2a384ae818b016402d8075062205341048e1b02ae031404944af8a9e1db2062c00b0c7e031421888eb1b59055e03a805b03120c44104814d00b212bc076815701be24da257c00b08da18fc01c80c5004a3b6c2188a9112521b041d782c713a2122c7db8cdd08a24c4c1468349002a0ba41d14113832e24dc08989bc8957031c2dc4459801611b431f867b0cbe1f3c3e4861906521aa2103c20708a1057e83b835682af055c0af84591c01103e005846d0c7e37a4a11912a86df0ebc163931086233a1c02c863f001611b421889290507274428e851105050a5e494843110b62a52141c18f08a1092616682cf05de0be43ed83a2831f1bac475415d8d46345202dc05b1d0d045617e82f9031e53ea05cce7d1d81016e02c811500d643dc188829701723b6c2188e8d1e823ecc02c811500723b6c2e1843112522a4487b802500d60304062812f091a092458f81e10042016c5db8f63125e3c1a05cd0f7018202e46258c491b0a336c5e28bb5026e15e406f933126b60dbc46087e70fd6138c27084ab02ba3f6443887150b0217942f0828286230a5c07881150182016414b8c4b18922f145da812f125e2ef214bc1150182493c4949017092e3a0c7af812f062106a69dd8af9094904c601290f70c7e002c035846d08a213bc548843100fa0bbc17d936d052e3b4462741159d0e016431f800b00d611b422884ef09ee016400580c59db624a42ea84a480fb18fc005846d168e2e3476d405980ea024c02c81310229017606f90dd0fd6446492c405980fa493c06280c100b201740988f1503523e641648579283240c4a5141a98376054c29680710fda208c20783d3294616142bc8f9d01be24ec4a081a91db610c44cf8b3302aa49147f8440f9e5a15e434f80df1c46251a098d24f01e20176927807d018a030402e85710b5a315c09882d306223d7a02ec07d1e2a037c207405980fa031403a82af13e601640a981bb00be24aa02cc06b249e01740308059215a48c4030924f00fa27cc06c80c5018212bc2b185710b5a0f4c5b682d3125251b49cb942115fd12be03e8f15081f04bc606807102be1fb42d6882329450de624b892883db04dc606407d80fa0de408a41059d3e041208ac0c501fa0534927807501be024c08a81cd0862250a0e6c46b012641f476d892908621b9407a80e9094a12242b085590b1a3a443c1411580ea031406080fd029a037c049924f03121c640d3893713862304030805900be0abc24181ed0836073408a4379818a)))) (q (q (ReplayFast.packedGroup 6 0x14548f0828c82170154005803d08da18fc03a844f051201543a5874d001611fc4e88423007a11b431f813f038212444498451002a003c08544918df2057e257876c827f0a2402a874b0e9a002c23f89d1084611b431f813f00d6057ca328a8b058f1244478415f81b24e5c268413f851201543a5800b08da18fc22884af00aa01d4144847f007a002c236809102be3fbc13289d1084618fc22886f90e961d3489591e104aa29dc7958cb31e7204fc1a78e4e82bf002c4e884230c7e11b422886f90e8a1cec3a6912b168e17642e1865d07f20fd41d782c704aa012453b914d242232cc8ac815e88ff0a2402a800b007a0c2c00793510b7e488c2008091039e197412a80ca8617002c2cc858f0b2a11b431f84512646151c0e781c706160e6c25783fc8737002c236863f0b9612aa185cbbb0c7e002c2368b470be60c2c25793d48617175432e903b2a6e484472190f5091e58aa144c0550c7e002c2368b47007a01d4989865f2bd2176418589d10122108c1fc83f522ea0ebc1638289089a036442c8523038207241cd8f2a851311440248721258e1e1437c82890fa50c2e02a800b0c7e197c2ec95e9262611b4325803d032616542c785990616003c14685bf07fe073c0e381cb0492173c23f83ae8b9f003c00a846d0afa106a2dfc0550a8f121400544d180d60074007801502162a2c476430b80aa18fc005846d168e00f42ca858f0b32114432f95e90956073c0e384230cbe176425793c5001a106c2bf848f096e390c17a87210e4e40741d1830a89570ebc1638fcc84ff09fc88240cb819611cc15f88fc81b3213c06c892d09a2235a06cc0d90996236a248c8f3098a23ba23fd02128ca23fc46d88d311a2218446e44778d0640841e841d183a21db2239c2c101950e6e47a839a889f1ddc309836887370b045044375818a0542032c0650f3a1e545814361827a24aa185c5c92a8212aa158c3052a4652e2144c1c90ed9042e0a8806b08a2042c010427f8e8a002c236863f0f6a1c2c1e892171d15095e03b88328257139424f8b1b2af103fe34d8c2280ab03fc368805504fe00f208ac26b237d03fe3688055007a163c89b809101fe095c1028cef012203f44978cd081ff00f402a86d1040a045412b82b101fe0a2418590dd0fd6421c3f38fd9050a425434f8f651c2e118499794c902561394263935486173d4c39a8ef68513113c15840ff805600f4144828521ba113c84a87eb0fda3d4c6f790871ff20dd41cd80ff1e250ac6368805504ae1a7c01e8091056200f404882890d3633b212bc0550da200f421184772c39045601e80550da2081412b8115007a159c048869f056333cc39a8cd484ff00ac102891a84af01540cc86d0840b163c23b806b02e2300427a933f040a42fc0558a1903b207fe008857d019d056e3038c428267125c96b4111827a127c9bb912e80f71accaa5405580f6056c015811100aa04cca36920f1d7d04ce0ad807b00aa0444015803d1f3e04cc7ae846122921d9c3ee41339f3e108c94586a31f4d0156088846d02b601ec01e81330d9a10bca36935d1246158c232802b03fe12a4921886b10da225423f87fb24560a5402a84df0a7e151c424405580aa3ada0ffcea11d02482a099c46502b601ec0ff81331ec20ac492141339d2604cc77141ff8222056c03d85e103fe14d47c941ff884600f494585e12ade1a8c7cd411182b601ec6a681ff022201ec6a6846518823114a6c830b084a2d2c69b8bf909be15946b9864d21f504460ad807b1a9a04440ffce931ad504460ad807b022255bc69b411188e635d46a684651882311401e81ff1ae608f444c937b00d613bc0a285bf19b20554347816d0a5219140888a990e86467c43441ff88ca07fc7e28c4283ff26bc2398c41188a00f403584ef028a336439b929b0c8a09fc0708491165a175a0adc07b007a056c0ff80911a1907fe0ad846d00f600f40ff842f124602441b041ff80f6056c12b85cf03fe400443391772115173e01e809119dd095e01e86a108462e04689928b1a3615bc37d825706c314d4682425788464a2c34b86a10b2a173c9b482551509056e03d84d719f501ee03a807b02b6095c375802b0d2651b486e87e70fd63f2c84387151fa601541b0471580aa3a72349cba108c20a1486e90570fd6421c15b8fe484af056c03d803d08ca095c34990dd0fce3f64921871508da10bc49189128e2b095c03d90dd0fce3f6492184650d262faa13fc9af22521b2a12bc15b00f600f412b846d085e248c048853504fd095e232869319ae00f20adc07b04ae1c54227815a8e2b01ec12b86eb807a1aa40ff8ceb0e6a3332354c00719ed095e03d84650d26095c86e844f0fce3f649218ee084af01ec12b869b08ca1a4c01e8091199d095e2328693007a001c5f790dd089e1f9ca6a8b9a83b311b42ca85be80f711cc35486cd084a095c6e0857f00f61a7c0ec8cfc80f72d2c12b857f08e610946e094d917f2218c01484a70bda0c2c366803d0d421194142807b20ae0a54663407b96562b7c26f85650fd201ec3f346a98d5200f4142887b0d421b4e34d8d0a8d5314d43688465007a1a4c36990dd0fce3f2c880844f1dee11cc2118dc10b2a1aa46ea46d388ca1a4c211803d0d4211cc36945cf88e6108c6e085950b9d1b4e01e892319951b4601e86a123891b362f68bbe8d53) (ReplayFast.packedGroup 6 0x2ee3458d3680a3038405d8b4f00623a4c0288cff0fbe45dc41b8bed0c7a0a74135826100e60ccc13440bb97da02ec55695c10d22349a05dd0350d221a5408c80fd1a4e348c2e595fb0e9a197c008844b14d5013e027804d000e02ec0e1ccfb0d16339a05dc0bb1b0e437424f813d0a6a1fac67a91192af24b5ca9c8c3e817702ec3458d590a6a4cc41358d4d0fde1054092c7d90af502ee303868b1885013e003804f19ce038424f813d00a7465c998404f809a013c14580070bb24784013849700763a7c0298bef027a18f414e826b225e1fbc3f587d92232097c00281d32399014e91195e30516181c05d863d053a09ac91688bf0fde1f7c3ec825f0006074c02982332bfd02ee00382b118ea14d423a8a53084a05bc0a18be9100e17f2027c04d000e013c56f827d017644ba027cd8d00de1fbc3f587d92232013c7258175263e36cc38d8af2809f363403787eb2232421c562823901c2127c09e804f00024b5a05dc7ef0fb2392c5f7404d817601340928d370d16336a0a0cc75000a3f8a092c02d000e01a40a081c319ce361c39890dd004e1fac3f691191ff2127c29a92012af236f42868cf5176a30fc04d84dd02f2049480841c3805a001c78a8dcd000e01a403787eb22321a2c013849f2b364804abc8dbd1a9a35ac621809b02f2404427a8125a2b611f2026c02d000e4dbc6c5804d0386049454b404d96562ab45168073047203843f787eb105e421c88c804d009d070e003868b024a35ca05dc0bb03850a9e3ff883724a202da05dc02d000e02ec59582811b160a9a05dc02d000e050405d8ce705020a9e03787eb210e44648f08497104d02ee0168141000e0a9c140849f00e6566c3f787eb19ee42a43ec911902f217648f08bef053a0974aeb8fe318520ccc00284f50176045c1a6885105950a9e153828100de1fbc3ec82b11fc6000c84842b1a4022faa153c0272bf60504140806f0fde1f641538fe300064542153d1bf17bd097614e825c838700b400381c319ce336c54b82391b8e1fbc3f5882f2232127c18e41ef8472421c41592ae838700b40e181ef04ea001c5568adf028201c43f787eb0fb244647f180e122cd07be6c590348387001c0e18ac517de475c5f541c3805a001c5f68ac517de371c11c87ef0fd620bc88c81c328f2125c18e41c38d222f7a0dcc43317f105d6135846309be48bc916800923d503060eb92a30faa51bc99b40b99a8e2f0c0e1817480eb18fc5a38b8c80b332ac5b38b650c7e2e3202ac5ed22a62d8a01ec69f1a2d00ce4918092805700cc3688055007a030403a802b037210bc14480b904fe016205cd46d085e172c491923121361d5c05c41b98182015403a81b900560d0c84882a70fba07bc77d8fcb0fa10a9e060805500ea06e401586d106861f747e581ef1d2654d45198fd283df1f7c8bb8055018248b477241b980ea00ac368803300aa00f4060842308d2488c08586970372012c12a90911f2a3cac5388f9c837307bc36840b983723a4c05c41b983723a8a03ac6d10066015401e80c100ea43dc1538289a6a20034a36842f1bd243dc2348ed5083a106c491858f1cc901d602a80c100ea0a24153ccf10e72334a144c0c100aa3454368803d084611a4085821f8d463472085c599090d00ce02a80c100ea00cc68c82891ece042c6f08f98821701d40608055006634641448f67043e00ac3f9810a8513042c211810b007a087c13fc58f23e5087e02a80c1006601d468c8fa5043e3a4c7b3421f818201540198fa5043e14d47cc421f821607be2348423124600f20dcc1ef1e2d055e7fd8fd080b3015406081571bc214d47af403380b201d408581b90182015410f8cf100661184142803d0b1e11ac02a80c121ba1f9c9ac953509ba13d468384d3192d087e03a810b007a06e40e8c58f084647ca0dcc05900aa030468784650d09055e7c78e931ead042e060805500ea339c6c380e100aa0ad206cc13d1bd501d601e809109ad016e396811080ab015406c800b08da01d401e810b225609fc31f800b08da44ac4e884230cbe175402d870a8217002c31f8599280203969a895e9001e0c2a06cc055001611b431f803d00ea0a2423f89d122560244211810b08ee06e4072800f01b23fbc202821f001e002c23689d12256024406c8405248e18fc0ab81a901fa122416340d98bb219741fa825501b221640e4847282af1134055924700162744211846d2362300c25086b9056231842aa90d3109a50fa072d2470c7e002c4e88091261e0dbc1ba800b0c7e4c3c2368451095e2744005809106de3fbc31f930f1b5a11b42289247084644ac8f0825501ca1d74545905f069e153c0ab8a7703920c6c79c8d1681cb002c048825507260744a91939f01ca29dc15383611e550dbe00584230c7e11b45a383f9009258ea0dcc0550c7e002c236828908fe44ac4e8842308ee042c01e836f0372113c7f781c1043e036223bc6bf0e2e417a227c05508fe00f40dc81c100162744211846d0c7e1144227849083730154085800b08da11fc4e88423051244ac31f836f0372003c035840528ca0ac607e82c683730154144810b001611b423f89d1084644ac31f836f1fde11dc01e809108a22eec37c844f095e10143b682b1002206e42fd810f268d113e02a800b08da11fc89589d10846042c31f845105120dbc7f7813f8eae)) (q (ReplayFast.packedGroup 6 0x13bc54c846523c21d2c2e185d5089214a408384770cb2021c228447798a60324576920488cb025c0038035088306042748589230903ae23194732726025c03480eb08f213a442b858925960b1cad2845081d703ac01a9473004a0ffc2198b9b00161a445da40eba8e612ec231811d01d600b41e9802507fe10cc003844081d700941ff8433000e03ac220cc19006a002c22040eb804a0ffc21994732726025cae8800708ee00d400591e10e96170c2ea80eb06b22bb43e383e9064a2274294811908ca1244254847e89232d44304860b14fd11968f0800b1b0a119403c4359805a12442548b0f06b21eec4ca8b1514ca19b43058d8486b32c4c3e591c915ea11f41ac940915cd124660d847f8d2233d223ecb11131e133c5834477800e11f423b85711836391c36c870b05e63f6c58585e319ea002c01a447da1da564c1f4447796122c3426084c3163220f44c84463804a0ffc2198c130d9e002c115c6911991047604b822b08e604740c08b85006904761158473000e11dc65181551862047423185632ba5118e003822b031613a42398477004a0ffc21985230eae118a23bc74f182e52f40c54473804a0ffc219831488cb40d45ef43158f5a002c232422b804a0ffc2199473012e574401b8069062a16bc22780cf004208ac154800b223a118c232c6a30d3e35d2231c6cf1825113e23c806909d2114498285610b1219d415a8782862b00941ff8433272651cc04b95d1006e01a425d8315089e391a229d6050069113e3778dc50db21d3c2919027276a227218ad473097602e600385a30e9e305c01283ff086651cc18a89ef1832320c68f80fd000e33e4273845d07e601cc3f38fd9246a360c00580b8862b51cc01283ff0866001c2d1874f182e0c5403080630ac6113c08dc45301be046c0d8881f22ee43749298d4d23c22bca229c0070b461e2c61c8c27196e12a406f8963047600d48528c3c889f001c2d1874f182e03f218ac02507fe018403180070b461e2c1a5843328e64e4c10b86d9006a1c2c00582f30552113c06f823785720b044ae421780c6001c2298463042e293c2678a4a842f0c541d8819b1e2202fc5e78bd313de306442e82ed042e08dc2f28fdb14f9118e03180610582258a229c06300c2001c229846108c60b044b044638992066c526446193de12a467c445389861304160896a889f001c226cc1908831a446c1443d903a45ea20ac64b0d390f5e0158bc084f300ac13c83d719f509e632582790d390ee6039845d0952159426f87e70fda21bc9778ff9196a14fc31b8639214e50ac28583b909321daa13cc02b009a00ac595849f001633ec353813d04f22c1499887ed1ff2026444b84dd0a1a1cac3988dbf005909e60058cfb0e5a15dc13c8110881700ac1ebc00b0099031e0a69447005a2cf406343758032203495c42af934637e406a95c11019014601583430d2a1a2c918809106ea121c8fa8453088a0abc293852507ae34fc6d48d9b1afa1d3c164813528ca15c402843d780561a5433487570e7e1d2c2dc83ed0f02350c6cf83d3026a23a45068a150cd614bc43b806c855f0d0c1ba848708a647d404892310d221a2c33483d70816105415794651251105601590f71a79102e01590f71b310abe8fa82b709520aba15bc02b21ee35ea157c57122220abc02f8add056e29ea1ebc02b1a7e366c6d08d7d2c6215c42548d4f1026037c69780b514550dd601586910d161a542c98da521ee36a21b7c4a92b5220ea1a1c68b06861a441b0c02b004a0d844048d9326a236421b0c34d21ee023469b434d811a349a1a1c02b18ee2cac3488d03011e51b46528cb9025e40d466543338e0618ca18ec2851a6d0b2e1658450863718fc32f89d107ea148a165ca49056a155a163c6c109e60ad45398556856b13cc37640e58c7e44dc0728e1a84ff10bc13f8e1a856308ec60c42979c861dd4281426982921d5c70442358ef637a2110c587052d02ee0038ce680a700ac6d0404d809a20245cf88051216127c09e8053119215e406f93310a6a4d6c3408a010fce1fac3f684e109c644644118ff9115e06ac0d8850f000a000404e83b102d60f5c36a881710860bb44258adb0eb608d42f3822080a7202409e849f000e1a9c0708052809f127c06f85790d010136026804f19b602ec04c8c8d025e336c01c90f7169e349c5f6826b251a01ca12fc061129508be14090c0809f0134117804f0132097c01b827104d2437429a87ef0fd633d45de87d9223248744578295000a4a3a134c04d009e097c117868b04e108be027825f0af208bcace8c3e845f013c12f868b03bb15e4ace8c4280a312a4511404f809e15e43258137013243dc0288bbd1b0a127c06f935b0a6a4cc41358c0d140211042718cf50fde1fb4088882102aa1f6441185af03620a548c0873280a3026487b8039004a574401b804f00a201a413484790c860ac414585d9244647840ee806100c600ec41892250816122c24492870ac2035c11785ae856304dc150806d0fde1f9c3f587d91fb244646eb8537115d09a621e853517d209a45d042a197d640d45ce426184c231d2027c04f013109a6135928d2829098681a8c3c80a300b46c48051005a3c5412f857916ad097e6ee8d8280a300b41408d8900e21fb44118099009e15e4a51404f8542360a026c04d009e001c5958cdb00a2) (q (ReplayFast.packedGroup 6 0x312c81a8bfc8dd70a540c246d1850e264a0c2c1850111152e2a5939c8d9f064c04c402b8056273a360c02b172d1ae601594488d4f00ac5d646a580562e9234ec02b1a651a4e0158c7c8d0f00ac63f46858056364a341c02b1a5105ae015816a82cf00ac0b34169805605a2340c02b1af919d60158d3e8cdb00ac6bf466b805635c2326c02b1a4118e60158d308c6f00ac6344613805634922fec02b18b117b60158d2c8bcf00ac69545e580562eaa2f0c02b1ad1176e0158d548baf00ac6ad45cf805631ca2dfc02b1aed16be0158c768b5300ac638459d80562d7a2c1c02b18d916060158c6a8af700ac6a1456d805636422abc02b1b2d15560158d9c8a9f00ac6d545478056358229fc02b1a8114de0158d948a5f00ac485452980563592285c02b1ad914160158d3889e700ac46444d78056355a269c02b1af113460158d3a899300ac6ae44b3805621e2256c02b1b3112ae0158c78893300ac6c744918056366a23fc02b1b3d11f60158d7a88ef00ac69a447380563602232c02b1b4d118e015882488c300ac6b14453805631ba227c02b18f511260158da4888300ac69e4403805620521f8c02b1aa10f7e0158d4e879b00ac6a943b9805635121d7c02b1a910d660158da8869b00ac6af429780563202149c02b1a9509c60158808849f00ac5ae422b80562e9a0fdc02b172907ae0158ba283bb00ac3f841b980561a9a0d7c02b0d4905f60158ba8823700ac5d740d380562e4a043c2810ad90136015804c80bf017c9c985b5010e06e404b80d3069a001c60c813723c235d414280710fda208c3f588710fde42840f18bdf0c7619542bc8137093e037c2c084ad1401034e02f91e1010e034c34d8d3681d7176c88440d1800e0342069c00700be478434d80d0818f0d2406340d19a8e09c40ee40b9989631143438bf0814b1a2ca548bbc80bf009402f83fe80c3009498d86d914d2019a02fc087014a017c04b8433084e01840c080d280c300ac0438433014a01340058e89051e109c012806101720bcc0688201269a041a05cc02b012e021c003805f009a002c744828f084e009401b8069017203aa083c10712ee2b2c2678abe820f041c4ba84c91585041e26184c112f503ae07e814d13c6278426184c1127655cc4f440d3805601340058669000e167425d828f1d12034c34d8097000e0d3461d8c0718322e6c60d81370771034e6a38d6b1a9a0cbc74740a58056021c0268025014a101205cc0cf049e434a052c09700160a3c744803704060a8c043802500d24d4c0108e0b0866109c03080cf0016018c04b847b000e01a4933844b075e452c2a68fb30401018e18a803480bf00ac0318097010e013400580a5051e3a2402f8305004a001c9c99353035e03f40a6879680c7025c05282f5004a018c05c843301a31c2c36c840480c700944ca80630805017e030805f01730c24182830105ea574401280690966100a052c02b010e013405280972ba20c240f58025080a0cdc8aa40a5812e06e48f082f5010e5744012800728e610142ed859d0e16029422585830171033639394448173025c23d80690955029604b847b06120c0417a8007006e01a42289107014a125406982030cf200d43c583ef2c09021e04b95d1004a001c034939307fe10cc04382f506020c2405c8dc507de03344d791e10b8e2274075847b08a2441c0f580d081d70bd404b800706020fbc07587870b46114a075c309060a0c0417a80ea819b0bd404b800706020fbc0128dc5060a0c24ae880cd01d6001c3c385a32c0a03561158c12819b0bd404b800706020fbc1828025006e01a4005847b019a080c9a980d5089e034601a85a31f9a5812066c30500d24d4c06840b98172002c3c580972ba201a4066911d006903360438301012e02e423d843b00161e2c9c980cd020e19d401a81832191041e04b808705ea001c18083e908f6002c18495d100d2114466c84ed09d64d94149844902960e7a066c09705ea001c18083e9001600dc034820302fa0334148814b03f60e7a05cc78b010e0c241828301004a4e4c04b95d1000e01a40838589006a47843a585c30baa227429481e101a203540d780b90295041e3c5808706120c1418082f52726025cae88217006a03ae9018724810f0094a399393012e574401b80870606041c075811b0f1600d410bc74b279d046e01283ff0866371404b80eb28e600dc9c98087020e12ec178800715e103ae04b8037004a4e4ca398087020e001c07585a2820f0bfc03484790ba213a4797818508a215842d480cf21a60084360935323c21922075c0eb004a0ffc2199393010e0bc43c583df0b12041c08d411d9a8e35ac6a6876f1885046ea398589097603ac3a78c17010e0f7c3c5834b0ac60bc417f802507fe10cc9c98007006a47842ea82530e1603f4077821708fa046c23040eb810e51cc04b800708e603ac2c484bb006a04741e7874b060657449c985c30baa227429482f1004a0ffc219870b052e44a40a5411d85e200941ff8433272603ac2c48473012e00dc08e91a3006a175438582ff23c2094c3a594731fb60d641de8089077f0a3462943598b120d6428283f0823b03ac2c48473004a0ffc219939305e20efc083c3cd006a1d2c2ea8a0a81d711cc2314087804a0ffc2198315023a00b4a399393012e5744003806908c603ac22084bb0316) (ReplayFast.packedGroup 6 0x4c8c11a91f709f6123c08f8ca5114e0d2433082650e56329c15e89fd137614cc4454235990618fc64e8b010b0211bc0348b65261e190c6d68ca502e6099411a8f410b1a1ddc451867b0ab60a54208813d06ba01c41ba87e70e9a545464f4235995e18fc580858100d24c3c6d6823507d105ce2c080690c7e2c046d6846f0c8630245b38b65224e05cc65783e98d4632a21e5cd1f0796377c580813d1a3e01c44cf8ca91e82108c650928d19390f2eacd8ca686f31a546564375a5c630221b7c37926ad0cfe81a8452865f14347188654863b475c57942e98d161242169c6530af9004e2118043004e004c8b8402380462c02157c04b01d90a8623a94632c51098622e836e84bf0f2c7e6422188f2190a10dd44506920f1404441e18d2a3cea0a0c3431a0d04e60248e42824f155c091c6a30ad9047679c8a5b057e299a068c00b0a5d030e348844e817b1a5423040b9824e184a052d323270900ce2368032813712d425d86b305ea1c2a041d475289649fa02ec525072a148a010c929152a2754215900b0b862cdc24480911b961cfc169822106350016367809700d200dc02f8023005a064c052800b08f6574402e8005028e33642ba86350dea0c2417b8bfd188a086c32480ef21ba037c09789450fde12a43ec8083186900160c9812f00ba002c02f8497012e030c3f787eb0fda1f6488c88230042037c05b8005013605540c0832f0355026e0058d37012e432c14a928f17d900860058193025e030c3f68ff910461fac88c805f1d3e017407b8097004a125c034803701a246a414280df0af222bc50081ed0362044404d809d02aa0ec40b580212196205c952884303c61d6a02ec00b00be125c02e80b901ea064c07e80970016017c24b803701be030c3f587ed2232208c7fc80bd24b20b546218c37050a15e49ad81ed0a1e06c46d181550e560f3c2e880c72195030e038933106390176622805d177102e604b800b083e5744034805f208e064c07e805f092e17d403887e70fd63f6488c80df016e49640008c27107630e2052c12f018602e405286cf023a1924039411d81be017c24b80970fd61fb488c8823016e4f4404d95a70069030e09780b9009a008c01688810ac61b3c87b80a52b92025c02f849701be030c6258bbd25ba09ac38a807319ea105c3f58bb510e24d12061c6cf012e037c87b80a50326030c379830905ee086c5f880ef0bc6252a061c6cf012e037c011802d0172013444090f70eae017c2508025014a572401b819325ba1c5466c84170b46030c1fa85d91c860ba419f90b30f7e0e8a061c6cf21ee008c016875700be128c2508025092e025c03480372016116c0918265054201cc09c87eb04be4464936902e81731b3c07e80df01721b3c08e900b012e029406f805f004a064c07e8497006e43dc911801300c24fd40a0860d1286030c7ee4141996e01e492c88b924a504763678097014a037c02f804d09461284ae8802501fa01a401b8023005a10cc21383f5023a126c12f814104362ed409182a082831b3c02f84a30942025cae88023005a04e46258c3f25ba1dbc1f441398bc62fc45ef8123206a01e2052c6cf00be02941fa86cf0232008c016804d028e017c25184a1012e5744290849701be047409c925910061fb4039826504d62ff422d4139828e04645dc8c3f0246098208ec0df0173017c24b864900e61fbc3f587d92232496405b8141187d0296367900b0d9e017c08c8023005a01340a3851d014a025c01b8193004a488c87b85c30026018405c847928ca2664061805f092e025c03480371b1a037c03987eb03c2446433240b9a446017c25080972ba21b9428b811900d2084c22886ed14c50296026809700d200dc02f80250942402c05284751c0a1c5c88582af2b8e58c41ba8020814b02946ac868b1779029604b85b500be01340c984a30942574403480a52c62171c05c86cb1d2a047423c82c6814b192409c8073206a1fbc0528d868c930a141358d588beb0a1408e43d38fda208c89a427b882a33ea109c6e50be9070e3488c2280cf20b4a6b4023804606e4034827b15be2dcc5b8827900ce002c23d964501ff03fc67d41858ca611ec4d78069094221541fa8a872245019e011827904f62b7c5b981b916e2019c8f092dd0e2a04d40438cf680cf070c011c27b0696025c02f803700ce06146da802307a61bac02388830e2e04d438d80b916ae128403485630b0a00d423c8715058e0a44324915503be084a38dc05f0326025c38d830905ee2bb4077829101be25c238dc47b004636d4034865310aa0fd40ef87198522084a38bc037083e3c9421380128dd7061404b8db5006e017c1a58883026a1bac3488bf1010e4b7438a8c1a8dd704d40058c4b25ba021c1f4c71519e9086ea318b4c830b025c6dc8a8114c601a402f813516ae021c2b18af308f24e348ea8139952e1a2c6b9406785020d2c0c9815300ce04e40c9834b07a604d44ee83ed0f16102c01a413988160d2c1484067826a01c43f790a907a60d2c0c9815304f604e40c2802300be025c01b89dd12660fa403383f504190616026800b0521019e23c803707d2019c10d818521d90fa623c8233064a0b0c37583e882732ab4026800b027235ca13dc27b0d9d1c5603492fa84f70d2c0f1805f0dbe0a3413d834b03260b6451a83d313e62a4a376c00b234a))))) (q (q (q (ReplayFast.packedGroup 6 0x8ec9668c8682c3001407e8c910326081c64a90dd050a1fb441180ed0ae2037c29a808703ca4f440d88c8f191205540b08c99079e1d3c2c98113136225e41cb8387130a262436a833a840f001407e8c910c6e02041368059040e51b40ac8c97190a40d4643420782b2325c3488c9283db12149118cbb206a33320acc1590879062e040826d03da108c9d09463181e5524021846f00d244e42c9857f15fa397c2ea85c30b9630cc10391c71f66084c6fc90f90cae196417982ff1016062c60b83ef203a0d046fb41ed88464e84607954903da39946f441ed884611bc040806904c2114489c85630282303caa4826d0ce643e40aa805901be1f5c0f64311a7aa122418842618102108c9d0954908de09b4225820704c24f52188c4b71d3e37e2130c65f0dc23c6a103d4630b86172c6198df90bf228f487c82ff171a062a040c46f00d209b431f8c09168e02041308043084650cc60793a113a20954247829b09f6081c357931304ca016425b82f50e1608240a694bb1a1656ac649429b88464e84247846f00d213b4a40857f2c250986040846f0c7e2d1c604826d00b2098427684eb027e47dc1888e4302322d845b7876f16f104fe604863f00d20e6c7f7813f0cbd0986136806908de020460486f906364d1c31f905f0e4243d41308fef26260e6c3db87b527590986132808104da4184604934709ba11bc31f805905360c6c82f876504c2000403987e71f8e21bc93b8c8b0ae2391218dcde901ea43d2130d05f0eca0c6c1308ce90ede323a130c56b28321f9c3f6886f1046098464581592512150a14dcc0909ba09b402c96111a01020660484dd0c7e11bc136805906ee0a6c006802900860104040935107a219fc3b28fdb1fde10141328497063634042bc82728637189418d8ce8865f342c3128d02863715c4130429b88de01a414d80750bb2172c18d82fb26da15fc5be825527422eda14dc3770c7e302414d863f0cbe3fbc4148011004e0a347f780c5071247b41f4810e863701d41fc90ac853712bc2024273a76e3402136c08f04da12ac13f844f04e6491c14d427384da12ac13f844f04e60a6e348868684e709cc2d7863709ca03f413684ab04fe163c4e8829b0eee140422c85a90e560a04571429b8536113a139c26d095609fc227858f0b3a093c27491b10b52114c139863704ba1a1c18d874b05371a8c14b427380d60a6c746426d8a5a09b40478273088a11b423486870b9e0cbc2d78595028a2f94980903d209a51942548b99052d0cbe047827308d2173c2368687088e04f4acd849f04ca222422785cb0cc109ce047826d04e613bc2ce824f1da6112c2d7959b04ca1982139c08f0b3a093c136806b08a209cc14d959b0b5d0a6e2ca8a5884e709ac229426d811e18dc13685a90276139caed87e71f8e1d1c19a845284db09b4139832f0282023c14d432f8b2a41b214dc26d0d0e14b407e829b0b0651b48f08dfb089e125c44485ce85370cfc3434273811e1674225826d04e613f414d84af1bd10a6e061868684db09b45e6863f08da30242288583001e4d4412a844f04761a8c14b85991426241c2b285ae84db11b431f8b4704da023c139c24f0b5e1d5c608426d979a11b407e808f0b0609cc14b8e630e9a09b49714273979a160c92987ed1ff218fc875872b0cbe57a4136c4530b6a091c2274263811e01620b9cdad0e25042689c809280b32c040b9842f00b204246564235828e10ea0b9cb0100b232b42c0846f02e60f2c2438593194905ce02c8379195d058e02c8a3b195904c65808059195a16041e58ca50b0e11bc89581098d2232a2081c46f09ea060422a4059820632940848ca900b232ac64e863b0b022c04a369083193632843f487e725de1a7c653899f195d040e0848ca900b232ac64e826d02062c042c0846f00d22d9c5b2946d0aea10bc64d83fd00de16d414d410980b204c2081c109020632ba084c059195632740b19061021256da0b1c059195632748ec8109046a3292084cc83193a05cc64d81d700b232ac139863b0fde1f641318335193e1f9c3a7810902c508d664184e5193a0164655863b02e6326c13991d90fde1fb47fc90a116021a6ca548ca90c9e10bc197417380b232ac580946d02c5047e225905e82132c04a908c9d00b232ac31d8429194258e476b8ca68207016434f8caa80b332742c0863f1812047c0aa80591906042468f8103193e0a2ca14931302e623e4652872b194e0d7465741039906137419a813b0206203c3f6806c82130164580858108de18fc08f83c900d208d49918349193a326c1338c831812104464f828d066a04ec08489da846b016431f82350cbd1046580858108de18fc08f83c918121d342a983e9810a0f4202cc5810c7e302426e924706ee01646538ca50cbe1984395826507d218fc2c08377082e302208fc63f023e16041bb8c090822105e5b38b65095e49c2208c63f023e016433082650cbe1cac2c08377194a491c6538c0909ba0fa6146874d093a32ba02cc5810c962c042378058823f047c2ec82358b9616046048c9d16ce2d9464d826703ae08d47268ca4846b32a464d823b0b6a13f48308fbe823f16045b38b65023e32bc11a88b707d108d631f865f046a047c657866104ca1cac6538c83194a0d762b4888a823f320c64e863f0cbe1d3464f83350b023024580846f00d2) (ReplayFast.packedGroup 6 0x2474041807704b6188c81f80ca82a301ec00f91b1016227d413a81510d3a239419a8129038a01cc48c87e7057254520a8c07b0b16007c8d880b113ea022c0a88275001e0f540ad88e5226e37142f6816781fa1bec479415b8b16274400e800f236201ec0e2891d121e020c3118257051905462a7863907aa239419a907312310326045807b236202c44fa801f020205ec06481cd0cd6153c31c83d511ca0cd40db89188193022c03d91b1016227d42c584e9003e06742a7866b1db218e419a8129014e07149c789c0816311ac422843b078a0402045d1b100f611ac334808b0c8603240588845068a05c408040c9a3621a542dc40b193ea007c34a825d0d39029e2c580a715421ecc54f40a793ea01ec23586430b1613a4165845123620a3432c865b23e650946f28413036a0404ae3878303ee0bc43d594271391022e8d8801f0d2a01ac34e825d0b7101ee27c801f811e029c03d801f011611e403480b109d2162c41a84510e3e1e0c1808f2f001a010c869906507fe10142918aeb086e172c29d40a7803e3f0c026407b811e11e400f804d0b2205e4867807b038a231484b407b88f2007c047804d09d2400c0bc80a7005a0a042c890cf215601ec14680c90dbe029c03d942d011e00b4140828d0b22502410040c9873e03240e082ad0a420802053c179003e023c026807b02921d3c1f28f3d23621024a1f407b811e01ec053848902f21644a71847900d2009c05884e91406433c4d784510ee6041c16886cb054245542d88718820f122403480cf20ca0bf401f883e8163007c02640a782f2164400f802723c211e4034804d09d2433c20284510ee6570a03dc59102f24c1400f808f0099007e053801f0086005c0458107011e09e4058807b022213d40e38a6a8163022c0538107011e09e40058c01016230aa03dc17929c6041c047808b014e09e400f803f0086005c23c807b06e61df43bf81670223002c32483c90163056c34f80b080f704443bf8179003e005c3be81672082538c08380a7007e010402180290116002c13c8649051e0de407e837d0aee27940a88187032201ec07b93bb21a62b3c56084c1159106460c8885282cf13d450c411182f2007c01f804321ae46b2083c01f007e010c0bc889f21aa164496740a7906a162c034819d09d2007c01f804302f2434c83286b315d622c4291401f82f201a4a73801f09d219e445e401f811e05e40458279066e002c2e88479003e086c0538107113e16443bb844b0ab6582c33d811107fa0ffc01391448223112c30e8327086d041e047800b00ee03dc08382910222073c0e383a28223023c00580b100ee03f408883a3038207f4070816683fb1a7c69b41678aee26c4396815a8223023c0e481c5189a420c0888d2324022d22088c0e1128e1e9c4a74107820e071419483a707d5041e06483a1005903de36b8758814f023c0058649014e03dc03d93bb020e073c0e493e10401041e23c808f003e03f407b80a7066e002c3ac86e30d6a1ab403d93bb0e56086c04582790c92041c2b181cb038e03841e58111129a218c69186fb1a4d041e0478649020e4d941474107820e0e7a07bc0a7011e05e4005889f0b2213c49dd80f706d1041e0e0820081ef19241f281c908ad029e05385910eee1f22053c01f011e022c13c80a70163348c3038c30814f007c07e80a7039e071450240a7811e007c07e833708f2086c0058649014e00b4148815104821ebc4ee40a7866e11e400f821b011e002c32480a7074a071c4e48852814f539c2e48677011e007c19b84790436002c14780a70ba618ac0fe83a3038e230a053c08f0629007e19b808f0016539c15181790ba24e9c27a8f371432028c6b78011003e029c07b80b10232362c1ed8107051e0e048aa8211048a0c5409e8d22820f023c2e8817929ce0a8c19b93a709ea28640518d6f01ee02c46c581192522029c00f8f370116002c324816707521d649dd86b10dae0b840838255113629440598a56820f023c0bc85d1066e13d450c800b0c9211e484180cf0ab2072c08341678016192403b832105be0b748ae86cb220e129487e889b12b629742678a5681ef07140c3910f07b502c627a8d6f274e539c0bc85d1066e286405192911e6e023c0458279001601a405881c70cf246b2058c30d09ea2864053801f0022028c07b86490a5a0f6c88780b1051e0e048aa8211048a0c548df8c1281630d2c0c989dd13720ec40b3881910be4c5c1e887590dc64eec36b89d913c227a405887b11276072c4f243d193ba0ea44f580770f4a27a21e5c111079356cc5a743bb8cf215821cbc6fd041d0df65a491d715dd0de69078aac86ef0eec1be843a83eb012c07181f481bb0de468883771ce603741cb95191d850e5e67e946d19fa11fc1bc8d111f46023c73980dd025e01b433787ea86f333f4046847e86ef33f4047847e86bb17ec33e4349960a00140038ca286833d44a838f8a867f1a2c343433b88de01a422588a9056a1582103c005040e10bc19d420781fa081c64c869f192a488c64283d324a5081e00282071926267c0b04207867e081c647433f800a18dc237859322560cee649869b192a00141038c8f0c6e0cec034819d0101081e103869b1929081e6f1820706771a4464b42078c6e302426e8261190a081c35185b519320c6e1ba95f51fdd09864568914840f)) (q (ReplayFast.packedGroup 6 0x339a079c5970e962f94614825d17dd008e079800b19ce308c011868d0691008e0798023003e1aa40058ce704f2165c3a58be5185220445f7412388d25832079c26d00b204d40798109a06a396a079c26d00b20a1c09a80730fde20bc017826f1a29034602a80b1805e02060408d170d223472040c69502b900be040801f0126015431f802f0cc6197c8ba8081003e04c492380fd0162441471a8b4700d2302406889d11c06108c2ec83f505fa2da4079402f80aa020400f8131248e03f405891051c6a18fc5a3802f012601a46048715057a053c06889d11c06578c21183f505fa2da412a80f392ae29da068c069090a15342a293a1078500be040801f012603443ab872b00aa020400f8131248e03f40588e350c7e2d1c604802f09ba03cc32e810907de0bbc9534109a48e03f471a863f168e54dc1b382550fae271a079d1051fde0a2c12a834f1a0621949e040d180aa020400f8131248e03f40589105040e38d431f905b07da239c5088643033a024c81d802f141e4564307937d13f502c6923801f1c6a18fc2c696170eee516c0498459010a01a460487150e9a156c6d6814f064e434c9cf8c650225020613680810125019629a85ae80ab019421480b10c7e015445d93ed2516024a058c0651daa02c40478599052e1a5434340b180ca02c40c580928163019476a8429003e024c021937f016217c487c82a900ca10a400f809327423b542c3922325e21f9205ec06908de1142032c0bd04da016404980d10b0e163403282fd05de0be435a93a71716255c07987090fb603f41ec814d139501962e58123017a03442c6848502524bc4084872b00ca0c141798fe11f71019605e80d10b1a09b41218587012601a402c84850906158c128832d0c52059c228854d0cc213749e180651a110426091812925e202f4242810901a21634136809300d208840b9815102ce13da0a8c30505e605447dc4129817a1214068858d0c6604a41798151a84e37a2094c0bd04da024c03480d10442161c2c68123090a18cc094862d0212054407e816702e619841ce815a82cf18fc3dc415b8dae3f84a2982f11256056c7f782a882b7196c6d6880d055216f43654129ab060f9a091c0bd01a216342c3826d012601a402c84850906158c2e6812300ee04a4316820d24d60994145806f2aca416c1f687ed104606b40aa8089046205440a78a068253048c05e848501a216342c3826d00b2092c7f0929507da559482d8153140d048e2e680bd090a0424068858d0b0e09b404980690c6618a411481290246053c0a8ce8d248e1ee2094c5cd252a2d1414587530bfe1b14879412380b2559482d83ed140d042618482f706060c1c35e86ef2ada3ee42e6825081a302f4136809300d2121424180d10b2651b46f485cb0a22146c28e845107ce09245fd92dc81a302f4136809300b237a4040812f092e050497b87ed1ff246a40f68d0e817b09b42178108817301a47468673243902c600f858d090a152a045c6911cb101ee04b81b880a7024c00fc01f00f6014c048826d2402022a00fc07b00a6007c13f858f08d602c4b06847c816302c400f80b90d2219b205cc1d100f502c603d80530b1e27442119247012209b400f827f011602c4900847c816308fc90080b880a701ec058820501fa014c03d80b10b1e44dc048801f017a032634d844e817b014c142808b00e21fac88c807b016208142c79137003e02f4abc85ec817b1a6c029c07b0b1e02c489b808b0122007c34980bd00a601b43f5908722921a04211961706b21a5c59840b1816202f609e808a816301b43f787d9003e02c4232807b017a51b41ef8e4b069902f6058801f08ca1a4402940b18162022c00f868b21ba1fac88c80bd2af218e205ec0b1003e1a2c86e87eb22320a14045807b09fa02f433580e1093e56cc670866d053e0fc205ec07b00d63a34235858f267e022c27e8c150fea00449e280ce816301ec048801f067e1a4a045c0d1017a02c404580c90b22007c04886930d161a1c2b3842326b9034606880bd0162022c0648a031e2a007c4cf95b3033211f2068c0bd0162022c501823f16aa3c5416480cb827646fa064c0b10116280c016801f017a06bc09d8285000e06e4ad991bf01c2077423195c1084a02d420140bd816213a4045801f207a46c40a280bd0bfa0344016825d07ad02f6058808b09d240f43a591b1259616442358f41217a07143e9932d07ea47dc1f38bf725b902c600f82710116267c2b680b10d361a12058c01f04e202442d7808b133e15b47a084230d2216fc29b91490a02491c3ef85e10d0645dcaed408b803e022c1388557016209fc09140b1803e022c342869f0aad022e058807b003e022c34f869b085e1122058c07b0b1647ca055c0bf02d1029e274846b217a029a045c01f01160d64055869508c902ae00f808b06b201ec00f834d04d6162c351805301223f5c34995b30d01022e03d858b09d2007c8d880b113ea022c230864d0bb60f5409480c9017a151c05580cb039a23c4473904f20b102f600f808b0179032600f808b08c2067434a8546814f45b424487e0811701ec8d880b113ea11ac00f808b019205440ce86430a9e19ac76c86390f060cd41e080a682a3022c03d91b1016227d42c5801f001e05442dc866b019644dc6e281670a15032e2c589d1003a003c8d8807b038a) (q (ReplayFast.packedGroup 6 0xbc68c405580b610bc004868b00a9016e02d804f00121a4c68c846f00e1016e02d804f0d161a7c3438d1d0b2644e203dc4a901be25da038c05b00121a5424385931a35016e027805b027a050202dc07100f61a2c02c8497007a016a03dc071009e050413c84970002002403d8d0d214e22144468fd921c2494c65f946d1bf6344c91a8cee80f70a14027814104f2125c03987ed1ff2429c000812880e3013c0a08001001234643bc8d0e809f0204034807b00b200142368001009e02c40389137085e51b428884510c8a18c442a8b792b9a2ec40ac8b60816301ec076808100d20164002846d000200245c08b831a1a0b5cb17868f0ae204bc4a3407180e21a6c5be407180f6016401e8497016201c2060d17b040d02c6027807b00b20204034800508da15d434d8b7e80e303f410380710fd644648e8404f80f6016401e84970002016c027869b065d013e24b807b00b200f402d8005000244dca36856301622ddc5bd8d0104e632eca0c813709ca138c270804f0fde1fb415594a903ae1f647fc85b70b764a0c99b850f0d560a6438740b1800201ec02c8005226e167c366946528da125c01e805b001218946748cb909524c2c027828f0fde52a40eb87d92506193c15c8acd0f8a2aa2040c09300f7000400480810d2601ec2ce824f095603040ec863721ba1f9c05895210846114c35d85ce8163020403d859d049e03040ec80fd0b2a125c058844f08da0004255829728ea15bc37d89312c5e289a060c08100cb000403284aa816301ec2368001095600243498e63085e51b401982970b0616bc0ab930a81030024047800119ee2dc45b9827908f601a401e81850aea1a3c25184a12c5e30a4883910301fa11440aa80811642519414795908103002407f405b8002002468686251a09013e01e8001199a1894665403d801209ac1428cd08047023c0b1400180460a1400f8131000a0004217803c8003007c098800508d64ef400f809300460004027868b1a39013e34f8022800300f49f6801f0262001423584870ac648c4000803d0046007c098800528da013c65c83d9261604bc892404f80b6008a000c03d0046007c09880051a1233cca0c83f30fde1f9c3f587d9223251b4068804f26b622bc1038439000206040608cd4807b008c00f8131000a02042c6869b007902060408053003e04c489c80048103020400f81312832001405880530af21fb44118ff90846042401e869b0045042600f8131026e001423587770206081ca4b872b0f9e1f241e78329035a1c2c0aa86b1023e1572040c081004603ce34d8d02807b00f40114081803e024c00f8131000a161c235960d0162007c09880050e2a19140348081010613a42c3802308d6121c07680f30a4a0fd49c682ef05f62df412c91c081e71c5431a806909d2161c235811900e21fbc85080f3260a433c0848679040504260068413025903ce034858708d613a485e801f00fe06040a580f307ee42b459140f38b0e49fc1ce82008103007c09880050b0e548442b8093010a0b9c040835a81a3008c34f8cc28163008c345802f8d363452011c009004600bc68c86951a3500be00480231a3200bc02ac6911a2500be00f8131133e0012011c01f02620014011899f0012007c09880051a3601542c38d05027a00ba02ac023003e04c489b8004805f0b5c1d9933080470024689869300d22e0400f8131000a008c0178055271a45b44438081803e040c8d5814a80ab007c09880050012344c3498d050af2221c0818800805f0024689801f026200142c688868047002400f8131000a344c2119617110d0026058800919a603cc02c800500aa396a004c0f3001203440494009810203cc02c8005026a008c017814100aa099400481091a1d0026a0a87ef0fb21f9c7f1800925321a4468540d1810203cc02c8005026a008c0178141051603442c6814f040e13941328260829f0604b1a8164826b04d4011c02301e60164002802f1982020465c87d7282a1fbc3f587d9223211c47f1413581e601640028081005e050409b94150fda3fe42bc91e10bb2125c8c3850e8213137c130408181e601640028055005e02040798059000a00bc02a80230b261d2c517810923c217641058db6821301e43488cc081e7042413682790016339c01680f304da0d24136800b0d2a339a094c08f0955042613682790046429456f4023804602c4061827916e600145b88ce706e20162061c055004502c6017800a804704a401781290162008c3a680c31e82163400f8131026a078c0a081091a2a334c12a84230476091c2bc85b50cbe180c32085f715050426061801f026204d40a081370211008e09480c3003e04c409a80232aca00bc67190351989030e0948023005e030c66f869119c5030e094802f01621d340618e5b19a5030e09a8129005e050413e80c3029e01cc3f3808f00b240d46878d150c4a091c24b85b507fa197c211863525de33c20a7c13704c504d6094802303c604d402c80c3005e053c68a8ce316ea087c017827d170e11bc2c98df5227203f41038cd300e61fbc3f3882f10de108c9648cf10b6a27dcad8873d1a1d053e06181290162164c237874b145e01a40a78cd908a247dc07e84eb09da40d45b58e42829f112c293852302324b7481a8b6a816302c409440c38252030c0178686826b09b4094c00b0386) (ReplayFast.packedGroup 6 0x24a476d84310dca1294245800f027a14d4256801500431a6c248401588da18fc4e884510122412c475400f812a3b6c2da946d21ee3a24897959b0fde132414994a90921000e007855500060ba409e80950862488c14990350991003e001856509be0dbc04a4009812a025c0048015226e003c02e8095085e44dc207946d0d9a00844948032804302542ca846d0942128ca32851108a2191c32286c100423a241b5828f0d1e01ec06940218d4a08ac365400f812a002400a9137085e003c06183fe802b002404a8049000210c4a908021012e24a4a328045002a3b6c03086a100d6007400780fd0036148428e8999012641fc0c640498092011403580b080930114035802108fa135c07e8114808b025402880491db600840228055000102c6018891a80ab025c11f91130fbe45dc86e86811d261242028c021012a002404b80550122014202ac47d095a12a422e85e502fa025423684410ae2204c2f6857512520154000405180a20002024c0450042025402485950b263ecc058892900020084064803124ea15ec34c8674819311cc34c868081630254004809700ba164c2ca846d0942128ca3283f50a36144422886470c8a1b04058868f045607ec25480df132d02c604a800908da025c17782f902360fbc058405d8b2a11b407689292ad61a3c17e82ef01dd01260228021012e002404a846d090e10c41fa83f900920324225864525fa148c9d8919f00ba03ac18486ef2701017600480c90c8a011404a846d090e0fd42258523233e025c97e93b10c8e10c400083f9004203c4079821500ba0344b028fcd060252e2068c0d108e503ce04a800908da121c218800107f20fd404b874f03aa1db443e93ab03a607e410080ff1d2603cc2f340ff8a521a0413b84d681e7027c1f9803126f103c68cf89951b8a50bc04d874f092a0a444fc40c9812a00242368487086200841fc804907ea01145a38cd908a213ac276936504aa032436c85dd0e1616ac17a82f301522d6a064c0970012008437c809508da121c1fa80c927621db2064c095001211b424383f50a56467c2d380fd13a501160108095001211b404b863f168e114427584ed008a10c4000805101920fe409c40c9812a0024236863f19b24c9432f91050a32145407e91e104aa0d3a028c021012e11f474984ac808b11b431f84512a4227441cd851107f9008604a80090846011401092391b9600ca010c09508460024022846d181e025c00a841b0afe0084019404580a2011404a842322e2171c01393c5001254842368dc110aa046c353869902f9014604a8045004e4f142118051018714740c7409380d6025c2bd80dd0d3a1ae40ac405180124d7404a4045812a108c04b800908da0144022841d00b617cc0078db0808b00340228401236e1d842f9841880b7370420d841d0afe17cc42a4051812a002472e80970846548434b846d07fa0ffc338800d0836107452085f3233e024c04a859529f24dbc4484009812e002402d8095202e024a004c05b012e014400484d1019211da004c0090d220144000805b012e0154028800124f6014402d80ed0002038c0048097025e0254a3683b909a610bc00080c32c360ff400884970ffa1b4430985291b5e051c6fa902112a211ca061c5cb01e5014604a8431001213f402580510129002602d8097012a002429f8555202e24a4218866d28ca12a42b8812f164e147450b405b812a03c434880c300b6025407f83b928da11f207fcbb30129030e02d80950b2a048c04a859508fa10bc3458681056e09a4061852901c202d2079c68b0d01016e07f80f300b6025c2f18601080e02542ca9507000224a476d946527ea2ca459784c7098a266ca108b3a81ff016c07980950862541c000405b812a025c02d84ad28da0a4c13e80912b66000202dc05b019103ce04a80f181220022068c0971d260372064ce930001025e04a80f100a5025604b8094818326cc30489b4816317244508fcc8103024428240718d0616fc99d849880cb1b5c385405b8122025a02cc3430a6d015623e84ad01f61102027c68b0d0900f62179230805f007c279857b133e1102001c0090d16000a011c40305260f344cf8078800714d4001802324020002011c053004612cc26982890125008e00480530d2212b2001c009069a09ac000806f0fd6421c3f787d902ea3f8c2488003003e457c33a40099bfe14fc02985550002002429a853680131554297859502463a4c33640018002019400080090d26013c34f82970b26032400080090d26013c89b833e800300f499c802300020154665804f005e32e4a3680f2805f013c017869b2952016c6814001807a000402c959b1999016601e912f0fde0154027800100b201c465d946d0da501c6000804f005e1a6ca548d0b00b716d421783fc80b300f4acd4055804600f400080091a1a566c6824023809e00240118055007a04bc03987ed1046016400091351a210166097803d00e61fb4411819301da015401780012b560584277857101be07940d8815520b6527460b8147071224ea02ac04f007a023c02c812f00e61f9c7e380010012015468680c1010e37d41644055809e023c02c804f08de164c895803d025e01cc3f38fc7000201546fa869b1a16021c66f405580020304369404f801233ec0008414805f0004004827b009e002402d842f00aa)))) (q (q (ReplayFast.packedGroup 6 0x1b2a048c2290c3e24d2046d407045d020656b8ad90f462b4a03ec90d28a2286a03dc64506b901d603d831300e901ee4da865112f501d64b78651130d01c617a927880d7003c3c4871f1bb501a60348b430f2a2cfa034c78f0f422d02030c00308f6229202ec05d12d218444d9405f9eb6566c7a9405d8c06182c4b340598e5e1cb416440559f4239dc07d8f6280a703ec7b240518c06183c4db404986fe07c2022c5d90b960952019c1db058900ae25f8962805325ac26589648047000c00f8023006606049d384f5003a02340148021000203b402281ff01c2347c0158117237e054c1c38e67085e25ca022c003006600a4046800100da1fac24f80e122e500ce0018033011a0002019c0e1003e008c64182090066027c68f8073237e1fac7339119026651b4712842f07fa00e62da8a388067008c00f82091906489cabc4023803e008c019814d002a000409b8579003e012c07180ed1c4d00ce01192f70fd621c400e8e290041008e01180330053000c00e8021274e046401440338006007c011808d0002038c015815301da007401093a7030200cc01c898b03fe4a7201cc2bf05824e2c03940338006007427a8181090a108c21780cf19ca045c574838b070e00cc33385d91d0900ae001801d00424e9c014c1ff2b4d008e001808d003e08240a680ed01be250c0008423085e008c93d8f52804700048df823f057e0acc49c8941281a24f2010c00309ea02f40c084792586158419d858d21be524200ec00f0006007c010808d0056007401c8029030213d41528479017a0cec06781170876569c02880ed07060e1c1a58377004619e40b282a30cd214b424280450c0201244be896f12e225fc36a87a90ed20c3c18b88c712f60b04420960b12b60b6c0f1932907f901460718000808b003c00184f5003a19e40b28021090a023400f8181054a11e401c80bd0676033c08b843b01da569c1c38377004600a40008103248e0112027cf3912b501160228e8915c217240fa8049857e262a022ca3f154a066c4b94039801e000c27a803926fe121433c81648073000c0219433017100a60078003003a060427a8029019e045cad380210056023400f8153070e347c33c8165090a03b400080e112e500a60078003003a13d40c0847907750076001818108f2022400b95a7004200ac00f8153000611e4a4981810112005cad38377023200840148019001a0234081924709ea42fc9d3801f067a0e1c0769273003a00e4744941315c20cc4119800127e600ee07080008073000c010818108f24b0c24294930112005cad3837709a900760018181274e11e427a90bf29260cf493980210112005cad38387017a19141bb80410032003487c9247003a0594242867d0bf6504c74484d4803b000c0c08479011200fc87c90d30d664194a4980172b4e0e1c0108029011a040c00f8549227210bc0008705003a49d468f403392f2254c0cf89708057003c00184f5274e060423c858702024c3c961888f0cf21914a498235014d0086007800308f213d40c090bf274e007c01085750055008600f9247004202640258005031100bea3a802a8043000c00f84f50b820084b05802b80be0262010c003003e060486584f50b82420c06795a7022e008c01081650b4a1f2c94e815280470e2c90440218006003c00f84f5030219e4865401d81da080200dc08f000500560468002801f01a400140098226065c0d081a3034a2552001c00300a6003c004804b00b2000c04a84312c2e155c00a86010d3e0d8200ac00f001202540258059000610c4b0b8126801f0254001846b003e003c00a8441003610c4243858d0d4615ea00dc003003e00540078441000204f468f91be802b02549598001125200240018edb0dca129424486c9086211ac243858d001e03a401d81370ac6125c99887ed1ff2143c39588230fd644649ab84e5004a007c296801501be22bc2288a01036206ac04e82d50daa0f3c187836520b605541d8856102d6205c42182db03c62384172963b21be0e8200ac01d2096006a007c015012a003c21a8f410005005600a800f0006025409e801f28da43dc1ef867506b212c49294015812a003c09e8601000614b400a946d133e24a476d84970b6a4cc43f787ed1ff248ec01194a908c1005600186010d3e00ba007c0530007002404a80030932003c02c853700963a4c2df829f002a15b4027842308d251e49a8800d1cde2efa00ac05901c2025474985bf08460ebc2348601047a374488984a70fbe1f8c8bb8873171e155c08585050056557a007c0090006003c3428095002a000476d85b50bae1a6c2b6946d06a20eba00ac0090006126400a8e930b7d0056004800301c2003c342809508da126421186cd0ada00542828571025e49d403680290fd6106c8438871094e444c30a84d8802b15b404a842325161a642ab400f812a11b40048003093207ac31f80e50ada003c00a8001237e03f40978e9300d601d428285bf0066197a00ac009000602540f5807d007201c4040400f84ca09f488a83ae80070254001800f00020054072813d093e18fc04a846d0042099498991150cc21cac5f3812b00ea03642f340338616048a010c13d2b3646fc25640158a6a003c0008015012a134c24886cd0d3612b200ac0e1012a06cc00a84ad28da5464149401583660082007c0950012) (q (ReplayFast.packedGroup 6 0x94431940618c5a18a4112870304a1016e001842f2271015e3168629065a509a027c04f2502497c7ad404f809e0d02015c02b12c9014626684c714e900ae01589608063003c08240098006023c00440198a620372004c091014e3b6c000935d08460024018801900a203b4070802912c10146000946501da010e070896312d613144b240198006003c02180310012024400c935d084644dc76d800108de09545448b170abe009c1b6805b0b66017442a80e100ae01443ef945723cd017617d80c880b7000c9ae900501a219143e980bd0a2a3a7a021c00300860024048801926ba108c89b80a71db611bc132805b04aa4f2458b80271e2a0d2c02e822d04520e5a02ec00f04aa009c1e3836d1512157c58b93c9000201741cb82250446018433f848d0c8a2cd202ec00f092e078c3c581f303be2154070805100e9016e0218e89012244dc004935d0846010c02e822d0a7a029c76d805b000100c6021800901224d742119137014e3b6c000823300620174116853d014a016e02d80531a3e03ec9408f8a80bb0994afc8e8880a70a147b04031846602449ae8423226e029c76d800100a600c402d80a4806300c411f805e80a73b6c029405b8006003ca82836d00120064048846f135e128402d87d32a621454884405b804e010c00c805b0e9e41248be405b801e000c1b684a12a0a009c0218009003202442378a2f0f9221543b881df0fee50d41084053a2a20002027c0fb1ea5010e00c80c10006006431f8c09264a1d02004c003012200649ae8423226e50bc00483750e8a1ed44d28b63018208b4af84009814e024400c935d084644dca178edb000203b407080430dae2694027828f06da1b5c4d280650f6a1f0c04d942f07ee0a441ce874f07120844252822d233a01740388b59001213fc736404f841a3a2402740439db6024489b942f00a6242402d820d0085016e00780030032024489b80532c420ca43e7877105de1b6c484935d07ee125c76d80010846038407680a7285e1bbc2378265051e08448d7926b2a0208b442a86cb00ba122c04b8679046e2412029cedb012244dc1b6828f008709540694019812244dc76d800100323ed423389a9220a02d200cc0030122029c76d807b00860064604863f027e1be4076815e803301ec02180cf0032014c76d800101da07d405c40438006003c23793230122029c021842327aa016c4e893828033000c058807b012244dc0538edb08de003c00193232c0a1bc4423902104be3f3404482f905e24f240068019080a0314108820f07320a4409f919a818b000c0068405018a0a3c604863f027e12ba062c00f0dc23fbc86186892c5e410a058c07b012244dc05383ed05760e3c0588393229a27fc06180cf163a0d7c1068e888187000c21193d5236e4e8203dc003012201ec211913880f7003c00180c5260e024489b80a71db611bc06788c3018627fc58e807b1f9a0364744828f06bd036600789ff00f60fbc17782bb29e2009c1b6952b041a077c116941b10aa14f4a2b807c80f70ef41e0807b032903461148b1c819f02440538edb07fa51940768998818b4c1c04891371db6000407681f500a602e48b88bfe8173029c06e8091226e3b6c000842300ae1f7c3ee91771fb202e402885df070a43747b440b9a4863d92029c0a701ba024489b8edb00023ce411f91711cf2108c02940a59e720002048c003011e0294048851d017102460018edb01da0294053859f02a6053406280cf085e51b4b0d86cd0c620ff41478011001a519441480910c6618b4199933d0e021f0419185ef094a48dc3649018812351942cf80ed01223a2429c40cf9db6033c068825480eb038403a94f3012d034e74480ed000200ec02740d1890a45c2067cedb01da02940a980c50002033c2428400819f009c05ac28f1d12038402740a5817202d431f80a50b2616640538edb019e10bca3686cd051e3a24068863313be4cf419187c1075206ea068d46501a20246048832d0f7628c412840d18c7e3a2414780ed0505033e05280b50c7e029c24285991db6164c8b8828f1d1209544ef81bb28ae29b499e83230f820ea205ac003092e02942c985990f16029c76d80bd091612148b880ed03524eec25286e90db6033c16b80d104aa29b403c9457012e02d449f894d03d22522068cedb019e0b5c07691710c5218cc1478e890bde094419283a9037624ea067d1711db6033c3148633051e3a242f78251064a0ea40dd89e6819f03b4000825514da515c06740c18636000a028c0510181033e07089490c9e253a052c0a5017312141fe40a5801e000c23780a50d6e1b0c35f885501e90296001800f019e029c76d846f0036167c25180a5085e51b4318868f05de0bec1289562814b003c052947501861a3c16682cf05de0be41f78fcd05f60964a8280b881870bdc58b8b250185029600780a4819f000c604863f0a2212ba053c0a70b0e008a064c2ef04b20b8a061c6f30de214f42e48c5e81734e1414783a31bed029e00f8edb226e029c1b680ed0046003c00e801f22da49fc0ce814b0e9e512c1ce8e890401029e0078003014e108c23783f700464e3427482fd12ae42b403f855881633fbc31f83930cbd029e89c8002813b199c1f3807d0722172204bce751f2618947cf4095956e079c55e8abb15662ad42988bf28127003c2e2810d2aba) (ReplayFast.packedGroup 6 0x3e34001409596a6000a049d083000502460079214811f49cc001408d801e5202045c00f151902266048002810b4dfc0014083abee000a03fd219000501d6a2e800280df4a440014065a9ba000a030cdb50005017687c800280b74fb40014057801e42b202ad1cb000501460bf8002809f080c00140458112000a020c041000500fe01f8002808711ec0014037806e000a01ec181000500ee0b78002807305dc0014031810a000a015c479000500a623a8002804311bc00140118022005400080090b9651b400681930b6a0b5c0108ae51d6e04bc039823910fd008600180150012172c006819305ae51b4217846f1d2e008476683d90b0a04bc0d8881f22ee1fe2010c0150012172c006819305ae00e40004011800651b4217800d002a000400485b521ba1fac3f69087104600449f680212a42038c51c916f1d4a04bc75e4021897a45bc74d40118006005400090dd0fda208c00485b50d1651b4217800d08de038451c8eb9025e3a5c75e8ece801b00540008003011e002468f80110042003421180291cea08fc02580ed01c225cc8ba895e8053000c004800d0846518c0108d1f009611bc2ec80451e7200a452a8659090e48c414d80bc8053008400485d91e72012c022800d1a3e000c00485d508464e849bf946308de295432c8487017a15142a8848f148215fc2cf90f9146e1d2472184b712be458406682f514c21c2c07c85030dfe2732006c021001216d401585d91e72003468f806f240e00a43f5402b804200441d68e748043000c0088009085e51b42e58e2b00424fb48eb8e56804300242e5801128da38ac11c8d1f0b6a39ec7098e3c802300242da90dd0d161fbc00880211c5a52a471f40218006008421780111a3e4fb401595b31c4100ae0018021085e4fb400490dd0fd6421c3f785b5047252a47f28e3280430044010402983de3882010c0090b6a1a6c03c80e114710046a36801121ba1fac84380190d3603849d28e548033000c013946308464e8416882d280231a2c34d8e76801b39547f28d1f23a50026001800d011e002476d80ed0022125c1b683fd27aa09542428019004200a404d802b00a2130c53d40298006008c93f916d01060ce43a78c248043181401440198022125c1b6800d1db60292008c003011e3b6c076800d000200441b682551e7203844b04011800600c400880190b0e11bc27490bd011e3b6c076800d0012000401d802104aa00f417e82ef12ae5884021403d801e4754744828f02410086001800f094612842c3846f058e13a485e800d00123b6c013805d020e4b6c010930500fe060c05495008077000c00784a309420b1c27490bd0e2a08cc05280272a0a1fdc08391d525b60a4452481df197a4af2018c003002200642c3846f09d242f438a8edb001a0024000842326fe4f540098a3d25ba0954744828f1e72295200cc003001a002400c8dd127aa030c9e5920321f100660018011011e3b6c076800d0012000400c80310076022c72a403b8032000c00780e308de00ec02a812f010e05647898def1bea051c57e89511ec900ee89d823f0fbe023435186910ffe3dac78b91d11bea37ca018c00d00123d7c3488f5a80333a4c00c916f0fbe45dc071822f0b5a00c402a8eff0c7a09ac14e812f054d00c68b787e310e61f7c3ff80e3047e4fc46fe8fa91bea474470740199cda541c73840118006008c00c800d011e002476d80010022515c097813d1cd6541c728401180063b6c0008023003200340478009002200ec0188d1f047e017c7498e6c807715c40d38579068100460018edb0002008c00c808f01da00340048011004e45c41b68903090a519401d80e3135a26ac301804f00a900ee0188d1f047e038402f89a71cd900460018edb0002008c00c800d011e004479c80308033000c006800908de108c1888dd08023000c76d800101c6003412a808f01da004424280a512c90046001800d011e3b6c00080e304aa03b4052895e801b000c0048edb08de10bcb0d83fd001a016c0448011133e44ac74b93cb0ac63a7c9d086e70e021f0400c40319a3e01cc3f590871fca394c6f58e5080331bdc24b80010062199c13280e100de136c3f54011801e000c76d842f28da586c006846f00b6022404780ed00220ff4004803d15fa01d400c93cb0076146c4cc403b801e000c21783fd2c360034237805b011200f476d808f28da00440048afd00ea006425184a100ca03b4000806100ae00ec3338e8880af0b3c02b4065860e0192030c003085e0ff403a84a3094251b476d846f051e0a3424395e90a3a18c412491a480af003c001846f0b8a086c0498056807700ec1f690531b5e01c201dc79300c1006600786ef00ee509c196832905ea0bbc1788071236e336496e8e89051e00646d792f32186147404a401981da10ec80a803b12e225dc4bf89790f3e006203dd1b7133101d6001842f007a023c2cf9138807b00f4011406183ea25ca02dc003001e10bc004846f010a016c74b806102020ad45fa40618006003c237842f00b63a5c1fe806100ea01ec288955d00ad01ee0018061011e3b6c076842f07fa5194237805b1d2e0024a5b857280eb000c237842f00b63a5c1fe8009185e015a032c2f704a218ba030c0092406030a02dc003085e0ff4a36808f00123b6c74f802300b6167c0308c2f04624e84061960b05ea))) (q (ReplayFast.packedGroup 6 0xfd422680558b2e0c54032403d8006197c1f3803d06d9014600180012bd2172c377862707ce2fdc8ca40218006008400086ef2bd2172c1f394252446009c96e862705c500860048355005a002c028852d00060084517805f00aa197c1f3803d807a4b7202ac52d0016017c24b82810b6a17642e183f507f602949fa946500aa13b4a1d8119237e019c91980bb1b05019e4f78b9d17ca142404f8c2680ab128c517805525b5017e5178523284a085c27685d500ab0bbc385871080a3000c004800b005a30646c28be5196e09745ef400380061d2c004802d00a2514c1f68001003e00841aa80198032306c14080ca8043008401640518012002c3a5805100023f84a5b874b0012002c001805100023f84196802d00aa0d5402f80190115017e025801f144101563a58349027624ac0258521003e0192028c02d062a00861a4836300a9000e3a585130a36147c033805f0b720194010801b000602441f6865b00a2555c7f092ed06ad019606e834905023a4c02a94791691017e02f80670a26022428f87510e960194010801b000602441f686410cb601447f0944b05e60bc4196843b00d60174242946a80cf147c3a5801f0b0e02e41f68b89005a196c1408d8b13b9017e28980890a3e1d2c033805f296e556c00040678a26022428f874b00ca008400d800301220fb432d94b72ab60142032c7510e96144c28f851b005a0f548f082eb062a00046f3938f1305017e2c3831480ab032c60940518ea21d2c0008fef236a026c02880650a3e1484b02805f06c60154a5b807f041a247c10040558e9601448da8fef0136019428f960506c6148402f800100f60154157820080cb0004028807b0e9646d47f7809b0cc21d4439f806500ce0234038925500890236a5b808c80cf026c033408d988e01fe11280c280f7010401b932111960c7c061407180021d2c7f78661236a026c02880650c824c0c3a8804500d601c401685b9001a0334b02851b262a0abc4c180c520b6290c4e28e4880e34c541ab406b85ee21d40384065803600b40328357262a0bcc18f94b72b7e232c29e80a7182501463a591b51fde026c33087510002014400d802d05d601ac1ab8065a01e4824032801700fd01ae00d802d1b72051428f8521068e017c4f880bd1e720262028c74b236a3fbc04d800100d60144b02805f023a3ce403d852106c6026203dc74b0b7201ecad1835680f71d2c2dc920907c10146000874b1fde46d403593030e7e168c28f848514da01ecad18357201e443c904926300a2005c022407b83c216e2035c09b017a019e02f800d0b45017eb02800d06910006004800b00f61d2c03380010b2e02bc03587c88003002c02f804b000a362c6c18bc3206a2b540008a2480cf01ec2c4806680f7002c03d801f0117012c00283490d2a360a03dc05f00f6172c012840080f7017c03d85cb0c6501ee02f92230b960ff41f386290a3608a406082f5065601ea02fc05f001200b405885cb0c5608cc140813b2379021e02580b080cf1d2c3e492ff015e002c033806b8e2201ac5c883be80cf002c00f94870096019c0a580370151017e004808d0c32002c05a91f70e96287c223805f010e012c06485970e21017e3a5800b0bfe017c3e48b390f95017e17d82ff00161e24045805e816b002c0468621084a17fc06982ff0f0602d43c340d38016177c61785ff0f9a034c2e496050a3e362c49540d3805a0d241b18b49199204ec22f80d6811b186431086f30bbe1b1436386bf0c8217ac2f4951f0172197c8fb878104ca023425c802d01a60d2406c8b4881a717a432080b90c3247dc35f87810de6188436286c70bd6197ca8f8265011a00b425c85df0162034c5d080d98276035e8ed93d281a70d5428d836d0519023605c80210036000c66c808d07da12d428c960501ba03f427f803112550346310861b0801033e0048648819b1214b0240c9803e012a062c0910cb6083204cca5d0996295a025c04b0131030e02582588183012c12840bd80960952000c24d000102c62198000810f10b40004025804a0002036c6a1000100de01b800080c30444026405f8e7a4b2a029c2671c2500e601c840c807f00ec283403d80c2082a011c03f01ad006600f86a8802b00ec06d4013803e00f46414011800a351a006c0150001001e0038001003e0c72004c0150002002411f80188013002405e85d90b8e009c00680150002004401080230026017c2c380b909d202c431a90bd24f63d84610805321ba4b6c7e0812c80bf0034097806d017a008c009801100121764006801500021fac3f69087104645bc7ad80531d7a021cad58f651e2637d46f74023801202f42ec800d002a0004008819328ae004c011806d0fd6421c8b7805300bd02f600c80150002004479c4019801a005400094070179004e0088019002502f6851800c802300242e5946d001a005400085b5002204dc97b87ed1046038c75e8a39017a3b344cf85351d7d02f600a8001001216d4008800d01c628e497b87ed104604dc75e946d0d1602f406080931d9e267c76040c1802a000400485b5002200340718a3925ee1fb441181371d7a4a04a368ea5133e3a7205ec5350021000e05e800281731c5400140138026000a007c00f042502d60078221000502c600782c68153487400140a78842000a052d4ab0005026e0078afc812f) (q (ReplayFast.packedGroup 6 0x2f0c14a849f09ca027c4eb844325061434a1880b7017e00ca005c001191a347cacd40038012000400180130f16003c3af40038016006c00f84150002002c00d8003003e004c3958d371a9a04f49b5933080170024001804b0021000e0008023179a00240008025001a010c009878b0192002c0108003051e033c0138143002a020c00b803b0eb203dc37086e3005200b41f1804907ba023c051806e805b033c0168ab115ae2b1c3d884cf201a072c4bf402d819e00b43cc8ac301662a6a016c0cf152602cc553402993da00b44f481cf0f322772013c001004a002c00680c9019e000c14780130f1603f40138029287a017403040298f1600a401280fd0016033c1478013005a0e540178ad30f3a2aaa017c28f019e1e6c3d98ab0805b27b43cd89e4804f004c3c581bd037e06d424089dd13ca1e7c4f6400d801a01b400580118d3e0042012c001004700240264013802600b41928023003e01b400d81bd004a009c0608041044a013c6e140278002008c00d802d037a01b40098325004e030c03f8041009e0132013c0010046006c0138031009a0094067802f004600b40e281cf00721e4407e80150f16007c009835f092600fc0688bba8073008c016802f038a073c3c58017015900c62e98013004e189c200402f8f16008c00d8025005a07140e781bd00da004c19287cd0a8243a46c580c101860f0482a87910ba6013c36e82912641009600080230036102a011c78b005a27fc1f68013064a414c01180c107de0094391805d15f608cc34f8695252a033c017867d0c3e1884034402fa4423d9a016c009062a1e2c009802d18aa189c1fe8013065a1e2ca13402d918600243c580298002169400f859a804b0bfc17880c2802700043c58013004a007c00d859b0052230a00bc03b003e050c00b40298002009400d804d0016007c0148062802f005400b4029800200940e281bd00361e2c036804d0016024c0148265079200b41c6837b051e018408785d3235d00b6000802500360134005801f0f163e442cd8d8b00b228a2014c001004a071400d804d0016007c3c58f910b3600a40168d8b008e2792014c001004a07140de801b009a002c00f878b1f22166c0368013019e01845678ad1002a1e340408017a0421e043c2810f002e025a012c0090096008e00680050d3e1a54008800b1b05004e3c58023002606f401e4013804600c400981b500762bda009c00900060024011804b000205540028c8d0026347c21f40238012003c0008023019e002420a8d372b363532001c00f0096000c14280108047008c0048001003e1ef43c5804d00ee00743bf877d018e4b9a011c00100121e2c011801f0b4a156c000960b0f16012c017802501620ffa011c0010012013400080090f16008c2cd802880470004004800b019e000c02580430dde0ca402881c50392014c6c580fd07ba020c00a808f00de05b40518023021e582c24992710072089c11c8aac80a7002400580630002002c067800300960714194878b0dde024c029861d00c22eec33e93df02da01ba029c0cf0006012c0e283290f16277c147942717f1000e036800280a300043c581cf0b4100f619490528073296c3d38a5e805323641a9402180021ab435b875880330004026400f8002102a001c001000a33e4acd8c8c80030024000804b00050006004801f082a00040048003003e35347498d6b001e109402d8dc2801f007c0008062800701b4000800d002200145e195b700020034002802500222f0c3f78003183202c420093e50b6a52a456a40038002003434d80108003002400780010006012c1a440038016000434a80031b050006010800f00160354005801f001e0064a65800102921d5c01083e30e1a01f401c8029285100e622587068043000400c83e30016007c00794cb0eae4a5401080390b96509c333809d00530dec03a80fc8033006401c8019004200a400780010eae172425084a32bd21bbca1382ef234900e60008757252a003c0058cc9179659045774021800205243ab957f2bd1006601480010292003c0058757004255fca47865f05163ecc2da85c900320d22014c0010292007c007800b0eae2114863809b0f0e0e8c145909b05e24072010c001001e002c3ab94750b92035200cccc917962bbc79c8052801f002c0008757001e006400f892102923cf45098a9d0b2e32c4a1084ed0f9e00e43c440198032000c0008d1f178642940108ad48033000c0008aaf00322b52010c00b1b060a7431e9181107220ac2da85cb05624b22007c00107ca003c00c90a515a900660058d832c822f0a007c00107ca000a000c001000f064c004800380960012000c0090002003c0168003003e0062001c00b089a000600480030002199c1329307001e00b41f38007010e488a003c01f19ea2fa409d825d00e630e43f7812500e90006000800f0c46173430b80850012008400f8007174100860058ad51b06362c81a8bc2801f002401680210a5a000c01e922307ce41dc2e5800f183201e42cb813b05b2304c7d980e70a3a0152007c003007a488c1f385c30b9600b400580210a5a014402b844d0b2e3ecc5378055147a17dc014800e80af488c00183e70b96014405e8037004a015c1ff92dd051a198a028c2f7060e094c1d5403d8016014402f803d17e21a44625405f80420144016800b0a5a) (ReplayFast.packedGroup 3 0x120004005801f001a00146468d1f027a01cc3f59119001e000c0038d671905001e00080070015003e000800b003e001c0a640038002002c00f800d000a000c6418007803a0132001c00700060004005801f001a001468f8037191a04f403987e71f8e02543f790a90056011414a82c306322f4c5e783490a5a027c2728aa320de02841da80ab102e206c17688cd043a08641db87d5009a1ddc47b400d8192002e000840b000600d2003c0070016006c00580010816000c00f803480170004004800b19f232340078d1f225e1f9c7e380950fda3fe43f591190fde1f6409e8d4717a6006400e92e71906)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37883 : (runProg 6 (evenMask 217) (s37883,get4 s37883 0) p37883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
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
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h24 h36 h38 h44 h56 h70 h72 h74 h85 h98 h102 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s37883 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3415,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,Z5135,Z924,Z924⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z6438 u85 85),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2647,Z7383,Z2647,Z2647⟩⟩,⟨⟨(R u72 Z332 72),Z3727,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u24 (R u6 Z1109 6) 24),Z5397,(R u24 (R u6 Z1109 6) 24),(R u24 (R u6 Z1109 6) 24)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6747,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2856 u120 120),(R Z7492 u85 85),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z640 u5 5),Z4270,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1388 91),(R Z5710 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2342,Z6869,Z2342,Z2342⟩,⟨Z3089,(R Z7624 u85 85),Z3089,Z3089⟩⟩,⟨⟨Z765,(R Z4969 u36 36),Z765,Z765⟩,⟨Z1531,Z6018,Z1531,Z1531⟩,⟨(R u44 Z2452 44),Z7144,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3258,Z7813,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3471,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z959,Z5158,Z959,Z959⟩,⟨(R Z1817 u97 97),Z6586,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2683,Z7402,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z417 1),Z3830,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1164,Z5447,Z1164,Z1164⟩,⟨(R u98 Z2148 98),Z6784,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u56 (R u24 Z2875 24) 56),Z7536,(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩⟩,⟨⟨Z675,Z4546,Z675,Z675⟩,⟨(R u91 Z1423 91),Z5751,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2374,(R Z7055 u85 85),Z2374,Z2374⟩,⟨(R u121 Z3143 121),Z7709,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z789,Z5021,Z789,Z789⟩,⟨Z1548,Z6140,Z1548,Z1548⟩,⟨Z2485,Z7167,Z2485,Z2485⟩,⟨(R u56 Z3275 56),Z7844,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1013,Z5220,Z1013,Z1013⟩,⟨(R u37 Z1885 37),Z6618,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2732 101),(R Z7422 u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z524 27),Z3879,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5474,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u44 Z2226 44),Z6804,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2940 121),Z7559,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u6 Z691 6),Z4910,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R Z1494 u85 85),(R Z5787 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2404,Z7080,Z2404,Z2404⟩,⟨Z3193,Z7731,Z3193,Z3193⟩⟩,⟨⟨(R u72 Z814 72),Z5065,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u91 Z1586 91),Z6282,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2571,Z7311,Z2571,Z2571⟩,Z3302⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3619,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1066 u5 5),(R Z5353 u36 36),(R Z1066 u5 5),(R Z1066 u5 5)⟩,⟨(R u37 Z1971 37),Z6701,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7465,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4131,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1351,Z5591,Z1351,Z1351⟩,⟨(R u37 Z2281 37),Z6836,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2978 121),(R Z7601 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z734,Z4943,Z734,Z734⟩,⟨Z1511,Z5966,Z1511,Z1511⟩,⟨Z2434,(R Z7105 u85 85),Z2434,Z2434⟩,⟨Z3209,Z7791,Z3209,Z3209⟩⟩,⟨⟨(R Z878 u85 85),Z5093,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1642,Z6338,Z1642,Z1642⟩,⟨Z2597,Z7348,Z2597,Z2597⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3441,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z929,Z5139,Z929,Z929⟩,⟨(R Z1786 u36 36),Z6503,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u56 Z2652 56),Z7387,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z352,Z3745,Z352,Z352⟩,⟨(R u6 Z1114 6),Z5403,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u121 Z2093 121),Z6768,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2861 56),(R Z7497 u85 85),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z648,Z4302,Z648,Z648⟩,⟨(R u91 Z1392 91),Z5718,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2351 u38 38),Z6873,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3101 u108 108),(R Z7629 u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z772,Z4995,Z772,Z772⟩,⟨Z1535,Z6024,Z1535,Z1535⟩,⟨Z2464,Z7149,Z2464,Z2464⟩,⟨Z3263,Z7817,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z88,Z3489,Z88,Z88⟩,⟨(R u91 Z971 91),Z5176,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1850,Z6596,Z1850,Z1850⟩,⟨(R Z2694 u120 120),Z7407,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R Z455 u74 74),Z3854,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5456,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2175 44),Z6789,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2915 57),Z7541,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u6 Z679 6),(R Z4586 u36 36),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u91 Z1427 91),(R Z5763 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2380 u102 102),Z7062,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3155,Z7719,Z3155,Z3155⟩⟩,⟨⟨(R Z798 u8 8),Z5033,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1552,Z6154,Z1552,Z1552⟩,⟨(R u121 Z2519 121),Z7171,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u56 Z3279 56),Z7848,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨Z139,Z3574,Z139,Z139⟩,⟨Z1029,(R Z5276 u36 36),Z1029,Z1029⟩,⟨(R u101 Z1897 101),Z6622,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2748 u85 85),Z7440,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z546 91),Z3883,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5481,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2233 44),(R Z6810 u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2944 121),Z7563,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z713,Z4915,Z713,Z713⟩,⟨(R Z1499 u85 85),Z5799,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2414,Z7089,Z2414,Z2414⟩,⟨Z3197,Z7772,Z3197,Z3197⟩⟩,⟨⟨(R u72 Z820 72),Z5074,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u91 Z1596 91),(R Z6300 u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2578,Z7318,Z2578,Z2578⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3645,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 Z1097 24),Z5370,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u101 Z1985 101),Z6732,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2806,Z7476,Z2806,Z2806⟩⟩,⟨⟨Z608,Z4147,Z608,Z608⟩,⟨(R Z1357 u74 74),Z5601,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2304 101),Z6850,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2982 121),(R Z7606 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z749,Z4947,Z749,Z749⟩,⟨Z1515,Z5974,Z1515,Z1515⟩,⟨Z2438,Z7122,Z2438,Z2438⟩,⟨Z3232,Z7795,Z3232,Z3232⟩⟩,⟨⟨Z901,Z5099,Z901,Z901⟩,⟨(R Z1653 u88 88),Z6366,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2621,Z7362,Z2621,Z2621⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3447,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,Z5145,Z933,Z933⟩,⟨Z1799,Z6522,Z1799,Z1799⟩,⟨(R u56 Z2660 56),Z7391,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R u72 Z397 72),Z3752,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z5431,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u121 Z2106 121),Z6774,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 (R u24 Z2866 24) 56),Z7517,(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩⟩,⟨⟨Z666,(R Z4330 u36 36),Z666,Z666⟩,⟨(R u27 Z1397 27),Z5729,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2356,Z6877,Z2356,Z2356⟩,⟨(R u57 Z3110 57),Z7700,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z776,Z5005,Z776,Z776⟩,⟨Z1540,Z6108,Z1540,Z1540⟩,⟨Z2471,Z7159,Z2471,Z2471⟩,⟨Z3267,Z7836,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3498,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z980 91),Z5190,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 Z1857 98),Z6610,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2698 u120 120),(R Z7412 u85 85),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u10 Z475 10),Z3861,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u24 Z1202 24),Z5463,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2209,(R Z6793 u85 85),Z2209,Z2209⟩,⟨(R u121 Z2932 121),Z7545,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u10 Z683 10),Z4662,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1446,(R Z5771 u36 36),Z1446,Z1446⟩,⟨Z2388,Z7066,Z2388,Z2388⟩,⟨Z3178,Z7723,Z3178,Z3178⟩⟩,⟨⟨(R Z803 u8 8),Z5040,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1559 27),Z6234,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2532 121),Z7298,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3283,Z7852,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3598,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R Z1036 u88 88),Z5314,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z6662,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R u56 Z2766 56),Z7455,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u91 Z555 91),Z4074,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5492,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2242 44),(R Z6815 u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2950 57),(R Z7579 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z4920,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1503,Z5829,Z1503,Z1503⟩,⟨Z2421,Z7093,Z2421,Z2421⟩,⟨Z3201,Z7782,Z3201,Z3201⟩⟩,⟨⟨Z826,Z5082,Z826,Z826⟩,⟨(R u24 Z1614 24),Z6318,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2582,(R Z7326 u85 85),Z2582,Z2582⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3665,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u6 Z1101 6),(R Z5379 u36 36),(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨(R u101 Z1995 101),Z6737,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2843,Z7481,Z2843,Z2843⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4162,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1379 91),Z5636,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2313 101),Z6854,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7610 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z754,Z4955,Z754,Z754⟩,⟨Z1521,Z5998,Z1521,Z1521⟩,⟨(R u44 Z2442 44),Z7126,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3239,Z7805,Z3239,Z3239⟩⟩,⟨⟨(R Z909 u2 2),Z5115,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R Z1658 u88 88),Z6372,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2630,Z7367,Z2630,Z2630⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z938 27),(R Z5150 u36 36),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1812 u97 97),Z6570,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2676,Z7395,Z2676,Z2676⟩⟩,⟨⟨(R (R u72 (R Z405 u70 70) 72) u88 88),Z3757,(R (R u72 (R Z405 u70 70) 72) u88 88),(R (R u72 (R Z405 u70 70) 72) u88 88)⟩,⟨(R u24 Z1150 24),Z5436,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u44 Z2118 44),Z6778,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u56 Z2870 56),Z7531,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z671,Z4470,Z671,Z671⟩,⟨(R u27 Z1402 27),Z5735,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2365,Z6881,Z2365,Z2365⟩,⟨(R u121 Z3136 121),Z7704,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z781,(R Z5014 u36 36),Z781,Z781⟩,⟨Z1544,Z6136,Z1544,Z1544⟩,⟨Z2481,Z7163,Z2481,Z2481⟩,⟨Z3271,Z7840,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3521,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1001 24),Z5208,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1879 37),Z6614,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2708 37),(R Z7418 u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u10 (R Z483 u2 2) 10),Z3868,(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5470 u36 36),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R Z2220 u108 108),Z6800,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2936 121),Z7555,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z687,Z4905,Z687,Z687⟩,⟨Z1469,(R Z5778 u36 36),Z1469,Z1469⟩,⟨Z2392,Z7076,Z2392,Z2392⟩,⟨Z3184,Z7727,Z3184,Z3184⟩⟩,⟨⟨(R u72 Z808 72),Z5058,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u27 Z1572 27),Z6264,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2554,Z7304,Z2554,Z2554⟩,Z3294⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3614,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1040 u88 88),Z5319,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z1961 37),Z6692,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2786,Z7459,Z2786,Z2786⟩⟩,⟨⟨Z565,Z4094,Z565,Z565⟩,⟨(R u10 Z1324 10),Z5508,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6831,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2974 121),(R Z7586 u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z728,Z4930,Z728,Z728⟩,⟨Z1507,Z5854,Z1507,Z1507⟩,⟨Z2430,(R Z7099 u85 85),Z2430,Z2430⟩,⟨Z3205,Z7786,Z3205,Z3205⟩⟩,⟨⟨(R u1 Z840 1),Z5089,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u24 Z1626 24),Z6330,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R u98 Z2586 98),(R Z7330 u85 85),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3326⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z3689,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u6 Z1105 6),Z5387,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R u101 Z1999 101),Z6743,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2852,Z7485,Z2852,Z2852⟩⟩,⟨⟨Z621,Z4210,Z621,Z621⟩,⟨(R u91 Z1383 91),Z5661,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2322 101),Z6859,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u44 Z3066 44),(R Z7620 u85 85),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z759,Z4959,Z759,Z759⟩,⟨Z1527,Z6010,Z1527,Z1527⟩,⟨(R u44 Z2448 44),Z7140,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3246,Z7809,Z3246,Z3246⟩⟩,⟨⟨Z916,Z5125,Z916,Z916⟩,⟨(R u98 Z1754 98),Z6393,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2642,Z7373,Z2642,Z2642⟩,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3417,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z925,Z5136,Z925,Z925⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z6441 u85 85),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u56 Z2648 56),Z7384,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R u72 Z333 72),Z3729,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u24 Z1110 24),Z5398,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u72 Z2046 72),Z6764,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R Z2857 u120 120),(R Z7493 u85 85),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4274 u36 36),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1389 91),(R Z5714 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2345,Z6870,Z2345,Z2345⟩,⟨Z3096,(R Z7625 u85 85),Z3096,Z3096⟩⟩,⟨⟨Z768,Z4980,Z768,Z768⟩,⟨Z1532,Z6020,Z1532,Z1532⟩,⟨(R u44 Z2453 44),Z7146,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3259,Z7814,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3472,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z964 91),Z5165,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u98 Z1845 98),Z6588,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2687,Z7403,Z2687,Z2687⟩⟩,⟨⟨(R u65 Z443 65),Z3835,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1193,Z5452,Z1193,Z1193⟩,⟨(R u98 Z2160 98),Z6785,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u56 (R u24 Z2877 24) 56),Z7537,(R u56 (R u24 Z2877 24) 56),(R u56 (R u24 Z2877 24) 56)⟩⟩,⟨⟨(R u10 (R u6 Z676 6) 10),(R Z4558 u36 36),(R u10 (R u6 Z676 6) 10),(R u10 (R u6 Z676 6) 10)⟩,⟨(R u91 Z1424 91),Z5752,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2376 u102 102),Z7057,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3144 121),Z7710,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z790,Z5022,Z790,Z790⟩,⟨Z1549,Z6146,Z1549,Z1549⟩,⟨(R Z2486 u108 108),Z7168,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3276,Z7845,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3566,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1018,Z5221,Z1018,Z1018⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6619,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2734 101),Z7436,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z534,Z3880,Z534,Z534⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5478,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u44 Z2227 44),Z6805,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2941 121),Z7560,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z700,(R Z4911 u36 36),Z700,Z700⟩,⟨(R Z1495 u85 85),(R Z5788 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2405,Z7081,Z2405,Z2405⟩,⟨Z3194,Z7732,Z3194,Z3194⟩⟩,⟨⟨Z816,Z5066,Z816,Z816⟩,⟨(R u91 Z1590 91),Z6284,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u98 Z2573 98),Z7312,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3303⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3620,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1067 u5 5),Z5364,(R Z1067 u5 5),(R Z1067 u5 5)⟩,⟨(R u37 Z1972 37),Z6702,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7466,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u44 Z583 44),Z4134,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1354 u74 74),Z5596,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2284 37),Z6837,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2979 121),(R Z7602 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z739,Z4944,Z739,Z739⟩,⟨Z1512,Z5968,Z1512,Z1512⟩,⟨Z2435,(R Z7106 u85 85),Z2435,Z2435⟩,⟨Z3210,Z7792,Z3210,Z3210⟩⟩,⟨⟨Z883,Z5094,Z883,Z883⟩,⟨Z1644,Z6340,Z1644,Z1644⟩,⟨Z2600,Z7349,Z2600,Z2600⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3443,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z930,Z5140,Z930,Z930⟩,⟨(R Z1787 u36 36),Z6504,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 Z2654 56),Z7388,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R u72 Z384 72),Z3746,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1139,Z5405,Z1139,Z1139⟩,⟨(R u121 Z2096 121),Z6770,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 (R u24 Z2863 24) 56),(R Z7498 u85 85),(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩⟩,⟨⟨Z651,Z4314,Z651,Z651⟩,⟨(R u91 Z1393 91),Z5720,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2353 u38 38),Z6874,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3102 u108 108),(R Z7630 u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z773,(R Z5002 u36 36),Z773,Z773⟩,⟨Z1536,Z6026,Z1536,Z1536⟩,⟨Z2465,Z7150,Z2465,Z2465⟩,⟨Z3264,Z7833,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z973 91),Z5177,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1851,Z6606,Z1851,Z1851⟩,⟨(R Z2695 u120 120),Z7408,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u10 Z462 10),Z3858,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5457,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 Z2179 44),Z6790,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2929 57),Z7542,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u6 Z680 6),Z4594,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u91 Z1428 91),(R Z5765 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2381 u102 102),Z7063,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3158,Z7720,Z3158,Z3158⟩⟩,⟨⟨(R Z799 u8 8),Z5036,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1553,Z6156,Z1553,Z1553⟩,⟨(R u121 Z2523 121),Z7172,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3280,Z7849,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,⟨Z1030,Z5277,Z1030,Z1030⟩,⟨(R u101 Z1901 101),Z6624,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2753,Z7441,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z548 91),Z3885,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5485,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2235 44),(R Z6812 u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2945 121),Z7564,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4916,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1500,Z5801,Z1500,Z1500⟩,⟨Z2415,Z7090,Z2415,Z2415⟩,⟨Z3198,Z7773,Z3198,Z3198⟩⟩,⟨⟨(R u72 Z821 72),Z5077,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u91 Z1597 91),Z6308,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u98 Z2579 98),(R Z7321 u85 85),(R u98 Z2579 98),(R u98 Z2579 98)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3647,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 (R u6 Z1098 6) 24),(R Z5374 u36 36),(R u24 (R u6 Z1098 6) 24),(R u24 (R u6 Z1098 6) 24)⟩,⟨(R u101 Z1986 101),Z6733,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u56 Z2808 56),Z7477,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4150 u36 36),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1358 u74 74),Z5606,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2307 101),Z6851,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7607 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z750,Z4949,Z750,Z750⟩,⟨Z1516,(R Z5978 u85 85),Z1516,Z1516⟩,⟨Z2439,Z7123,Z2439,Z2439⟩,⟨Z3233,Z7796,Z3233,Z3233⟩⟩,⟨⟨(R Z904 u2 2),Z5100,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R Z1654 u88 88),Z6369,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2623,Z7364,Z2623,Z2623⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3449,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,Z5146,Z934,Z934⟩,⟨Z1800,Z6524,Z1800,Z1800⟩,⟨Z2662,Z7392,Z2662,Z2662⟩⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u88 88),Z3753,(R (R u72 (R Z400 u70 70) 72) u88 88),(R (R u72 (R Z400 u70 70) 72) u88 88)⟩,⟨(R (R Z1147 u70 70) u88 88),Z5432,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u121 Z2109 121),Z6775,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2867 56),Z7518,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z668,Z4342,Z668,Z668⟩,⟨(R u27 Z1398 27),Z5730,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2358,Z6878,Z2358,Z2358⟩,⟨(R u57 Z3112 57),Z7701,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z777,Z5006,Z777,Z777⟩,⟨Z1541,Z6110,Z1541,Z1541⟩,⟨Z2475,Z7160,Z2475,Z2475⟩,⟨Z3268,Z7837,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3512,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z989,Z5191,Z989,Z989⟩,⟨(R u98 Z1860 98),Z6611,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2699 u120 120),(R Z7414 u85 85),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u10 Z478 10),Z3862,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5465 u36 36),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2214,Z6795,Z2214,Z2214⟩,⟨(R u121 Z2933 121),Z7552,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z684 10),Z4666,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1447,(R Z5773 u36 36),Z1447,Z1447⟩,⟨Z2389,Z7067,Z2389,Z2389⟩,⟨Z3180,Z7724,Z3180,Z3180⟩⟩,⟨⟨Z804,Z5042,Z804,Z804⟩,⟨(R u27 Z1560 27),Z6258,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2537 u97 97),Z7299,(R Z2537 u97 97),(R Z2537 u97 97)⟩,(R u56 Z3284 56)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3602,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R Z1037 u88 88),Z5315,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1958,Z6665,Z1958,Z1958⟩,⟨Z2771,Z7456,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z557 91),Z4078,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5493,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z6816 u85 85),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2952 57),(R Z7580 u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4922,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1504,Z5850,Z1504,Z1504⟩,⟨Z2424,Z7094,Z2424,Z2424⟩,⟨Z3202,Z7783,Z3202,Z3202⟩⟩,⟨⟨Z830,Z5083,Z830,Z830⟩,⟨(R u24 Z1620 24),Z6319,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u98 Z2583 98),(R Z7327 u85 85),(R u98 Z2583 98),(R u98 Z2583 98)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),Z3666,(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38)⟩,⟨Z1102,(R Z5381 u36 36),Z1102,Z1102⟩,⟨(R u101 Z1996 101),Z6739,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2845,Z7482,Z2845,Z2845⟩⟩,⟨⟨(R Z616 u108 108),Z4178,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1380 91),Z5637,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2316 101),Z6855,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7611 u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z755,(R Z4956 u36 36),Z755,Z755⟩,⟨Z1524,Z6000,Z1524,Z1524⟩,⟨Z2444,Z7127,Z2444,Z2444⟩,⟨Z3240,Z7806,Z3240,Z3240⟩⟩,⟨⟨Z911,Z5116,Z911,Z911⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6386,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2632,Z7368,Z2632,Z2632⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3467,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z941 27),(R Z5152 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1813 u97 97),Z6572,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2677,Z7396,Z2677,Z2677⟩⟩,⟨⟨Z406,Z3763,Z406,Z406⟩,⟨(R u24 Z1151 24),Z5440,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u10 Z2124 10),Z6779,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u56 (R u24 Z2872 24) 56),Z7533,(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩⟩,⟨⟨(R u10 Z672 10),Z4502,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1403 27),Z5736,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2367,Z6882,Z2367,Z2367⟩,⟨(R u121 Z3137 121),Z7706,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z783,(R Z5016 u36 36),Z783,Z783⟩,⟨Z1545,Z6137,Z1545,Z1545⟩,⟨(R Z2482 u108 108),Z7164,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R u56 Z3272 56),Z7841,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1002 24),Z5209,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z1880 37),Z6615,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2710 37),(R Z7419 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z3873,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u24 Z1212 24),(R Z5471 u36 36),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2221 u108 108),Z6801,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2937 121),Z7556,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u10 (R u6 Z688 6) 10),Z4906,(R u10 (R u6 Z688 6) 10),(R u10 (R u6 Z688 6) 10)⟩,⟨Z1470,(R Z5780 u36 36),Z1470,Z1470⟩,⟨Z2400,Z7077,Z2400,Z2400⟩,⟨Z3186,Z7728,Z3186,Z3186⟩⟩,⟨⟨Z810,Z5061,Z810,Z810⟩,⟨(R u91 Z1580 91),Z6276,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2559,Z7305,Z2559,Z2559⟩,Z3296⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3615,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1041 u88 88),Z5320,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u37 Z1962 37),Z6693,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2788,Z7462,Z2788,Z2788⟩⟩,⟨⟨(R u10 Z566 10),Z4110,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1329,(R Z5550 u36 36),Z1329,Z1329⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6833,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2975 121),(R Z7587 u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z731,Z4937,Z731,Z731⟩,⟨Z1508,Z5872,Z1508,Z1508⟩,⟨Z2431,(R Z7101 u85 85),Z2431,Z2431⟩,⟨Z3206,Z7787,Z3206,Z3206⟩⟩,⟨⟨(R u1 Z842 1),Z5090,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1629,Z6332,Z1629,Z1629⟩,⟨(R u98 Z2587 98),Z7344,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3339⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z3690,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 Z1106 24),Z5390,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u101 Z2000 101),Z6744,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2853 u120 120),Z7486,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z628,(R Z4214 u36 36),Z628,Z628⟩,⟨(R u91 Z1384 91),(R Z5671 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2325,Z6860,Z2325,Z2325⟩,⟨(R u44 Z3069 44),(R Z7621 u85 85),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z760,Z4963,Z760,Z760⟩,⟨Z1528,Z6011,Z1528,Z1528⟩,⟨Z2449,Z7141,Z2449,Z2449⟩,⟨Z3247,Z7810,Z3247,Z3247⟩⟩,⟨⟨Z918,Z5127,Z918,Z918⟩,⟨(R u98 Z1758 98),(R Z6418 u85 85),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2644,Z7374,Z2644,Z2644⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3420,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z5137,Z926,Z926⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6501,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2649,Z7385,Z2649,Z2649⟩⟩,⟨⟨(R u72 Z334 72),Z3742,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u24 (R u6 Z1111 6) 24),Z5400,(R u24 (R u6 Z1111 6) 24),(R u24 (R u6 Z1111 6) 24)⟩,⟨(R u72 Z2055 72),Z6765,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2858,(R Z7495 u85 85),Z2858,Z2858⟩⟩,⟨⟨(R Z643 u5 5),Z4278,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1390 91),(R Z5716 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2348,Z6871,Z2348,Z2348⟩,⟨(R Z3099 u108 108),(R Z7627 u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z770,Z4984,Z770,Z770⟩,⟨Z1533,Z6021,Z1533,Z1533⟩,⟨(R u44 Z2454 44),Z7147,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3260,Z7815,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3475,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u91 Z967 91),Z5171,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 Z1847 98),Z6590,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2688,Z7405,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z447 65),Z3837,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1194,(R Z5454 u36 36),Z1194,Z1194⟩,⟨(R (R Z2166 u74 74) u108 108),Z6787,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u56 (R u24 Z2878 24) 56),Z7538,(R u56 (R u24 Z2878 24) 56),(R u56 (R u24 Z2878 24) 56)⟩⟩,⟨⟨(R u10 Z677 10),(R Z4570 u36 36),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1425 91),(R Z5760 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2377 u102 102),Z7059,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3149 121),Z7711,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z793,Z5026,Z793,Z793⟩,⟨Z1550,Z6150,Z1550,Z1550⟩,⟨(R Z2487 u108 108),Z7169,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3277,Z7846,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3570,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1019,Z5261,Z1019,Z1019⟩,⟨(R u101 Z1895 101),Z6620,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2738 101),Z7438,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3881,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5479,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2229 44),(R Z6807 u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2942 121),Z7561,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z701,Z4913,Z701,Z701⟩,⟨Z1496,Z5789,Z1496,Z1496⟩,⟨Z2409,Z7086,Z2409,Z2409⟩,⟨Z3195,Z7770,Z3195,Z3195⟩⟩,⟨⟨(R u72 Z817 72),Z5072,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u91 Z1591 91),Z6285,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2574,Z7315,Z2574,Z2574⟩,Z3306⟩⟩,⟨⟨⟨Z187,Z3642,Z187,Z187⟩,⟨Z1095,Z5365,Z1095,Z1095⟩,⟨(R u37 Z1973 37),Z6708,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2804 u102 102),Z7467,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u44 Z585 44),Z4142,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1355,Z5599,Z1355,Z1355⟩,⟨(R u37 Z2285 37),Z6838,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2980 121),(R Z7603 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z745,Z4945,Z745,Z745⟩,⟨Z1513,Z5970,Z1513,Z1513⟩,⟨(R u44 Z2436 44),Z7119,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3211,Z7793,Z3211,Z3211⟩⟩,⟨⟨Z892,Z5095,Z892,Z892⟩,⟨Z1648,Z6341,Z1648,Z1648⟩,⟨Z2604,Z7350,Z2604,Z2604⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3445,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z931,Z5141,Z931,Z931⟩,⟨(R Z1788 u36 36),Z6514,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2656,Z7389,Z2656,Z2656⟩⟩,⟨⟨(R u72 Z386 72),Z3749,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z5409,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u121 Z2100 121),Z6771,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 Z2864 56),(R Z7499 u85 85),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z660,Z4322,Z660,Z660⟩,⟨Z1394,Z5725,Z1394,Z1394⟩,⟨(R Z2354 u38 38),Z6875,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3103 u108 108),(R Z7631 u85 85),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z774,Z5003,Z774,Z774⟩,⟨Z1537,Z6028,Z1537,Z1537⟩,⟨Z2469,Z7151,Z2469,Z2469⟩,⟨Z3265,Z7834,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3493,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z977 91),Z5180,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1854,Z6608,Z1854,Z1854⟩,⟨(R Z2696 u120 120),Z7409,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u10 Z471 10),Z3859,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5461,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2188,Z6791,Z2188,Z2188⟩,⟨(R u121 Z2930 121),Z7543,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z681,Z4610,Z681,Z681⟩,⟨(R u91 Z1429 91),(R Z5767 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2382,Z7064,Z2382,Z2382⟩,⟨Z3172,Z7721,Z3172,Z3172⟩⟩,⟨⟨(R Z801 u8 8),Z5037,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1554 27),Z6158,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2525 121),Z7293,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u56 Z3281 56),Z7850,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨Z149,Z3589,Z149,Z149⟩,⟨Z1031,Z5282,Z1031,Z1031⟩,⟨(R u101 Z1902 101),Z6626,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2755 56),Z7443,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3886,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5486,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2236 44),(R Z6813 u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2947 57),Z7565,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4918,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1501,Z5820,Z1501,Z1501⟩,⟨Z2416,Z7091,Z2416,Z2416⟩,⟨Z3199,Z7774,Z3199,Z3199⟩⟩,⟨⟨Z822,(R Z5078 u36 36),Z822,Z822⟩,⟨(R u91 Z1598 91),Z6316,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2580,(R Z7323 u85 85),Z2580,Z2580⟩,Z3313⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),Z3651,(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R u24 Z1099 24),(R Z5376 u36 36),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u101 Z1987 101),Z6734,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u56 Z2811 56),Z7479,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4154,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u27 Z1377 27),(R Z5616 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2310 101),Z6852,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7608 u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z751,Z4952,Z751,Z751⟩,⟨Z1517,Z5986,Z1517,Z1517⟩,⟨(R u44 Z2440 44),Z7124,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3234,Z7803,Z3234,Z3234⟩⟩,⟨⟨(R Z906 u2 2),Z5101,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R Z1656 u88 88),Z6370,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2626,Z7365,Z2626,Z2626⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z935,Z5147,Z935,Z935⟩,⟨Z1808,Z6530,Z1808,Z1808⟩,⟨(R u56 Z2665 56),Z7393,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u88 88),Z3754,(R (R u72 (R Z402 u70 70) 72) u88 88),(R (R u72 (R Z402 u70 70) 72) u88 88)⟩,⟨Z1148,(R Z5433 u36 36),Z1148,Z1148⟩,⟨(R Z2112 u97 97),Z6776,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u56 (R u24 Z2868 24) 56),Z7519,(R u56 (R u24 Z2868 24) 56),(R u56 (R u24 Z2868 24) 56)⟩⟩,⟨⟨Z669,Z4358,Z669,Z669⟩,⟨(R u27 Z1400 27),Z5731,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2361,Z6879,Z2361,Z2361⟩,⟨(R u57 Z3118 57),Z7702,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z778,Z5010,Z778,Z778⟩,⟨Z1542,Z6112,Z1542,Z1542⟩,⟨Z2476,Z7161,Z2476,Z2476⟩,⟨(R u56 Z3269 56),Z7838,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3517,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z990 24),Z5192,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1863,Z6612,Z1863,Z1863⟩,⟨Z2700,(R Z7415 u85 85),Z2700,Z2700⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z3864,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u24 Z1206 24),(R Z5466 u36 36),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2217 u108 108),Z6797,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2934 121),Z7553,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u6 Z685 6),Z4722,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1455,(R Z5774 u36 36),Z1455,Z1455⟩,⟨Z2390,Z7073,Z2390,Z2390⟩,⟨Z3181,Z7725,Z3181,Z3181⟩⟩,⟨⟨(R u72 Z805 72),Z5044,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u27 Z1565 27),Z6260,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2541,Z7301,Z2541,Z2541⟩,Z3291⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3603,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R Z1038 u88 88),(R Z5317 u36 36),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1959 37),Z6681,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2778 u38 38),Z7457,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4082 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1307,Z5506,Z1307,Z1307⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6817 u85 85),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2953 57),(R Z7583 u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z724,Z4926,Z724,Z724⟩,⟨Z1505,Z5851,Z1505,Z1505⟩,⟨Z2427,(R Z7096 u85 85),Z2427,Z2427⟩,⟨Z3203,Z7784,Z3203,Z3203⟩⟩,⟨⟨(R u1 Z833 1),Z5085,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u24 Z1621 24),Z6320,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u98 Z2584 98),(R Z7328 u85 85),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3317⟩⟩,⟨⟨⟨Z300,Z3668,Z300,Z300⟩,⟨(R u6 Z1103 6),Z5382,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨(R u101 Z1997 101),Z6740,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2847,Z7483,Z2847,Z2847⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4182,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1381 91),Z5655,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2317 101),Z6857,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7618 u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z757,Z4957,Z757,Z757⟩,⟨Z1525,Z6008,Z1525,Z1525⟩,⟨(R u44 Z2446 44),Z7137,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3241,Z7807,Z3241,Z3241⟩⟩,⟨⟨Z913,(R Z5117 u36 36),Z913,Z913⟩,⟨(R u98 Z1752 98),Z6388,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2639,Z7371,Z2639,Z2639⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3469,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z944 27),(R Z5154 u36 36),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R Z1814 u97 97),Z6582,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2681,Z7397,Z2681,Z2681⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3816,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u24 Z1152 24),Z5441,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u44 Z2129 44),(R Z6780 u85 85),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u56 Z2873 56),Z7534,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u6 Z673 6),Z4526,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u91 Z1421 91),Z5737,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2368,Z6883,Z2368,Z2368⟩,⟨(R u121 Z3138 121),Z7707,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z784,(R Z5018 u36 36),Z784,Z784⟩,⟨Z1546,Z6138,Z1546,Z1546⟩,⟨(R Z2483 u108 108),Z7165,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨(R u56 Z3273 56),Z7842,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3550,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1005,Z5211,Z1005,Z1005⟩,⟨(R u37 Z1882 37),Z6616,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 Z2716 37),(R Z7420 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z3874,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z5472 u36 36),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2222,Z6802,Z2222,Z2222⟩,⟨(R u121 Z2938 121),Z7557,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 (R u6 Z689 6) 10),Z4907,(R u10 (R u6 Z689 6) 10),(R u10 (R u6 Z689 6) 10)⟩,⟨Z1476,(R Z5782 u36 36),Z1476,Z1476⟩,⟨Z2401,Z7078,Z2401,Z2401⟩,⟨Z3187,Z7729,Z3187,Z3187⟩⟩,⟨⟨(R u72 Z811 72),Z5062,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u91 Z1584 91),Z6278,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2568,(R Z7307 u85 85),Z2568,Z2568⟩,Z3297⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3616,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1063 u5 5),Z5324,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u37 Z1969 37),Z6696,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2797,Z7463,Z2797,Z2797⟩⟩,⟨⟨(R u10 Z576 10),Z4114,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1344,Z5559,Z1344,Z1344⟩,⟨Z2276,Z6834,Z2276,Z2276⟩,⟨(R u121 Z2976 121),(R Z7597 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z732,Z4938,Z732,Z732⟩,⟨Z1509,Z5958,Z1509,Z1509⟩,⟨Z2432,(R Z7102 u85 85),Z2432,Z2432⟩,⟨Z3207,Z7788,Z3207,Z3207⟩⟩,⟨⟨(R u65 Z859 65),Z5091,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1635,Z6334,Z1635,Z1635⟩,⟨Z2589,Z7345,Z2589,Z2589⟩,Z3351⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z3691,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u24 (R u6 Z1107 6) 24),Z5392,(R u24 (R u6 Z1107 6) 24),(R u24 (R u6 Z1107 6) 24)⟩,⟨Z2011,Z6745,Z2011,Z2011⟩,⟨(R Z2854 u120 120),Z7487,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z634,Z4254,Z634,Z634⟩,⟨(R u91 Z1385 91),Z5691,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2329,Z6861,Z2329,Z2329⟩,⟨(R u44 Z3072 44),(R Z7622 u85 85),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z761,Z4964,Z761,Z761⟩,⟨Z1529,Z6014,Z1529,Z1529⟩,⟨Z2450,Z7142,Z2450,Z2450⟩,⟨Z3251,Z7811,Z3251,Z3251⟩⟩,⟨⟨Z920,Z5130,Z920,Z920⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z6420 u85 85),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2645,Z7375,Z2645,Z2645⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3425,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z927,(R Z5138 u36 36),Z927,Z927⟩,⟨Z1765,Z6502,Z1765,Z1765⟩,⟨Z2651,Z7386,Z2651,Z2651⟩⟩,⟨⟨(R u72 Z335 72),Z3743,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u6 Z1112 6),Z5402,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R (R Z2058 u102 102) u120 120),(R Z6766 u85 85),(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,⟨(R u56 Z2860 56),(R Z7496 u85 85),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z647,Z4286,Z647,Z647⟩,⟨(R u91 Z1391 91),Z5717,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2350 u38 38),Z6872,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3100,(R Z7628 u85 85),Z3100,Z3100⟩⟩,⟨⟨Z771,Z4985,Z771,Z771⟩,⟨Z1534,Z6022,Z1534,Z1534⟩,⟨Z2463,Z7148,Z2463,Z2463⟩,⟨Z3262,Z7816,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3488,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u91 Z970 91),Z5175,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u98 Z1848 98),Z6592,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2693,Z7406,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z450 65),Z3841,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5455,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2170,Z6788,Z2170,Z2170⟩,⟨(R u56 (R u24 Z2879 24) 56),Z7540,(R u56 (R u24 Z2879 24) 56),(R u56 (R u24 Z2879 24) 56)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4578 u36 36),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1426 91),(R Z5761 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2379 u102 102),Z7060,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3150 121),Z7718,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z796,Z5029,Z796,Z796⟩,⟨Z1551,Z6152,Z1551,Z1551⟩,⟨(R u121 Z2516 121),Z7170,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u56 Z3278 56),Z7847,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,(R Z5269 u36 36),Z1025,Z1025⟩,⟨(R u101 Z1896 101),Z6621,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2740 101),Z7439,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3882,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5480,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2230 44),(R Z6809 u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2943 121),Z7562,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z707,Z4914,Z707,Z707⟩,⟨(R Z1498 u85 85),Z5793,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2411,Z7087,Z2411,Z2411⟩,⟨Z3196,Z7771,Z3196,Z3196⟩⟩,⟨⟨(R u72 Z818 72),Z5073,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u91 Z1592 91),Z6294,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u98 Z2577 98),Z7316,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3309⟩⟩,⟨⟨⟨Z191,Z3644,Z191,Z191⟩,⟨(R u24 Z1096 24),Z5366,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u37 Z1974 37),Z6712,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7475,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z596,Z4146,Z596,Z596⟩,⟨(R Z1356 u74 74),Z5600,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2291 37),Z6848,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2981 121),(R Z7604 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z748,Z4946,Z748,Z748⟩,⟨Z1514,Z5972,Z1514,Z1514⟩,⟨Z2437,Z7120,Z2437,Z2437⟩,⟨Z3219,Z7794,Z3219,Z3219⟩⟩,⟨⟨Z898,Z5096,Z898,Z898⟩,⟨Z1651,(R Z6350 u85 85),Z1651,Z1651⟩,⟨Z2607,Z7352,Z2607,Z2607⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3446,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z932,Z5142,Z932,Z932⟩,⟨Z1791,Z6516,Z1791,Z1791⟩,⟨(R u56 Z2658 56),Z7390,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u72 Z388 72),Z3750,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),(R Z5421 u36 36),(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u121 Z2102 121),Z6773,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2865 56),Z7514,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z665,Z4326,Z665,Z665⟩,⟨(R u27 Z1395 27),Z5727,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2355 u38 38),Z6876,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3106 57),Z7697,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z775,Z5004,Z775,Z775⟩,⟨Z1539,Z6106,Z1539,Z1539⟩,⟨Z2470,Z7158,Z2470,Z2470⟩,⟨(R u56 Z3266 56),Z7835,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z979 91),Z5184,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u98 Z1856 98),Z6609,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2697,Z7410,Z2697,Z2697⟩⟩,⟨⟨(R u10 Z472 10),Z3860,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1199 u88 88),Z5462,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2207,Z6792,Z2207,Z2207⟩,⟨(R u121 Z2931 121),Z7544,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 (R u6 Z682 6) 10),Z4614,(R u10 (R u6 Z682 6) 10),(R u10 (R u6 Z682 6) 10)⟩,⟨(R u91 Z1430 91),(R Z5769 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2385,Z7065,Z2385,Z2385⟩,⟨Z3174,Z7722,Z3174,Z3174⟩⟩,⟨⟨(R Z802 u8 8),Z5039,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1558 27),Z6166,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2529 121),(R Z7294 u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u56 Z3282 56),Z7851,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3596,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1035,Z5289,Z1035,Z1035⟩,⟨(R u101 Z1903 101),Z6658,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2764 56),Z7453,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u91 Z554 91),Z4054,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5491,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2239 44),(R Z6814 u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2948 57),Z7566,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z721 u70 70),Z4919,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1502,Z5822,Z1502,Z1502⟩,⟨Z2420,Z7092,Z2420,Z2420⟩,⟨Z3200,Z7775,Z3200,Z3200⟩⟩,⟨⟨(R u72 Z823 72),Z5080,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1606,Z6317,Z1606,Z1606⟩,⟨(R u98 Z2581 98),(R Z7324 u85 85),(R u98 Z2581 98),(R u98 Z2581 98)⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),Z3661,(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨Z1100,(R Z5377 u36 36),Z1100,Z1100⟩,⟨(R u101 Z1988 101),(R Z6735 u85 85),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u56 Z2813 56),Z7480,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4158,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1378 91),Z5635,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2311 101),Z6853,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7609 u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z752,Z4953,Z752,Z752⟩,⟨Z1518,Z5994,Z1518,Z1518⟩,⟨(R u44 Z2441 44),Z7125,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3236,Z7804,Z3236,Z3236⟩⟩,⟨⟨(R Z908 u2 2),Z5104,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R Z1657 u88 88),Z6371,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2627,Z7366,Z2627,Z2627⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,(R Z5149 u36 36),Z936,Z936⟩,⟨Z1811,Z6532,Z1811,Z1811⟩,⟨Z2675,Z7394,Z2675,Z2675⟩⟩,⟨⟨(R (R u72 (R Z403 u70 70) 72) u88 88),Z3756,(R (R u72 (R Z403 u70 70) 72) u88 88),(R (R u72 (R Z403 u70 70) 72) u88 88)⟩,⟨(R u24 Z1149 24),Z5435,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2117,Z6777,Z2117,Z2117⟩,⟨(R u56 (R u24 Z2869 24) 56),Z7521,(R u56 (R u24 Z2869 24) 56),(R u56 (R u24 Z2869 24) 56)⟩⟩,⟨⟨Z670,Z4366,Z670,Z670⟩,⟨(R u27 Z1401 27),Z5733,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2362,Z6880,Z2362,Z2362⟩,⟨(R u121 Z3132 121),Z7703,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z780,(R Z5013 u36 36),Z780,Z780⟩,⟨Z1543,Z6134,Z1543,Z1543⟩,⟨Z2477,Z7162,Z2477,Z2477⟩,⟨Z3270,Z7839,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3519,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z996 24),(R Z5198 u36 36),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1869 u108 108),Z6613,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u37 Z2706 37),(R Z7417 u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z3866,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5467 u36 36),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R Z2219 u108 108),Z6798,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2935 121),Z7554,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u6 Z686 6),Z4904,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1461,(R Z5776 u36 36),Z1461,Z1461⟩,⟨Z2391,Z7074,Z2391,Z2391⟩,⟨Z3182,Z7726,Z3182,Z3182⟩⟩,⟨⟨Z806,Z5048,Z806,Z806⟩,⟨(R u27 Z1566 27),Z6262,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2548,Z7303,Z2548,Z2548⟩,Z3293⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3613,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1039,Z5318,Z1039,Z1039⟩,⟨(R u37 Z1960 37),Z6682,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2784,Z7458,Z2784,Z2784⟩⟩,⟨⟨Z560,Z4086,Z560,Z560⟩,⟨(R u10 Z1321 10),Z5507,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u44 Z2246 44),Z6830,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2973 121),(R Z7585 u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z726,(R Z4927 u36 36),Z726,Z726⟩,⟨Z1506,Z5852,Z1506,Z1506⟩,⟨Z2429,(R Z7098 u85 85),Z2429,Z2429⟩,⟨Z3204,Z7785,Z3204,Z3204⟩⟩,⟨⟨(R u1 Z836 1),Z5088,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u24 Z1623 24),Z6326,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2585,(R Z7329 u85 85),Z2585,Z2585⟩,Z3321⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z3670,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1104,Z5383,Z1104,Z1104⟩,⟨(R u101 Z1998 101),Z6742,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2850,Z7484,Z2850,Z2850⟩⟩,⟨⟨Z618,Z4187,Z618,Z618⟩,⟨(R u91 Z1382 91),Z5656,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2320 101),Z6858,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3052,(R Z7619 u85 85),Z3052,Z3052⟩⟩,⟨⟨Z758,Z4958,Z758,Z758⟩,⟨Z1526,Z6009,Z1526,Z1526⟩,⟨(R u44 Z2447 44),Z7139,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3245,Z7808,Z3245,Z3245⟩⟩,⟨⟨Z914,Z5124,Z914,Z914⟩,⟨(R u98 Z1753 98),Z6390,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2641,Z7372,Z2641,Z2641⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3470,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z945 27),(R Z5156 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1815 u97 97),Z6584,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2682,(R Z7398 u85 85),Z2682,Z2682⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3823,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u24 Z1158 24),Z5443,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6782,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u56 (R u24 Z2874 24) 56),Z7535,(R u56 (R u24 Z2874 24) 56),(R u56 (R u24 Z2874 24) 56)⟩⟩,⟨⟨Z674,Z4542,Z674,Z674⟩,⟨(R u91 Z1422 91),Z5750,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2371,Z7053,Z2371,Z2371⟩,⟨(R u121 Z3142 121),Z7708,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z787,(R Z5020 u36 36),Z787,Z787⟩,⟨Z1547,Z6139,Z1547,Z1547⟩,⟨(R Z2484 u108 108),Z7166,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3274,Z7843,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3563,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1008 24),(R Z5212 u36 36),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u37 Z1883 37),Z6617,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2729 101),(R Z7421 u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3875,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5473,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u44 Z2224 44),Z6803,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2939 121),Z7558,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4908,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1483,(R Z5786 u36 36),Z1483,Z1483⟩,⟨Z2403,Z7079,Z2403,Z2403⟩,⟨Z3192,Z7730,Z3192,Z3192⟩⟩,⟨⟨(R u72 Z812 72),(R Z5063 u36 36),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u91 Z1585 91),Z6280,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u98 Z2570 98),Z7309,(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3300⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3618,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1065 u5 5),Z5325,(R Z1065 u5 5),(R Z1065 u5 5)⟩,⟨(R u37 Z1970 37),Z6700,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7464,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4130,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1346,Z5587,Z1346,Z1346⟩,⟨(R u37 Z2278 37),Z6835,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2977 121),(R Z7599 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z733,(R Z4942 u36 36),Z733,Z733⟩,⟨Z1510,Z5960,Z1510,Z1510⟩,⟨Z2433,(R Z7104 u85 85),Z2433,Z2433⟩,⟨Z3208,Z7789,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z866 65),(R Z5092 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1636,Z6336,Z1636,Z1636⟩,⟨Z2594,Z7347,Z2594,Z2594⟩,Z3352⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3696,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u24 Z1108 24),Z5394,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u56 Z2019 56),Z6746,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R Z2855 u120 120),Z7488,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z639 u5 5),Z4258,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1387 91),(R Z5709 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2341,Z6862,Z2341,Z2341⟩,⟨Z3074,(R Z7623 u85 85),Z3074,Z3074⟩⟩,⟨⟨Z764,Z4965,Z764,Z764⟩,⟨Z1530,Z6016,Z1530,Z1530⟩,⟨Z2451,Z7143,Z2451,Z2451⟩,⟨Z3257,Z7812,Z3257,Z3257⟩⟩,⟨⟨Z922,Z5131,Z922,Z922⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R Z6434 u85 85),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2646,Z7376,Z2646,Z2646⟩,Z3413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37883 ok37883)
