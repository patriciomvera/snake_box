import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s33974 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3162411) (lf 155655) (lf 155655)) (node (lf 35736342732825) (lf 16644407416) (lf 35736342732825) (lf 35736342732825)) (node (lf 745551) (lf 1466487) (lf 745551) (lf 745551)) (node (lf 1941613) (lf 87970862596116) (lf 1941613) (lf 1941613))) (node (node (lf 17985404941) (lf 3539303) (lf 17985404941) (lf 17985404941)) (node (lf 19999309870) (lf 16643981424) (lf 19999309870) (lf 19999309870)) (node (lf 121510330785941) (lf 11811577904) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056439) (lf 130852622024736) (lf 2056439) (lf 2056439))) (node (node (lf 1677910035) (lf 15436636262) (lf 1677910035) (lf 1677910035)) (node (lf 101167217918100) (lf 9150593952646429409308) (lf 101167217918100) (lf 101167217918100)) (node (lf 1826911) (lf 8117233999950018412552) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 9445804950002544263272) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129505521685) (lf 139647305891952) (lf 51129505521685) (lf 51129505521685)) (node (lf 1423205656265392156) (lf 116559776186452) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 1099008067021611234) (lf 120955675049996) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304358969537))) (node (node (node (lf 1597603) (lf 3178813) (lf 1597603) (lf 1597603)) (node (lf 123708011454617) (lf 116560312827956) (lf 123708011454617) (lf 123708011454617)) (node (lf 1794187) (lf 12013633548) (lf 1794187) (lf 1794187)) (node (lf 1067481769849749676) (lf 8707908119275567382548) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 783713206178758790) (lf 3359091) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026184060943) (lf 9371729699350954491928) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794139) (lf 16577691740) (lf 1794139) (lf 1794139)) (node (lf 8389566565) (lf 129754184122416) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143619768341) (lf 954870333855924252) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564823) (lf 963864888861179934) (lf 1564823) (lf 1564823)) (node (lf 122610245099679) (lf 127552476479496) (lf 122610245099679) (lf 122610245099679)) (lf 141304224719069)) (node (node (lf 121506840682637) (lf 86871887822876) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114325179) (lf 1135017069340753972) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 5903624714399380570126) (lf 131407143297191) (lf 131407143297191)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 3227975) (lf 13355786375) (lf 13355786375)) (node (lf 6912598055) (lf 13423345728) (lf 6912598055) (lf 6912598055)) (node (lf 1695943) (lf 9932529684) (lf 1695943) (lf 1695943)) (node (lf 140203773452463) (lf 8707755000186771390490) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1071953480082833550) (lf 8264852999531353325596) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698569883) (lf 17180917879) (lf 14698569883) (lf 14698569883)) (node (lf 974935) (lf 140750776959046) (lf 974935) (lf 974935))) (node (node (lf 828750302635278472) (lf 107214464712756) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 1026930677478359080) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490653) (lf 9445372553860781031436) (lf 141302345490653) (lf 141302345490653)) (lf 141304358756543)) (node (node (lf 52229017165839) (lf 95668115193886) (lf 52229017165839) (lf 52229017165839)) (node (lf 141300197695649) (lf 1035944475950366804) (lf 141300197695649) (lf 141300197695649)) (node (lf 66528037642281) (lf 87970459942926) (lf 66528037642281) (lf 66528037642281)) (lf 3211535))) (node (node (node (lf 110512261111943) (lf 3244381) (lf 110512261111943) (lf 110512261111943)) (node (lf 7046766601) (lf 138552693194836) (lf 7046766601) (lf 7046766601)) (node (lf 15034073288) (lf 1112510064575086618) (lf 15034073288) (lf 15034073288)) (node (lf 70926084186161) (lf 8707908122574102265882) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 99516339658901) (lf 12080734260) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751766697) (lf 900822190524940316) (lf 106114751766697) (lf 106114751766697)) (node (lf 139103322218715) (lf 1153051255569834092) (lf 139103322218715) (lf 139103322218715)) (node (lf 1121531563521933496) (lf 129757942218856) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043618172539944263818) (lf 125357748936804) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 137451705688242) (lf 864790096044884020) (lf 137451705688242) (lf 137451705688242)) (node (lf 15504007331) (lf 8781343810401557757964) (lf 15504007331) (lf 15504007331)) (lf 70927023743073)) (node (node (lf 105014032031887) (lf 123156577386536) (lf 105014032031887) (lf 105014032031887)) (node (lf 1468229559387799623) (lf 1135023662652325972) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1117020816129196200) (lf 130851414065166) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3195163)))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (node (lf 10625756950164884652056) (lf 102266258800686) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1695949) (lf 891787497708085256) (lf 1695949) (lf 1695949)) (node (lf 13429788193594314408036) (lf 96766955749396) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 918828892453707914) (lf 3244397) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 130304007577741) (lf 139654620758136) (lf 130304007577741) (lf 130304007577741)) (node (lf 134154714497172) (lf 1112516663121346608) (lf 134154714497172) (lf 134154714497172)) (node (lf 2056419) (lf 8781641058972081029152) (lf 2056419) (lf 2056419))) (node (node (lf 84023517438318590189256710) (lf 16644595832) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134152566751380) (lf 9150611967044938924060) (lf 134152566751380) (lf 134152566751380)) (node (lf 69825498701855) (lf 84671522357256) (lf 69825498701855) (lf 69825498701855)) (lf 8389615709)) (node (node (lf 1946329101) (lf 85772107743256) (lf 1946329101) (lf 1946329101)) (node (lf 8523358271) (lf 1026943871886327904) (lf 8523358271) (lf 8523358271)) (node (lf 134156258156770) (lf 130851279847436) (lf 134156258156770) (lf 134156258156770)) (lf 141304224555201))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 1008911880453079192) (lf 136351522422836) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1941709) (lf 999897532962947084) (lf 1941709) (lf 1941709)) (node (lf 62129856929895) (lf 6493974574551758274586) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7600842271574514024582) (lf 3375481) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7449600047) (lf 7822284261949826400280) (lf 7449600047) (lf 7449600047)) (node (lf 6376087635) (lf 15570722920) (lf 6376087635) (lf 6376087635)) (node (lf 16712114405) (lf 8560280138883256778800) (lf 16712114405) (lf 16712114405))) (node (node (lf 31338296188937) (lf 1116999920441557020) (lf 31338296188937) (lf 31338296188937)) (node (lf 2023575) (lf 8412526032412612132894) (lf 2023575) (lf 2023575)) (node (lf 9371954918371161129118) (lf 8707854069482969071624) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1153060609606975724)) (node (node (lf 990879889489084564) (lf 102265050841116) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 9371810785588751483038) (lf 1135017069743407162) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076870068535266164902) (lf 8191020979543525720078) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211529))) (node (node (node (lf 13355901063) (lf 3195211) (lf 13355901063) (lf 13355901063)) (node (lf 15503532199) (lf 125357211287616) (lf 15503532199) (lf 15503532199)) (node (lf 14966972615) (lf 990873288056397844) (lf 14966972615) (lf 14966972615)) (node (lf 1076488969238724782) (lf 127553684439066) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 29139004497941) (lf 10201686040) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 8486258964412544385052) (lf 1450033) (lf 1450033)) (node (lf 68725987057755) (lf 1062970470351863900) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023639) (lf 8707863110767084290118) (lf 2023639) (lf 2023639))) (node (node (lf 32437673615379) (lf 878307492533633076) (lf 32437673615379) (lf 32437673615379)) (node (lf 16711688377) (lf 8412670153098246389800) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490593) (lf 81373255860236) (lf 141302345490593) (lf 141302345490593)) (lf 9445881521099734106302)) (node (node (lf 86441664369572614550765582) (lf 123155906297886) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1153027620231119008) (lf 1117018065336205412) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108608659625) (lf 8707583856803861233678) (lf 128108608659625) (lf 128108608659625)) (lf 3326223))) (node (node (node (lf 756688309476966532) (lf 3162463) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318121824393) (lf 139652339056726) (lf 97318121824393) (lf 97318121824393)) (node (lf 14430150867) (lf 891800691847618592) (lf 14430150867) (lf 14430150867)) (node (lf 13577380161132323209264) (lf 96767761055776) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 117110136316053) (lf 12886040640) (lf 117110136316053) (lf 117110136316053)) (node (lf 105564995944616) (lf 9150422815860589019164) (lf 105564995944616) (lf 105564995944616)) (node (lf 123709890928797) (lf 8559919828922833928200) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389615707) (lf 140753327095916) (lf 8389615707) (lf 8389615707))) (node (node (lf 18143888236565) (lf 1135023663659057236) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362559517) (lf 864793394579767354) (lf 4362559517) (lf 4362559517)) (node (lf 7047258211) (lf 8191075021639542636556) (lf 7047258211) (lf 7047258211)) (lf 70926889590881)) (node (node (lf 122608365592719) (lf 138549740404776) (lf 122608365592719) (lf 122608365592719)) (node (lf 127008023060679) (lf 1144037459111051360) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742819) (lf 8781641049076476379150) (lf 7315742819) (lf 7315742819)) (lf 3326235)))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 1204359) (lf 1204359)) (node (lf 106113677910173) (lf 123156980039726) (lf 106113677910173) (lf 106113677910173)) (node (lf 1679499) (lf 16577003528) (lf 1679499) (lf 1679499)) (node (lf 1639378441600868452) (lf 122055723565076) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1215997190170861574) (lf 3211631) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 129754184654988) (lf 8412471985918548705304) (lf 129754184654988) (lf 129754184654988)) (node (lf 12618104422856248672278) (lf 16577511494) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1859763) (lf 8781713116566119088160) (lf 1859763) (lf 1859763))) (node (node (lf 14429659287) (lf 17047249022) (lf 14429659287) (lf 14429659287)) (node (lf 1564857) (lf 9150620974244193681436) (lf 1564857) (lf 1564857)) (node (lf 105784551419033653416149022) (lf 87970057289736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8658067549)) (node (node (lf 88521223397525) (lf 95667712540696) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228243487) (lf 1135032461966671972) (lf 4228243487) (lf 4228243487)) (node (lf 61029808365639) (lf 8707854071681992327180) (lf 61029808365639) (lf 61029808365639)) (lf 1157564759124213952))) (node (node (node (lf 1543577607) (lf 3178821) (lf 1543577607) (lf 1543577607)) (node (lf 19596214312) (lf 116560715481146) (lf 19596214312) (lf 19596214312)) (node (lf 15906480269) (lf 666610813599121422) (lf 15906480269) (lf 15906480269)) (node (lf 62129856700463) (lf 8707583863400931000346) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (node (lf 131403519221927) (lf 1026904285441196056) (lf 131403519221927) (lf 131403519221927)) (node (lf 8255135771) (lf 15838666860) (lf 8255135771) (lf 8255135771)) (node (lf 16980549845) (lf 8781650074967428808752) (lf 16980549845) (lf 16980549845))) (node (node (lf 88520954929289) (lf 864777999202385950) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639541) (lf 9298185920734395400222) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329693) (lf 8781695088973470040072) (lf 70925010329693) (lf 70925010329693)) (lf 1153060609204256988)) (node (node (lf 1302559) (lf 123155772080156) (lf 1302559) (lf 1302559)) (node (lf 8657575969) (lf 1008911877164236864) (lf 8657575969) (lf 8657575969)) (node (lf 66527500755045) (lf 6493947546356924235790) (lf 66527500755045) (lf 66527500755045)) (lf 3326217))) (node (node (node (lf 22541666164743) (lf 3342667) (lf 22541666164743) (lf 22541666164743)) (node (lf 15503581351) (lf 138551351017536) (lf 15503581351) (lf 15503581351)) (node (lf 14966972559) (lf 1044916484390150164) (lf 14966972559) (lf 14966972559)) (node (lf 62129856946281) (lf 8191345245313766752282) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182836931263069331474) (lf 10604339230) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1369129474381430824) (lf 837764099160358940) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 68725987057693) (lf 1112519964743286878) (lf 68725987057693) (lf 68725987057693)) (node (lf 13872528070710259515448) (lf 127558113624156) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10404369013426366930962) (lf 1144021519816441908) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9150449853405299277976) (lf 9150611973642008690728) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 17248821409) (lf 5903651734897633214476) (lf 17248821409) (lf 17248821409)) (lf 2105473)) (node (node (lf 122606352326811) (lf 138549069316126) (lf 122606352326811) (lf 122606352326811)) (node (lf 1630403) (lf 138551887888496) (lf 1630403) (lf 1630403)) (node (lf 136904835899593) (lf 8560081961807954444302) (lf 136904835899593) (lf 136904835899593)) (lf 3227925))) (node (node (node (lf 900812294652502148) (lf 3342687) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 128104984289417) (lf 139653010145376) (lf 128104984289417) (lf 128104984289417)) (node (lf 8043744303020015894674) (lf 990879885126164512) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958547) (lf 8117459193125526880288) (lf 958547) (lf 958547))) (node (node (lf 117110136283269) (lf 14228217940) (lf 117110136283269) (lf 117110136283269)) (node (lf 417811) (lf 954873082634993692) (lf 417811) (lf 417811)) (node (lf 139103053717661) (lf 6493893499862860808200) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114833147) (lf 8781695135152958406748) (lf 17114833147) (lf 17114833147))) (node (node (lf 15944730714125) (lf 125357412712548) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389091357) (lf 954868685662224448) (lf 8389091357) (lf 8389091357)) (node (lf 7315726437) (lf 96766418878476) (lf 7315726437) (lf 7315726437)) (lf 70926889394241)) (node (node (lf 8191210140627843104910) (lf 12483657786) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7896134315035445444742) (lf 1035953266137808996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909419) (lf 9445777878926756741134) (lf 909419) (lf 909419)) (lf 3277089)))) (node (node (node (node (lf 1335435) (lf 3408183) (lf 1335435) (lf 1335435)) (node (lf 123708011454623) (lf 138550143057966) (lf 123708011454623) (lf 123708011454623)) (node (lf 1695883) (lf 1153057303420731400) (lf 1695883) (lf 1695883)) (node (lf 139104127590605) (lf 140747421515796) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9961593105864873598982) (lf 3375473) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3288719399) (lf 954857689203769368) (lf 3288719399) (lf 3288719399)) (node (lf 1108007568553951382) (lf 1062958375723958342) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389599349) (lf 8117459201921619902512) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429708439) (lf 783712106397941788) (lf 14429708439) (lf 14429708439)) (node (lf 1564851) (lf 9298275991627431346204) (lf 1564851) (lf 1564851)) (node (lf 140202833862871) (lf 108860778528776) (lf 140202833862871) (lf 140202833862871)) (lf 141304224768237)) (node (node (lf 121506572230805) (lf 125354526933016) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953575583) (lf 9371783754641110941742) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777095) (lf 8781695091172493295628) (lf 131407277777095) (lf 131407277777095)) (lf 3195139))) (node (node (node (lf 4764917767) (lf 3293509) (lf 4764917767) (lf 4764917767)) (node (lf 160535408967720) (lf 12483166266) (lf 160535408967720) (lf 160535408967720)) (node (lf 5302181903) (lf 12013649934) (lf 5302181903) (lf 5302181903)) (node (lf 110620845065368920025317422) (lf 8117360110635189665818) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 131403384938639) (lf 1143997876692451352) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832853147) (lf 15972884590) (lf 14832853147) (lf 14832853147)) (node (lf 16443416757) (lf 122059079008326) (lf 16443416757) (lf 16443416757))) (node (node (lf 101715631349897) (lf 107213658914856) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120639529) (lf 1026915284315570216) (lf 8120639529) (lf 8120639529)) (node (lf 12987084341976450695200) (lf 5903597691702104670220) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 115457138711704186634616894)) (node (node (lf 52229017165851) (lf 136349911810076) (lf 52229017165851) (lf 52229017165851)) (node (lf 141300197744817) (lf 9150620994035402981440) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500754985) (lf 8707556835206096961550) (lf 66527500754985) (lf 66527500754985)) (lf 3260685))) (node (node (node (lf 1188972293469052934) (lf 3408215) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 2751782921) (lf 17047289982) (lf 2751782921) (lf 2751782921)) (node (lf 123159128408264) (lf 12013748250) (lf 123159128408264) (lf 123159128408264)) (node (lf 62129856913457) (lf 9445723842328297963546) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86321931657363) (lf 1409163) (lf 86321931657363) (lf 86321931657363)) (node (lf 1369155863667154984) (lf 7822203199355556839452) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 12839492374438441861148) (lf 1112519965414375528) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141303956185273) (lf 127558247841886) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 102814874558611) (lf 1144021520219095098) (lf 102814874558611) (lf 102814874558611)) (node (lf 67624193450011) (lf 9150620980841263448104) (lf 67624193450011) (lf 67624193450011)) (node (lf 15504023779) (lf 8117261023746805940236) (lf 15504023779) (lf 15504023779)) (lf 70927023841345)) (node (node (lf 122606352326799) (lf 98967321215016) (lf 122606352326799) (lf 122606352326799)) (node (lf 2654292) (lf 1144052857240010876) (lf 2654292) (lf 2654292)) (node (lf 1117020816129425608) (lf 120955809267726) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375385))) (node (node (node (lf 1155085) (lf 3539297) (lf 1155085) (lf 1155085)) (node (lf 1044936279962468488) (lf 138553766936676) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7852499029) (lf 1062937480976498720) (lf 7852499029) (lf 7852499029)) (node (lf 2056437) (lf 120957017227296) (lf 2056437) (lf 2056437))) (node (node (lf 7822230218758660702340) (lf 15033524320) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466515) (lf 8265105201110486532124) (lf 1466515) (lf 1466515)) (node (lf 9298167940976811344028) (lf 8559928836122088685576) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17114816747) (lf 8781713150650979549278) (lf 17114816747) (lf 17114816747))) (node (node (lf 51129237069837) (lf 1117019164512288870) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389042205) (lf 13423181936) (lf 8389042205) (lf 8389042205)) (node (lf 893029) (lf 108861046964236) (lf 893029) (lf 893029)) (lf 141304359002361)) (node (node (lf 35736342749213) (lf 15033794656) (lf 35736342749213) (lf 35736342749213)) (node (lf 13490512009) (lf 1135043453861691504) (lf 13490512009) (lf 13490512009)) (node (lf 16846266603) (lf 8117261028144852451348) (lf 16846266603) (lf 16846266603)) (lf 3260709))))) (node (node (node (node (node (lf 17314234374) (lf 3195179) (lf 17314234374) (lf 17314234374)) (node (lf 53328528777241) (lf 16912842876) (lf 53328528777241) (lf 53328528777241)) (node (lf 876623) (lf 806222407751811080) (lf 876623) (lf 876623)) (node (lf 68727060930667) (lf 8117288049742616723476) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 774704907278172292) (lf 3309929) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 163834346553390) (lf 16912449648) (lf 163834346553390) (lf 163834346553390)) (node (lf 134705007206549) (lf 12013928496) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023651) (lf 140748226822176) (lf 2023651) (lf 2023651))) (node (node (lf 2080579607) (lf 1138800) (lf 2080579607) (lf 2080579607)) (node (lf 134152768102578) (lf 9298167905236374257692) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332690034775) (lf 8191020976244990836744) (lf 53332690034775) (lf 53332690034775)) (node (lf 9372081034554964132026) (lf 9445804952201567518828) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2214830093) (lf 139651063988336) (lf 2214830093) (lf 2214830093)) (node (lf 1564735) (lf 1135023665873649748) (lf 1564735) (lf 1564735)) (node (lf 1099008067021611234) (lf 122055186694156) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304358772929))) (node (node (node (lf 7158066364012550996100) (lf 3277117) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 864779649745649816) (lf 125356405981236) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1925259) (lf 16577036300) (lf 1925259) (lf 1925259)) (node (lf 1135037413930401964) (lf 8781713109969049321492) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 927828394254614662) (lf 3391859) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3154436111) (lf 7084360455804573614104) (lf 3154436111) (lf 3154436111)) (node (lf 6376104027) (lf 14898937907) (lf 6376104027) (lf 6376104027)) (node (lf 8389566549) (lf 130853695766576) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143619768329) (lf 963877533110681628) (lf 18143619768329) (lf 18143619768329)) (node (lf 2023615) (lf 1008900885134966814) (lf 2023615) (lf 2023615)) (node (lf 9371954918371161194702) (lf 129751499767816) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224653533)) (node (node (lf 121506572181645) (lf 92369446043676) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819226783) (lf 9371954894725486215220) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266394310) (lf 6493920524759159963662) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3293511) (lf 10134610055) (lf 10134610055)) (node (lf 11342766243) (lf 116561118134336) (lf 11342766243) (lf 11342766243)) (node (lf 1827023) (lf 12013699092) (lf 1827023) (lf 1827023)) (node (lf 140203773255855) (lf 9445624763136495632410) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 1071961176731410574) (lf 8412426952121298173980) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16846119067) (lf 17181892736) (lf 16846119067) (lf 16846119067)) (node (lf 2040055) (lf 8707854103567829532742) (lf 2040055) (lf 2040055))) (node (node (lf 828750302635262088) (lf 125357413204068) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622837) (lf 1035937876733116456) (lf 16711622837) (lf 16711622837)) (node (lf 123710025212065) (lf 5682263784414951669772) (lf 123710025212065) (lf 123710025212065)) (lf 140204578824415)) (node (node (lf 52231030448159) (lf 105563719991326) (lf 52231030448159) (lf 52231030448159)) (node (lf 141300197630113) (lf 116561655234644) (lf 141300197630113) (lf 141300197630113)) (node (lf 13282160193960349040680) (lf 8117288046444081840142) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3244303))) (node (node (node (lf 92919001325701) (lf 3277149) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339370061833) (lf 123159664394326) (lf 31339370061833) (lf 31339370061833)) (node (lf 15034056904) (lf 999897533902471194) (lf 15034056904) (lf 15034056904)) (node (lf 70926084153393) (lf 9445777885523826507802) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 117108525703317) (lf 13087703092) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318457409704) (lf 8264979100320919928860) (lf 97318457409704) (lf 97318457409704)) (node (lf 123709890977949) (lf 1153057310131617900) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058410315186360) (lf 130857453863016) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8043618171440365453450) (lf 126457260564582) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004372998078618) (lf 954862088592457780) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15772442787) (lf 6493974566855176880140) (lf 15772442787) (lf 15772442787)) (lf 70927023743041)) (node (node (lf 122606218076303) (lf 125355600674856) (lf 122606218076303) (lf 122606218076303)) (node (lf 1468220762757849094) (lf 1144030862041284692) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1117020815994978472) (lf 140747018862606) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3244315)))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 1335429) (lf 1335429)) (node (lf 10625756967207516225564) (lf 105564793733166) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1679555) (lf 9127223304) (lf 1679555) (lf 1679555)) (node (lf 1639371844329750628) (lf 108861583835156) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 7527046286980775231620) (lf 3260781) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11812577420) (lf 139654889193596) (lf 11812577420) (lf 11812577420)) (node (lf 134155184283796) (lf 13288128563) (lf 134155184283796) (lf 134155184283796)) (node (lf 2056403) (lf 8781650066171335786528) (lf 2056403) (lf 2056403))) (node (node (lf 10268893331) (lf 16912572540) (lf 10268893331) (lf 10268893331)) (node (lf 516135) (lf 9298185919634883772444) (lf 516135) (lf 516135)) (node (lf 69825364451415) (lf 8117261021547782684680) (lf 69825364451415) (lf 69825364451415)) (lf 70926889558125)) (node (node (lf 51129237020685) (lf 86871619387416) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228341807) (lf 123156845953120) (lf 4228341807) (lf 4228341807)) (node (lf 134156258181349) (lf 140746884644876) (lf 134156258181349) (lf 134156258181349)) (lf 141303956119745))) (node (node (node (lf 81373256810629) (lf 3375425) (lf 81373256810629) (lf 81373256810629)) (node (lf 1008911880453062808) (lf 138550545711156) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1679501) (lf 1112511163147206668) (lf 1679501) (lf 1679501)) (node (lf 69826572574823) (lf 87971265249306) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 7449468943) (lf 864774698855563288) (lf 7449468943) (lf 7449468943)) (node (lf 8255168603) (lf 16577790056) (lf 8255168603) (lf 8255168603)) (node (lf 16712114389) (lf 8707854091473201627184) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330428900450345598996) (lf 1134992877333479452) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9076653869361316282518) (lf 8412553054010376405022) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918370892693662) (lf 8781641045777941495816) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 1153060609606975708)) (node (node (lf 990879889489084556) (lf 105563585773596) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1581121) (lf 954868681635692608) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 8781316789903305113614) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227913))) (node (node (node (lf 13356032135) (lf 3244363) (lf 13356032135) (lf 13356032135)) (node (lf 11745419427) (lf 126456722931776) (lf 11745419427) (lf 11745419427)) (node (lf 16040714439) (lf 1112510064172433428) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712696787118) (lf 129752707727386) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 46731190542357) (lf 13087473688) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695688745) (lf 756690506821730332) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725718605909) (lf 1062970466325332060) (lf 68725718605909) (lf 68725718605909)) (node (lf 2039929) (lf 8781650087062056714310) (lf 2039929) (lf 2039929))) (node (node (lf 10404224882845128286226) (lf 1026927929504596020) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416524441) (lf 8412724196293774934056) (lf 12416524441) (lf 12416524441)) (node (lf 17248821469) (lf 8117234002149041668108) (lf 17248821469) (lf 17248821469)) (lf 9445881521099733975230)) (node (node (lf 88521357615255) (lf 125354929586206) (lf 88521357615255) (lf 88521357615255)) (node (lf 1153027620231053472) (lf 126457259884646) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 136904835915977) (lf 96766553096206) (lf 136904835915977) (lf 136904835915977)) (lf 3358995))) (node (node (node (lf 900803497552822404) (lf 3211615) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 128104984289447) (lf 15033303136) (lf 128104984289447) (lf 128104984289447)) (node (lf 14698586323) (lf 10737836064) (lf 14698586323) (lf 14698586323)) (node (lf 13577380161132188991536) (lf 8117360113933724549152) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 99516339626117) (lf 13087801408) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 9297996768450533867548) (lf 1466419) (lf 1466419)) (node (lf 139103322218701) (lf 8781280757807751200776) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389615675) (lf 140753461313646) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143888236557) (lf 123158389456992) (lf 18143888236557) (lf 18143888236557)) (node (lf 8389140539) (lf 954865387127341114) (lf 8389140539) (lf 8389140539)) (node (lf 7315693667) (lf 8560009903114404757516) (lf 7315693667) (lf 7315693667)) (lf 70926889590849)) (node (node (lf 7010483411371519295630) (lf 139649252048936) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 127007083520135) (lf 9298276029010826690656) (lf 127007083520135) (lf 127007083520135)) (node (lf 8255283307) (lf 9445723835731228196878) (lf 8255283307) (lf 8255283307)) (lf 3522847)))) (node (node (node (node (lf 1335431) (lf 3244337) (lf 1335431) (lf 1335431)) (node (lf 123705863954589) (lf 126455514972206) (lf 123705863954589) (lf 123705863954589)) (node (lf 1695939) (lf 990866690986631176) (lf 1695939) (lf 1695939)) (node (lf 139104127639781) (lf 127553281785876) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1216014782356905990) (lf 3285391) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 15839109260) (lf 8486258962213521129496) (lf 15839109260) (lf 15839109260)) (node (lf 122609976631495) (lf 990900777659367494) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 9445795903220870905888) (lf 1728691) (lf 1728691))) (node (node (lf 10671546515) (lf 711654512359882780) (lf 10671546515) (lf 10671546515)) (node (lf 1515687) (lf 1116978477548830748) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664121374) (lf 9445453616455050592264) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8389566557)) (node (node (lf 88521223397517) (lf 98966247473176) (lf 88521223397517) (lf 88521223397517)) (node (lf 8523341871) (lf 136350985551984) (lf 8523341871) (lf 8523341871)) (node (lf 61029808136231) (lf 9445723834631716569100) (lf 61029808136231) (lf 61029808136231)) (lf 1157564758855778496))) (node (node (node (lf 4764803079) (lf 3195205) (lf 4764803079) (lf 4764803079)) (node (lf 160535408967720) (lf 123157785346106) (lf 160535408967720) (lf 160535408967720)) (node (lf 1695823) (lf 693632411363393550) (lf 1695823) (lf 1695823)) (node (lf 61030076833839) (lf 8781370839695903424538) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570256915) (lf 3506553) (lf 5570256915) (lf 5570256915)) (node (lf 105015240155279) (lf 1035911484695953432) (lf 105015240155279) (lf 105015240155279)) (node (lf 14967087323) (lf 16577822828) (lf 14967087323) (lf 14967087323)) (node (lf 16980549813) (lf 8707908134668730171440) (lf 16980549813) (lf 16980549813))) (node (node (lf 88520954912905) (lf 107213927809064) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362543129) (lf 810742502201393192) (lf 4362543129) (lf 4362543129)) (node (lf 53332690051105) (lf 9445777875628221857800) (lf 53332690051105) (lf 53332690051105)) (lf 2089087)) (node (node (lf 18144022454295) (lf 125354795368476) (lf 18144022454295) (lf 18144022454295)) (node (lf 70922862469153) (lf 9150593972437638709312) (lf 70922862469153) (lf 70922862469153)) (node (lf 57731273498665) (lf 84671925010446) (lf 57731273498665) (lf 57731273498665)) (lf 3178765))) (node (node (node (lf 1188972293469052934) (lf 3391829) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 15503515783) (lf 139650862661696) (lf 15503515783) (lf 15503515783)) (node (lf 16040714383) (lf 1153057304226037780) (lf 16040714383) (lf 16040714383)) (node (lf 70926084202605) (lf 8560280126788628873242) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10182981046451145187346) (lf 13087522846) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11216124835161333678120) (lf 864785696924631068) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 68725718556701) (lf 1062977067421630568) (lf 68725718556701) (lf 68725718556701)) (node (lf 13872496543863466164280) (lf 129757136912476) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 87421711769747) (lf 864793392365174842) (lf 87421711769747) (lf 87421711769747)) (node (lf 1531963) (lf 9298185926231953539112) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 6493947545257412608012) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023841401)) (node (node (lf 88521357582479) (lf 139648580960286) (lf 88521357582479) (lf 88521357582479)) (node (lf 1728707) (lf 139651399532656) (lf 1728707) (lf 1728707)) (node (lf 136904835899561) (lf 8781442890692871716878) (lf 136904835899561) (lf 136904835899561)) (lf 3277077))) (node (node (node (lf 1155211) (lf 3440993) (lf 1155211) (lf 1155211)) (node (lf 828759099802173576) (lf 126459138850916) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1744981) (lf 1112510064977739808) (lf 1744981) (lf 1744981)) (node (lf 1007715) (lf 8707755003485306273824) (lf 1007715) (lf 1007715))) (node (node (lf 6641530511650192507012) (lf 14228676692) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482931) (lf 1135017067730141212) (lf 1482931) (lf 1482931)) (node (lf 139103053652125) (lf 78074452492296) (lf 139103053652125) (lf 139103053652125)) (node (lf 16980599019) (lf 8781713149551467921500) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946378261) (lf 1117018065000661092) (lf 1946378261) (lf 1946378261)) (node (lf 4362510365) (lf 1116998272247857216) (lf 4362510365) (lf 4362510365)) (node (lf 7852597349) (lf 8117360102938608271372) (lf 7852597349) (lf 7852597349)) (lf 70926621089889)) (node (node (lf 8191210140627843072142) (lf 12886310976) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8486430125394151096454) (lf 9150621013826612281444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1007723) (lf 9445795893325266255886) (lf 1007723) (lf 1007723)) (lf 3178789)))) (node (node (node (node (lf 1597579) (lf 3424567) (lf 1597579) (lf 1597579)) (node (lf 106113677893785) (lf 139649654702126) (lf 106113677893785) (lf 106113677893785)) (node (lf 1794243) (lf 806229005090111500) (lf 1794243) (lf 1794243)) (node (lf 139104127590573) (lf 8560280123490093989908) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911367) (lf 3441009) (lf 96217938911367) (lf 96217938911367)) (node (lf 3288719375) (lf 1026915283241828376) (lf 3288719375) (lf 3288719375)) (node (lf 1108003719927611542) (lf 1071965570347876403) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131109) (lf 120958090969136) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642887) (lf 837755301926486044) (lf 14429642887) (lf 14429642887)) (node (lf 1466535) (lf 9372062967922403770396) (lf 1466535) (lf 1466535)) (node (lf 123710025162911) (lf 8117459179931387346952) (lf 123710025162911) (lf 123710025162911)) (lf 141304224768221)) (node (node (lf 121506572230797) (lf 10201464856) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114341567) (lf 954858786031042606) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777063) (lf 9445777877827245113356) (lf 131407277777063) (lf 131407277777063)) (lf 3227907))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 9530433550) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332567638062) (lf 8560081968405024210970) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (node (lf 131404458745999) (lf 6641539521041959993372) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967070931) (lf 16577839214) (lf 14967070931) (lf 14967070931)) (node (lf 991351) (lf 127556637229126) (lf 991351) (lf 991351))) (node (node (lf 720660063086346376) (lf 1116999921246863400) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8120639513) (lf 94569275195432) (lf 8120639513) (lf 8120639513)) (node (lf 1585337444088922144) (lf 7305550241306580729868) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 115457138711701987074490430)) (node (node (lf 18144022421519) (lf 138548935098396) (lf 18144022421519) (lf 18144022421519)) (node (lf 141300197744801) (lf 1116998268758130752) (lf 141300197744801) (lf 141300197744801)) (node (lf 66528037642341) (lf 9445426598155821203470) (lf 66528037642341) (lf 66528037642341)) (lf 3293453))) (node (node (node (lf 145138219417609) (lf 3490135) (lf 145138219417609) (lf 145138219417609)) (node (lf 26940786663433) (lf 123159530176596) (lf 26940786663433) (lf 26940786663433)) (node (lf 123159128408264) (lf 10335739930) (lf 123159128408264) (lf 123159128408264)) (node (lf 70926084202545) (lf 8560289133987883630618) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 99516071190675) (lf 1597612) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318524526761) (lf 9297942725255005323292) (lf 97318524526761) (lf 97318524526761)) (node (lf 12839492372788973043740) (lf 1071986465699643500) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153058410315284712) (lf 129757271130206) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 120409073885339) (lf 1026927930309902400) (lf 120409073885339) (lf 120409073885339)) (node (lf 8254873627) (lf 1116985074618597416) (lf 8254873627) (lf 8254873627)) (node (lf 15772459235) (lf 8191048000041778364428) (lf 15772459235) (lf 15772459235)) (lf 70927023808625)) (node (node (lf 122608365609119) (lf 102265856147496) (lf 122608365609119) (lf 122608365609119)) (node (lf 2654308) (lf 1026937270790029396) (lf 2654308) (lf 2654308)) (node (lf 1117020816129425576) (lf 122055320911886) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408153))) (node (node (node (lf 17985404941) (lf 3359079) (lf 17985404941) (lf 17985404941)) (node (lf 8560118009301034123400) (lf 15435956326) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6241820693) (lf 1112518861070893088) (lf 6241820693) (lf 6241820693)) (node (lf 2007267) (lf 122056528871456) (lf 2007267) (lf 2007267))) (node (node (lf 7822230220957683957892) (lf 15033983072) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 9371909845535072895004) (lf 1482805) (lf 1482805)) (node (lf 9298167940976811278492) (lf 5682263782215928414216) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114816731) (lf 9445795937305731367006) (lf 17114816731) (lf 17114816731))) (node (node (lf 6241361947) (lf 136348770959472) (lf 6241361947) (lf 6241361947)) (node (lf 1423172670513905692) (lf 136352865026168) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 958565) (lf 8117459182130410602508) (lf 958565) (lf 958565)) (lf 141304359002337)) (node (node (lf 35736342749209) (lf 15302230116) (lf 35736342749209) (lf 35736342749209)) (node (lf 128106595147913) (lf 1144050653250650224) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943843) (lf 8191048004439824875540) (lf 16040943843) (lf 16040943843)) (lf 3309861))))) (node (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (node (lf 53330676293657) (lf 17047060606) (lf 53330676293657) (lf 53330676293657)) (node (lf 876635) (lf 693629112828510216) (lf 876635) (lf 876635)) (node (lf 68726792478821) (lf 8191075026037589147668) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 918820095354028164) (lf 3178861) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 19999309882) (lf 17046683760) (lf 19999309882) (lf 19999309882)) (node (lf 134155184283858) (lf 16577331248) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023635) (lf 8560280130087163756576) (lf 2023635) (lf 2023635))) (node (node (lf 5838675991) (lf 1597552) (lf 5838675991) (lf 5838675991)) (node (lf 1098979476296319124) (lf 9371954881531346681884) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825498701911) (lf 8707529810309797806088) (lf 69825498701911) (lf 69825498701911)) (lf 2072701)) (node (node (lf 51129505521677) (lf 1144050654123114616) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362592315) (lf 1008923975818674262) (lf 4362592315) (lf 4362592315)) (node (lf 129757943210210) (lf 127552744914956) (lf 129757943210210) (lf 129757943210210)) (lf 141304224751841))) (node (node (node (lf 9463472261) (lf 3309885) (lf 9463472261) (lf 9463472261)) (node (lf 1008894837821505688) (lf 126455917625396) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8634058124478226382986) (lf 990890333708189708) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1135037413527748780) (lf 9445795896623801139220) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 927837190347636870) (lf 3506547) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7449468967) (lf 810731503327019032) (lf 7449468967) (lf 7449468967)) (node (lf 8255152219) (lf 14899634270) (lf 8255152219) (lf 8255152219)) (node (lf 7852564565) (lf 140749300564016) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143619751945) (lf 1008892087766876188) (lf 18143619751945) (lf 18143619751945)) (node (lf 1368215) (lf 1035922482899238942) (lf 1368215) (lf 1368215)) (node (lf 8265145767599913156766) (lf 130851011411976) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139104664527069)) (node (node (lf 720662262378037388) (lf 11544002588) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17114325167) (lf 1144013269855240244) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394278) (lf 81373390077966) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 3342663) (lf 11208351879) (lf 11208351879)) (node (lf 11745435815) (lf 117660629778496) (lf 11745435815) (lf 11745435815)) (node (lf 1958095) (lf 9933086740) (lf 1958095) (lf 1958095)) (node (lf 1144045712696983758) (lf 120956614574106) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 29138736029715) (lf 3441023) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715618958) (lf 9297870667660967264284) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9224371956933029675162) (lf 1112511168515915868) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089207) (lf 8781641079862801956934) (lf 2089207) (lf 2089207))) (node (node (lf 1269787) (lf 1026927929101942830) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 109962437984296) (lf 12953526441) (lf 12953526441)) (node (lf 17248821471) (lf 5903624713299868942348) (lf 17248821471) (lf 17248821471)) (lf 140204578824383)) (node (node (lf 34636696870927) (lf 116558836432926) (lf 34636696870927) (lf 34636696870927)) (node (lf 869299194036617376) (lf 1035953272043389028) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13282196222757368004648) (lf 8191075022739054264334) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3260687))) (node (node (node (lf 110512261111941) (lf 3293533) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727649128457) (lf 14362214486) (lf 57727649128457) (lf 57727649128457)) (node (lf 5839167571) (lf 1044919782925033498) (lf 5839167571) (lf 5839167571)) (node (lf 111225898279995991999184944) (lf 8781713113267584204826) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 99516071190661) (lf 12483387450) (lf 99516071190661) (lf 99516071190661)) (node (lf 105564995961004) (lf 8412553052910864777244) (lf 105564995961004) (lf 105564995961004)) (node (lf 139103053766869) (lf 6493884492663606050824) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056315) (lf 140753058660456) (lf 2056315) (lf 2056315))) (node (node (lf 8043618172539877081226) (lf 13423370352) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 137451504287898) (lf 1026919682630516788) (lf 137451504287898) (lf 137451504287898)) (node (lf 8634112179769926238370) (lf 87970325725196) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023611969)) (node (node (lf 122608365592731) (lf 11275206696) (lf 122608365592731) (lf 122608365592731)) (node (lf 1468229558850871302) (lf 9372081013107238862932) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1925227) (lf 8560280120191559106574) (lf 1925227) (lf 1925227)) (lf 3277083)))) (node (node (node (node (lf 1597573) (lf 3440943) (lf 1597573) (lf 1597573)) (node (lf 10625756967207516209176) (lf 13423198254) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1794253) (lf 12013600776) (lf 1794253) (lf 1794253)) (node (lf 1639378441600868458) (lf 8117459186528457113620) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1171471) (lf 3309933) (lf 1171471) (lf 1171471)) (node (lf 15839133869) (lf 7084252369413516525592) (lf 15839133869) (lf 15839133869)) (node (lf 1761367) (lf 13289021510) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 8707908125872637149216) (lf 2056371) (lf 2056371))) (node (node (lf 10671562903) (lf 16913031292) (lf 10671562903) (lf 10671562903)) (node (lf 93696104730989123072213014) (lf 9371972895929856196636) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 52232909938719) (lf 8707556831907562078216) (lf 52232909938719) (lf 52232909938719)) (lf 70926889492573)) (node (node (lf 6241361941) (lf 92369177608216) (lf 6241361941) (lf 6241361941)) (node (lf 4228341791) (lf 1117015864433901664) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 8191345237617185357836) (lf 1892455) (lf 1892455)) (lf 1157564759124410592))) (node (node (node (lf 1105927) (lf 3522881) (lf 1105927) (lf 1105927)) (node (lf 124256760676515) (lf 139650057355316) (lf 124256760676515) (lf 124256760676515)) (node (lf 15906611405) (lf 1044933529236733964) (lf 15906611405) (lf 15906611405)) (node (lf 62129856897071) (lf 8117288053041151606810) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (node (lf 91277957943850287122137102) (lf 8265096191712208519192) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6376087579) (lf 15838576691) (lf 6376087579) (lf 6376087579)) (node (lf 16712114357) (lf 8781641067768174051376) (lf 16712114357) (lf 16712114357))) (node (node (lf 88520954929301) (lf 1135014318951071772) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515577) (lf 8412580075608140677150) (lf 1515577) (lf 1515577)) (node (lf 9371950412022486253726) (lf 8560289124092278980616) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 1153060609606910172)) (node (node (lf 990878240020267148) (lf 13423050780) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362477601) (lf 9298113881832055013440) (lf 4362477601) (lf 4362477601)) (node (lf 1908841) (lf 9445399576558056931342) (lf 1908841) (lf 1908841)) (lf 3260681))) (node (node (node (lf 7305658333200028598407) (lf 3260747) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503515811) (lf 12885819456) (lf 15503515811) (lf 15503515811)) (node (lf 13893165199) (lf 999897533499818004) (lf 13893165199) (lf 13893165199)) (node (lf 1144045712428351662) (lf 130852219371546) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 46732801155093) (lf 10470121500) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446959) (lf 9150341751067296202780) (lf 62126769446959) (lf 62126769446959)) (node (lf 68725987057749) (lf 1112518865097424988) (lf 68725987057749) (lf 68725987057749)) (node (lf 13872528070710259515496) (lf 9445795924111591833670) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10404368998033204142098) (lf 107214464221236) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711622825) (lf 8486529186987256873000) (lf 16711622825) (lf 16711622825)) (node (lf 15101304993) (lf 8191020978444014092300) (lf 15101304993) (lf 15101304993)) (lf 9445881518900173848766)) (node (node (lf 88521357615247) (lf 10604118046) (lf 88521357615247) (lf 88521357615247)) (node (lf 9445602264933327044768) (lf 1117019164847833190) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835915945) (lf 8117360104038119899150) (lf 136904835915945) (lf 136904835915945)) (lf 3391763))) (node (node (node (lf 900812293645844612) (lf 3277151) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101716705222793) (lf 136354475212896) (lf 101716705222793) (lf 101716705222793)) (node (lf 14698602707) (lf 12013797408) (lf 14698602707) (lf 14698602707)) (node (lf 1007733) (lf 8191147090228696973344) (lf 1007733) (lf 1007733))) (node (node (lf 117108525670533) (lf 1638539) (lf 117108525670533) (lf 117108525670533)) (node (lf 434227) (lf 9371783744745506291740) (lf 434227) (lf 434227)) (node (lf 123709890863261) (lf 5682236760618164142088) (lf 123709890863261) (lf 123709890863261)) (node (lf 8523833403) (lf 8707863122861712195676) (lf 8523833403) (lf 8523833403))) (node (node (lf 2214830107) (lf 1135030264486920288) (lf 2214830107) (lf 2214830107)) (node (lf 3959857181) (lf 1026922981165400122) (lf 3959857181) (lf 3959857181)) (node (lf 827491) (lf 8707583855704349605900) (lf 827491) (lf 827491)) (lf 70926889525345)) (node (node (lf 8191075032088930599054) (lf 11678351406) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 127008023044231) (lf 9372063005305799114848) (lf 127008023044231) (lf 127008023044231)) (node (lf 893035) (lf 8707863079980758712334) (lf 893035) (lf 893035)) (lf 3178785)))) (node (node (node (node (lf 1597575) (lf 3309873) (lf 1597575) (lf 1597575)) (node (lf 106113677910169) (lf 11677859886) (lf 106113677910169) (lf 106113677910169)) (node (lf 1794255) (lf 999873890375589896) (lf 1794255) (lf 1794255)) (node (lf 130307900350637) (lf 129752305074196) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1216014783430647814) (lf 3309935) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 129754184654988) (lf 756688307798474776) (lf 129754184654988) (lf 129754184654988)) (node (lf 122609976533143) (lf 999907975236206643) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 9445804910420125663264) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429642899) (lf 878288799225069596) (lf 14429642899) (lf 14429642899)) (node (lf 1515671) (lf 1134992876326748188) (lf 1515671) (lf 1515671)) (node (lf 140202833862875) (lf 96766150443016) (lf 140202833862875) (lf 140202833862875)) (lf 8389501021)) (node (node (lf 121506840682651) (lf 105563317338136) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575611) (lf 139649520484464) (lf 12953575611) (lf 12953575611)) (node (lf 108203214782563847118798886) (lf 9445732841830971326476) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 1157563659344150720))) (node (node (node (lf 1543626759) (lf 3227973) (lf 1543626759) (lf 1543626759)) (node (lf 19596607528) (lf 125356808634426) (lf 19596607528) (lf 19596607528)) (node (lf 6375989319) (lf 720654009127665678) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291503) (lf 9445453626350655242266) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 82814444134824463330082835) (lf 3539321) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131404458762415) (lf 9150620972045170425880) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832853203) (lf 15972810803) (lf 14832853203) (lf 14832853203)) (node (lf 16443547861) (lf 8781695110963702595632) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715631349909) (lf 1026927928699289640) (lf 101715631349909) (lf 101715631349909)) (node (lf 8120705081) (lf 837764099965665320) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329633) (lf 9445795890026731372552) (lf 70925010329633) (lf 70925010329633)) (lf 70927023726687)) (node (node (lf 18144022454287) (lf 126454307012636) (lf 18144022454287) (lf 18144022454287)) (node (lf 96718788228421268019740704) (lf 9298167925027583557696) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66528037642343) (lf 8117261024846317568014) (lf 66528037642343) (lf 66528037642343)) (lf 3195149))) (node (node (node (lf 145137145552902) (lf 3490133) (lf 145137145552902) (lf 145137145552902)) (node (lf 8486285992611741450374) (lf 15436677222) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15101190345) (lf 1112477079225761818) (lf 15101190345) (lf 15101190345)) (node (lf 62129856946225) (lf 8707854079378573721626) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10182981059645553156114) (lf 11275427880) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1369155862660497448) (lf 954857689472204828) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 12839492374438441861204) (lf 1112518865902731368) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141303956283625) (lf 130856648556636) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 102815008792731) (lf 878307492936286266) (lf 102815008792731) (lf 102815008792731)) (node (lf 483355) (lf 9371972902526925963304) (lf 483355) (lf 483355)) (node (lf 6913040483) (lf 7305604284502109274124) (lf 6913040483) (lf 6913040483)) (lf 70927023841393)) (node (node (lf 122606352326807) (lf 11544100904) (lf 122606352326807) (lf 122606352326807)) (node (lf 1859779) (lf 1135043458961997944) (lf 1859779) (lf 1859779)) (node (lf 128108474212521) (lf 108861181181966) (lf 128108474212521) (lf 128108474212521)) (lf 3293461))) (node (node (node (lf 1171595) (lf 3490145) (lf 1171595) (lf 1171595)) (node (lf 1044936280432255142) (lf 15301738596) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 6241820755) (lf 1062937480237834272) (lf 6241820755) (lf 6241820755)) (node (lf 111830139851395718072385586) (lf 8781541979780278698016) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822122132367603810436) (lf 14362435670) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1532083) (lf 8412670146501176623132) (lf 1532083) (lf 1532083)) (node (lf 9298167940976811344076) (lf 8117206978352254140424) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599003) (lf 9445804943405474496604) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237069845) (lf 1135032463510175844) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389140533) (lf 1135012670757371968) (lf 8389140533) (lf 8389140533)) (node (lf 860261) (lf 8560081960708442816524) (lf 860261) (lf 860261)) (lf 70926621089857)) (node (node (lf 8191210140077751713934) (lf 1638572) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486466157489704943750) (lf 1117018059967430756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 5903651739295679725588) (lf 16040960235) (lf 16040960235)) (lf 3195173)))) (node (node (node (node (lf 1335443) (lf 3506487) (lf 1335443) (lf 1335443)) (node (lf 123705863938201) (lf 102266661453876) (lf 123705863938201) (lf 123705863938201)) (node (lf 1925315) (lf 1112473779751305228) (lf 1925315) (lf 1925315)) (node (lf 1135037413930598604) (lf 8707854076080038838292) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 113811198697607) (lf 3457393) (lf 113811198697607) (lf 113811198697607)) (node (lf 7449485359) (lf 94568201453592) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568553853078) (lf 14764703795) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131093) (lf 122057602613296) (lf 8121131093) (lf 8121131093))) (node (node (lf 7895918115861830975622) (lf 864776899690758172) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466519) (lf 9372080982320913285148) (lf 1466519) (lf 1466519)) (node (lf 140202833862815) (lf 120955406614536) (lf 140202833862815) (lf 140202833862815)) (lf 139105067180253)) (node (node (lf 88521223348365) (lf 138548666662936) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325103) (lf 900822192135553076) (lf 12819325103) (lf 12819325103)) (node (lf 128108608413863) (lf 9445804899425009385484) (lf 128108608413863) (lf 128108608413863)) (lf 3252619))) (node (node (node (lf 10134560903) (lf 3162439) (lf 10134560903) (lf 10134560903)) (node (lf 3154452519) (lf 138550948364346) (lf 3154452519) (lf 3154452519)) (node (lf 6375989263) (lf 16577052686) (lf 6375989263) (lf 6375989263)) (node (lf 131407411994799) (lf 108861986488346) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 855780697969049742) (lf 6862900449926877265948) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16846151899) (lf 17180917811) (lf 16846151899) (lf 16846151899)) (node (lf 1040503) (lf 129755660517446) (lf 1040503) (lf 1040503))) (node (node (lf 828750302635278484) (lf 1135014319756378152) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526453) (lf 1135001675372658728) (lf 12953526453) (lf 12953526453)) (node (lf 1585337444088905760) (lf 78074720927756) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 141304358887647)) (node (node (lf 52229017165847) (lf 139648446742556) (lf 52229017165847) (lf 52229017165847)) (node (lf 106115288670369) (lf 9298276011418640646208) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129454227497) (lf 6493974567954688507918) (lf 62129454227497) (lf 62129454227497)) (lf 3326221))) (node (node (node (lf 92919001325703) (lf 3178845) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288670217) (lf 14227996756) (lf 3288670217) (lf 3288670217)) (node (lf 13826097352) (lf 16577151002) (lf 13826097352) (lf 13826097352)) (node (lf 70926084186217) (lf 8707863086577828479002) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 99516339626131) (lf 11678081070) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783085) (lf 7084360458003596869660) (lf 106114751783085) (lf 106114751783085)) (node (lf 12839492374438441811996) (lf 1112519965682810988) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445854497302812360888) (lf 130856782774366) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6862900449933387776138) (lf 107215269527616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001528610971) (lf 95669055258670) (lf 138001528610971) (lf 138001528610971)) (node (lf 15369789603) (lf 8559982881516640485388) (lf 15369789603) (lf 15369789603)) (lf 70927023808609)) (node (node (lf 87421577519247) (lf 105564391079976) (lf 87421577519247) (lf 87421577519247)) (node (lf 21744091220) (lf 9298185950421209350228) (lf 21744091220) (lf 21744091220)) (node (lf 1049465172316979368) (lf 127552879132686) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3522841))) (node (node (node (lf 2195469) (lf 3408231) (lf 2195469) (lf 2195469)) (node (lf 1044936280432255112) (lf 138553901154406) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 7852433429) (lf 1112519960582537248) (lf 7852433429) (lf 7852433429)) (node (lf 2007251) (lf 127554087092256) (lf 2007251) (lf 2007251))) (node (node (lf 7822230220957885309060) (lf 15301959780) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 434197) (lf 8412724189696705167388) (lf 434197) (lf 434197)) (node (lf 9298154428528259072156) (lf 5903624711100845686792) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114816699) (lf 8781713156148537688168) (lf 17114816699) (lf 17114816699))) (node (node (lf 18143888187405) (lf 136352529055856) (lf 18143888187405) (lf 18143888187405)) (node (lf 1423205656265441308) (lf 139651399909502) (lf 1423205656265441308) (lf 1423205656265441308)) (node (lf 130307766132963) (lf 8560181039900245147660) (lf 130307766132963) (lf 130307766132963)) (lf 141304359002305)) (node (node (lf 53328528793625) (lf 15436447846) (lf 53328528793625) (lf 53328528793625)) (node (lf 15638012041) (lf 1144052852273938544) (lf 15638012041) (lf 15638012041)) (node (lf 16846282987) (lf 8559982885914686996500) (lf 16846282987) (lf 16846282987)) (lf 3326245))))) (node (node (node (node (node (lf 1138821) (lf 3260715) (lf 1138821) (lf 1138821)) (node (lf 10625612834976808796184) (lf 98967723868206) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 181426532859982) (lf 720650710592782344) (lf 181426532859982) (lf 181426532859982)) (node (lf 68727060930661) (lf 9445453623052120358932) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 918828891447050372) (lf 3195245) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 163834346553390) (lf 138555109113976) (lf 163834346553390) (lf 163834346553390)) (node (lf 120960574963860) (lf 990888681219186736) (lf 120960574963860) (lf 120960574963860)) (node (lf 2023603) (lf 8707854082677108604960) (lf 2023603) (lf 2023603))) (node (node (lf 5838725143) (lf 16644137080) (lf 5838725143) (lf 5838725143)) (node (lf 1098979476296319124) (lf 1026906484464451612) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332690001951) (lf 7305604282303086018568) (lf 53332690001951) (lf 53332690001951)) (lf 70926889607261)) (node (node (lf 6241394717) (lf 1144052856904466556) (lf 6241394717) (lf 6241394717)) (node (lf 4362592303) (lf 1144031964640034902) (lf 4362592303) (lf 4362592303)) (node (lf 134155989721314) (lf 129751768203276) (lf 134155989721314) (lf 134155989721314)) (lf 141304224751809))) (node (node (node (lf 10000343173) (lf 3326269) (lf 10000343173) (lf 10000343173)) (node (lf 1008911880453079196) (lf 12080513076) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1810637) (lf 1112510063635562508) (lf 1810637) (lf 1810637)) (node (lf 1957999) (lf 9445804903823055896596) (lf 1957999) (lf 1957999))) (node (node (lf 927837191354310794) (lf 3252619) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4228243471) (lf 837753101091291160) (lf 4228243471) (lf 4228243471)) (node (lf 6241869851) (lf 16577708126) (lf 6241869851) (lf 6241869851)) (node (lf 16980582645) (lf 8191345257408394657840) (lf 16980582645) (lf 16980582645))) (node (node (lf 31338296188949) (lf 1008913529384468508) (lf 31338296188949) (lf 31338296188949)) (node (lf 2023591) (lf 1144008873956327454) (lf 2023591) (lf 2023591)) (node (lf 9371954918371161194654) (lf 140746616209416) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445872513900345131228)) (node (node (lf 8117288054694580748428) (lf 95667980976156) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17114325151) (lf 9372062981116543303732) (lf 17114325151) (lf 17114325151)) (node (lf 9076843046387410583718) (lf 8117234003248553295886) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178761))) (node (node (node (lf 13355835527) (lf 3162443) (lf 13355835527) (lf 13355835527)) (node (lf 11342766215) (lf 123158187999296) (lf 11342766215) (lf 11342766215)) (node (lf 1695887) (lf 16577101844) (lf 1695887) (lf 1695887)) (node (lf 1144045712696983726) (lf 122056126218266) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46730922074131) (lf 3473791) (lf 46730922074131) (lf 46730922074131)) (node (lf 1071961176664227982) (lf 9371657643955939688476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810525) (lf 1044956066809086003) (lf 1810525) (lf 1810525)) (node (lf 2023655) (lf 9445723866517553774662) (lf 2023655) (lf 2023655))) (node (node (lf 32437673631771) (lf 878304193998700596) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526425) (lf 1117002670025932840) (lf 12953526425) (lf 12953526425)) (node (lf 15101321377) (lf 7305577262904345001996) (lf 15101321377) (lf 15101321377)) (lf 9445881521099734106334)) (node (node (lf 52228882915343) (lf 117658348077086) (lf 52228882915343) (lf 52228882915343)) (node (lf 1153027620231119024) (lf 125357748256868) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108608659657) (lf 8560009904213916385294) (lf 128108608659657) (lf 128108608659657)) (lf 3293455))) (node (node (node (lf 110512261243017) (lf 3342685) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678582280) (lf 138552827412566) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5704933395) (lf 1112516661644951578) (lf 5704933395) (lf 5704933395)) (node (lf 13577312605488510992432) (lf 7305703374689027883040) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 117108257235077) (lf 13087752250) (lf 117108257235077) (lf 117108257235077)) (node (lf 105564995961000) (lf 837755300114546716) (lf 105564995961000) (lf 105564995961000)) (node (lf 139103322218709) (lf 76974940848136) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523849851) (lf 130857722298476) (lf 8523849851) (lf 8523849851))) (node (node (lf 1286173) (lf 138551888470140) (lf 1286173) (lf 1286173)) (node (lf 4362559541) (lf 1135006073687605300) (lf 4362559541) (lf 4362559541)) (node (lf 1876069) (lf 8117288045344570212364) (lf 1876069) (lf 1876069)) (lf 70926889590897)) (node (node (lf 122606218043535) (lf 136350717116456) (lf 122606218043535) (lf 122606218043535)) (node (lf 1468229559387742214) (lf 1135030259722092640) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7449976939) (lf 8707854072781503954958) (lf 7449976939) (lf 7449976939)) (lf 3293467)))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 1138823) (lf 1138823)) (node (lf 88521357631641) (lf 116559910174766) (lf 88521357631641) (lf 88521357631641)) (node (lf 1925325) (lf 9127780360) (lf 1925325) (lf 1925325)) (node (lf 1639378441399517284) (lf 120956211920916) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 25840603750407) (lf 3342701) (lf 25840603750407) (lf 25840603750407)) (node (lf 129754184654988) (lf 7084261376612771282968) (lf 129754184654988) (lf 129754184654988)) (node (lf 52232641372183) (lf 13288529990) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 9445777888822361391136) (lf 1859795) (lf 1859795))) (node (node (lf 10268893319) (lf 17046790270) (lf 10268893319) (lf 10268893319)) (node (lf 1515699) (lf 1035913683719208988) (lf 1515699) (lf 1515699)) (node (lf 69825364418591) (lf 7305631303900850290696) (lf 69825364418591) (lf 69825364418591)) (lf 8658067565)) (node (node (lf 6241361933) (lf 11543969816) (lf 6241361933) (lf 6241361933)) (node (lf 8523341883) (lf 1144037462198173792) (lf 8523341883) (lf 8523341883)) (node (lf 61029942616135) (lf 8560280119092047478796) (lf 61029942616135) (lf 61029942616135)) (lf 1157564759124410560))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1006706695) (lf 1006706695)) (node (lf 6778429481) (lf 105565599039546) (lf 6778429481) (lf 6778429481)) (node (lf 14832738445) (lf 1112516660705427468) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574767) (lf 8560009910810986151962) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 97318524477583) (lf 8486529178191163850776) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586587) (lf 15839158380) (lf 6107586587) (lf 6107586587)) (node (lf 16980549861) (lf 8560289146082511536176) (lf 16980549861) (lf 16980549861))) (node (node (lf 84122774184073) (lf 837756401438113822) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825639465) (lf 864777997390446622) (lf 3825639465) (lf 3825639465)) (node (lf 1843297) (lf 8707908112678497615880) (lf 1843297) (lf 1843297)) (lf 1139548161054703836)) (node (node (lf 990879889489035404) (lf 116558702215196) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8657575985) (lf 9371900858127027437632) (lf 8657575985) (lf 8657575985)) (node (lf 62129454243941) (lf 5903651735997144842254) (lf 62129454243941) (lf 62129454243941)) (lf 3293449))) (node (node (node (lf 1122313) (lf 3293515) (lf 1122313) (lf 1122313)) (node (lf 11745419399) (lf 136352327729216) (lf 11745419399) (lf 11745419399)) (node (lf 16040845519) (lf 1112511163684077588) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 140747824168986) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 46732801187861) (lf 13087506460) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446953) (lf 810742501396086812) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332555767837) (lf 1062971569863491678) (lf 53332555767837) (lf 53332555767837)) (node (lf 113643749955258445950943288) (lf 122060555403356) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10404369013426501156891) (lf 1135014320561684532) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711622809) (lf 1026913081534218280) (lf 16711622809) (lf 16711622809)) (node (lf 141302345474209) (lf 9445399575458545303564) (lf 141302345474209) (lf 141302345474209)) (lf 9408965512754617893054)) (node (node (lf 105014166282395) (lf 136350046027806) (lf 105014166282395) (lf 105014166282395)) (node (lf 1153027619828400288) (lf 136352864600176) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 128108608430249) (lf 8191147080333092323342) (lf 128108608430249) (lf 128108608430249)) (lf 3178773))) (node (node (node (lf 900812294652502150) (lf 3318163) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 128105521225897) (lf 138553498501216) (lf 128105521225897) (lf 128105521225897)) (node (lf 14430134419) (lf 16577200160) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 108862389141536) (lf 958563) (lf 958563))) (node (node (lf 117110136348821) (lf 1638595) (lf 117110136348821) (lf 117110136348821)) (node (lf 483379) (lf 7822284264148849655836) (lf 483379) (lf 483379)) (node (lf 139103322218653) (lf 5903597689503081414664) (lf 139103322218653) (lf 139103322218653)) (node (lf 8255266875) (lf 8707908158857985982556) (lf 8255266875) (lf 8255266875))) (node (node (lf 51129505521691) (lf 1035953271707844708) (lf 51129505521691) (lf 51129505521691)) (node (lf 8389091381) (lf 1135009372222488634) (lf 8389091381) (lf 8389091381)) (node (lf 7315726437) (lf 8781370831999322030092) (lf 7315726437) (lf 7315726437)) (lf 70926889525313)) (node (node (lf 8191210140627843104918) (lf 12081004596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486466157489772093634) (lf 9372081019704308629600) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8255299691) (lf 8781650056275731136526) (lf 8255299691) (lf 8255299691)) (lf 3211553)))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 1204363) (lf 1204363)) (node (lf 123705863954585) (lf 136351119769646) (lf 123705863954585) (lf 123705863954585)) (node (lf 1925327) (lf 1071931485487259656) (lf 1925327) (lf 1925327)) (node (lf 139104127639725) (lf 130851816718356) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1216014783430770703) (lf 3342703) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1433647) (lf 810742501127651352) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951430) (lf 1044943972181000243) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 108863462883376) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 878294296783290396) (lf 10671546503) (lf 10671546503)) (node (lf 2023609) (lf 1144000075715706908) (lf 2023609) (lf 2023609)) (node (lf 123710025195679) (lf 8117360100739585015816) (lf 123710025195679) (lf 123710025195679)) (lf 114852675792889672658419804)) (node (node (lf 86322065875085) (lf 116558433779736) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575599) (lf 1144050656337707128) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777123) (lf 8707908114877520871436) (lf 131407277777123) (lf 131407277777123)) (lf 3162371))) (node (node (node (lf 4764852231) (lf 3260741) (lf 4764852231) (lf 4764852231)) (node (lf 19596607540) (lf 126456320278586) (lf 19596607540) (lf 19596607540)) (node (lf 7449731143) (lf 9529876494) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332567834702) (lf 96767358402586) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 131403519221903) (lf 9371981900930087698456) (lf 131403519221903) (lf 131403519221903)) (node (lf 16846135515) (lf 15973376110) (lf 16846135515) (lf 16846135515)) (node (lf 16443547829) (lf 120959567364166) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715094446217) (lf 1035935127954047016) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825541145) (lf 864785697729937448) (lf 3825541145) (lf 3825541145)) (node (lf 70925010313249) (lf 5682236762817187397644) (lf 70925010313249) (lf 70925010313249)) (lf 115457138711704186634747966)) (node (node (lf 34636831121435) (lf 10469900316) (lf 34636831121435) (lf 34636831121435)) (node (lf 106115691323553) (lf 9371954901322555981888) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129454243881) (lf 8191048001141289992206) (lf 62129454243881) (lf 62129454243881)) (lf 3244301))) (node (node (node (lf 145138219294726) (lf 3359063) (lf 145138219294726) (lf 145138219294726)) (node (lf 1384489) (lf 16913072252) (lf 1384489) (lf 1384489)) (node (lf 15101173961) (lf 10335182874) (lf 15101173961) (lf 15101173961)) (node (lf 70926084202601) (lf 8781641055673546145818) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10182981059645553180693) (lf 13087604776) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 1369155863667154990) (lf 1135001674567352348) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 12839366271999406669852) (lf 1071984266676387944) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 136905641238713) (lf 140752253354076) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 120407194837147) (lf 107214866874426) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341787) (lf 1035920280788975656) (lf 4228341787) (lf 4228341787)) (node (lf 7181475939) (lf 84671790792716) (lf 7181475939) (lf 7181475939)) (lf 70927023841377)) (node (node (lf 105014166282383) (lf 95668786282536) (lf 105014166282383) (lf 105014166282383)) (node (lf 21744091220) (lf 1144050658216755320) (lf 21744091220) (lf 21744091220)) (node (lf 136904835670185) (lf 8117459183229922230286) (lf 136904835670185) (lf 136904835670185)) (lf 3227927))) (node (node (node (lf 1269899) (lf 3514795) (lf 1269899) (lf 1269899)) (node (lf 1044931881915957384) (lf 136354743648356) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5704933397) (lf 1062947929088426016) (lf 5704933397) (lf 5704933397)) (node (lf 2023669) (lf 9445624766435030515744) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957885309074) (lf 14362894422) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466531) (lf 9150539909450900865052) (lf 1466531) (lf 1466531)) (node (lf 8265136760400524181660) (lf 8190993954647226564616) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980598971) (lf 8707908159957497610334) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946378253) (lf 1144039662764933220) (lf 1946378253) (lf 1946378253)) (node (lf 8389140509) (lf 125357748748388) (lf 8389140509) (lf 8389140509)) (node (lf 7852630117) (lf 8781442889593360089100) (lf 7852630117) (lf 7852630117)) (lf 70926620958785)) (node (node (lf 1318945) (lf 14362706006) (lf 1318945) (lf 1318945)) (node (lf 15638012103) (lf 1117019159479058534) (lf 15638012103) (lf 15638012103)) (node (lf 15906726115) (lf 84672327663636) (lf 15906726115) (lf 15906726115)) (lf 3227941)))) (node (node (node (node (lf 1597587) (lf 3522871) (lf 1597587) (lf 1597587)) (node (lf 123708011454621) (lf 105565196386356) (lf 123708011454621) (lf 123708011454621)) (node (lf 1925339) (lf 1112477078286237708) (lf 1925339) (lf 1925339)) (node (lf 1135037413930598572) (lf 9445732846229017837588) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 113811198828687) (lf 3482023) (lf 113811198828687) (lf 113811198828687)) (node (lf 26941189316623) (lf 1135001674298916888) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798001593970114710) (lf 14765416540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131061) (lf 127555160834096) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 954848892238331932) (lf 1253401) (lf 1253401)) (node (lf 1564839) (lf 109962706796574) (lf 1564839) (lf 1564839)) (node (lf 140202699612375) (lf 122054918258696) (lf 140202699612375) (lf 140202699612375)) (lf 141304224719085)) (node (node (lf 121506840682645) (lf 139648178307096) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819325087) (lf 7822284277342989189172) (lf 12819325087) (lf 12819325087)) (node (lf 131407143526599) (lf 5682263785514463297550) (lf 131407143526599) (lf 131407143526599)) (lf 3293443))) (node (node (node (lf 11208302727) (lf 3211591) (lf 11208302727) (lf 11208302727)) (node (lf 6912548903) (lf 139650460008506) (lf 6912548903) (lf 6912548903)) (node (lf 7449731087) (lf 1044933529370951694) (lf 7449731087) (lf 7449731087)) (node (lf 140203773485231) (lf 8191246166121964421146) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161240211) (lf 3539325) (lf 14161240211) (lf 14161240211)) (node (lf 1071961176731410598) (lf 7895918118056491204636) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967070875) (lf 17181335680) (lf 14967070875) (lf 14967070875)) (node (lf 974951) (lf 130855172161606) (lf 974951) (lf 974951))) (node (node (lf 828746454143238280) (lf 1144021519011135528) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416622761) (lf 7084387486198430908456) (lf 12416622761) (lf 12416622761)) (node (lf 15101321437) (lf 8559928838321111941132) (lf 15101321437) (lf 15101321437)) (lf 141304358887615)) (node (node (lf 34636831121423) (lf 11544018974) (lf 34636831121423) (lf 34636831121423)) (node (lf 141300197695665) (lf 1026937276695609428) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500738601) (lf 7305631307199385174030) (lf 66527500738601) (lf 66527500738601)) (lf 3162383))) (node (node (node (lf 110511187370119) (lf 3195229) (lf 110511187370119) (lf 110511187370119)) (node (lf 7046832169) (lf 136353669906516) (lf 7046832169) (lf 7046832169)) (node (lf 15034073292) (lf 990876586591281178) (lf 15034073292) (lf 15034073292)) (node (lf 62129722695729) (lf 8781650062872800903194) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 86321931657349) (lf 13087653934) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751783081) (lf 900818891990007836) (lf 106114751783081) (lf 106114751783081)) (node (lf 123709890978005) (lf 1153051258992459884) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153058410315284664) (lf 140752387571806) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043492070650799079562) (lf 1135014321366990912) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466155454618) (lf 837768498280611892) (lf 104466155454618) (lf 104466155454618)) (node (lf 15772475619) (lf 8707556834106585333772) (lf 15772475619) (lf 15772475619)) (lf 70927023808577)) (node (node (lf 122606218076311) (lf 116559507521576) (lf 122606218076311) (lf 122606218076311)) (node (lf 1630279) (lf 1035944470044786772) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 129751902421006) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162395))) (node (node (node (lf 17985404941) (lf 3424615) (lf 17985404941) (lf 17985404941)) (node (lf 19998916654) (lf 139653412798566) (lf 19998916654) (lf 19998916654)) (node (lf 12544308438262509879316) (lf 1153057305031344160) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007219) (lf 129753110380576) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 15302418532) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 1008892085954936860) (lf 134702591025301) (lf 134702591025301)) (node (lf 9298167940976408625308) (lf 81372987424776) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16846250171) (lf 9445795942803289505896) (lf 16846250171) (lf 16846250171))) (node (node (lf 2214830101) (lf 138551552344176) (lf 2214830101) (lf 2214830101)) (node (lf 1423205655862738972) (lf 1026937274816561236) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 134706081112293) (lf 9445624755439914237964) (lf 134706081112293) (lf 134706081112293)) (lf 141304358969569)) (node (node (lf 53330676293663) (lf 1409136) (lf 53330676293663) (lf 53330676293663)) (node (lf 127556839325832) (lf 135799215906830) (lf 127556839325832) (lf 127556839325832)) (node (lf 1126030764565946594) (lf 9445426601454356086804) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3457321))))))
set_option maxRecDepth 524288 in
private def p33974 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa830c0b9097e057a82fc1a10109417636486c50a59416e2068409164b1b243628522963f2c7c1f48b24a0b30c6c34885a4a0af1664324488391060f6a82ac07b0f661ed445b88b90fbe1ea40a6800100ad414e0b59041015e403a3f2c8930fc9414639e8528a08b411403e504f8e2a063c826c60d20973ca403f504987760f04195504785f20bdc01150459e5218327cfc2651f3d20564378814a087005c0048431011541060be807aa07f01b4035834b027940f60e981d7065540ee11f8f04a0730204794860a911b21bc446452b86960502293c52b082a149a81bc11509313f7e36283a11fbd1d2e362874a86070bd418150358dce1af43aa862f0e6d40ce03b835f85ea0d7a2c5c4110832117a151c2a30b1540c62ba8f76a05f01543dfc7bf116e1e9a816c07700ea40ae18a831103e9227e44f890690a32144203435f873e0d7a814c39b078d1b7e36186de9f571b0c7d5502780fa1edc02b87ab914e1eaa371c6c30dc5407e15e82510c893fbe21084190a52407c29148c19fde2302443c8b9110d3d6e3618f5aa00f01dc03a9006a04b0ec47525023869e3d6a810c1a71225407e03b8075073204640f5498587320f124c0c7530ece26024bdc9850eaa25ea80ec315062207aa80dc8c31181406625681c70299405e19083cca02b02bc0a650138f8220ce45c8832a0233edc1ed500f829a403679887b2a017402c03d4fab8bae3eaa805c3d920131ef4414883aa00f0e8c15e832503d5401642088a70f85400e46881fb119135a61d182bc83f323340fc88d09a7301dc03a80731ad235440e38d38a00301dc7e34fff91d2241c3af890e9ffb09242d34ff9872e3fe27fdc57d0d293f6e361834d1fb53fe612282df05793fde12282c69feb1a2c3954ff3874a19227f8c6bb0d3a3c7c36988579fde215a78ac18d1ab137ee1d08f149beb1b14378874683f307e44744d4d80ee01cc6fa8ff11a9a05ac6fd4ff180ee01d40e081b91b3d214e45e88529c0b01dc039821f03490c16179833d0d660c126fac07700ea368470281c71be9205e18686d3102e3fbe46188a89fd30ce435d8fe8913f242c3b588e88fff227c3ff4fed80ee01d428e81ec9e2b01dc17a8f14915b22bc4564feb8d5e1caa184c2f30611228603b82f511413fa613386d31fcf1ffc44f88b083e30bcc19e830483db07b419081f09fcb05d46a84fe38f6a22e43f7482d8d661caa3d1c7a3105922861ca835e8dbb1b0c35683430db91e963d288a10ce93f862ac85a69fbf1bf43a54fdd8f4a205c186487b918621ea7a3c12b061a3d1c3ec4fdb8d4e1b7244ec89f11393f660c28df49faf1a341954fd582f205ac7014fd385ea1b1437e86949fa30bcc181430785e60c1a7e7c8c310ad0b0e378874885830b0418f82c29f9b034c41b87d391261f4a7e5c46909113f2625c815e8e630bd41b0868106550c0617983008e5b1cc433c872c9f8f0bd437b83649f8b1b0c3548fa89f4b1abc39786890b052fee17a835e90571ac4397458b870e0ed41868f47105516163618fa4879f1b1c12685610b49050e2c2867b0b1504ee0a1831502750f2e1e7831107952fe6188831f04f12eee5dd8bf90eb22fea7e1c78307361d2a7e0c141027e3efe0ce8fbc81c7038c7dec073005202127ddc14103b60caa7dcc3bf07720caa441c8390b861e863d088829f6f222441ac8a710693ed618f83c69f6710bc01481a3010920361a486e2855b0ab4186880d115e206a1f9c3d107e53ec63618fab869a1b8a245cfab06421d32243c4870cfa122a7d7c6790d1612127d6c11102813eae36284990d161d1a13ec2490b5109de13b831304f93ea61a686e09f4f0d3c3714fa5869e1b827d1c07501493e8635486da9f3f01f416a8f9d8f6a22e44084f9b80ea028c052806d00d604641d1834b1e2d3e6632f84629e4f01cc7934f97916e20027cac7b310620f64239808102ce13f27c9c56f07b53e460928e189f1f063c38a8f8d80fe3e2e26c8f898f723e1e44988629f0b06d47c1c0370872024a7c0c57907b53dfe130805690131e844044f7d8bea10927bdc34504e53de61ed879d8f3a20d27bbc3db046e3dd641c87fb90de1fea7b9c4bb0d293dc62228447058d3dbe2fa86209edb3cb414048039172200a7b5c0371ed30a8404a4f2d9e5a200a7b3c44708b93d9625f84249ec711143244f6184ba3d7e01980569ebb17c414e82809eb71a9c36f4f5984be3d5e2ba82348017004c0058f5584e201b27a9c34d04e53d46248867510b23d3e45e88a28fef08d43fb879d8f3a1edc03e483d916e20f27a6c7f511721ea27a5c6550c153d262f6860a9e8f230c40b4f45900222dc3d94f438ade3b927a0c03701293cfe2148f3d888a117278ec3a70de23c7279dc0951e73100c1404f378f663cd645b87be9e6704c41954f31916e1f7a797c7e11e5b22e43e04f2b85560a02794c88d10de1eea793c42b010d3c963db8f23914e1fda790c4470149118e2b8860a88c31184204846290eb21dc43a4f1f88ca124278ec6c50a3a1dec3a54f1b81b2037c0114f19889e193278bc6c704920caa78ac6fd06c53c4e22980a89e230d1c10d813c97ef1b143208b5b84a216aa5accb5b17ee16f45ac4b5b8b5e16cc5ad4f0f8b5e2f3a786c2490b493c2e08884989e1309bc135832a9e0f01241fa4f058aaa1652366c6bb0d99) (ReplayFast.packedGroup 6 0x44ee25187d6a273129c3eb51378b1e0f9289ac895108544ce05c815ea2630adc7d1512f9e120b9a82bc44b20ad44b6256900ea1cf00bc04950e5825a04d419550d7856e114c05350a7805e025284bc44d008e02a284ac0b901e909562cd8254a0ef14a4828c6fd07420d8281dc2a11e813f560e390191f7700040494f9b8b320fca78fc26904da0caa787c44d008e028a782c02f0f663cd404a4e5185ea43924c0c45120ed25ee0868fba918700ec7cd464f8d02193a24dc111093522f60b490a69177111484448b988a6439a45bc44f20f522be0c390d6914f113c84b48a5889e4142451c98112f521de35f903a90df05c47ea448b8d8a122a434c6bf1e09165635f859489231b04248485b8d823c7a368c6bb0da11b3e35d86ce8da71aec36947398d7a1ce239dc6bd0e751cde35e873690ab16c4787482f85ea4252414c4511ca11fae41787ea8fbb20bc3ee47cd915e1f32413c829104d202e414880a8ffb20a43fe47e990521fa23e4c8290f91206e45c881a800722e400147f591721fd2427c87710b5213643b8854909722f44514799917a1e62424c8bd117502d646180b4904b21bc4124109914e04223cdc8a70f35210645388408faf22dc3eb4797916e1e5a423c8b710d119d64528674880f2134203481d9096101a40dc849080d206642784068faf211c203430d903a0c323e6c81b06191f2e40c830c82131f5c08440b58f9602d23ccc7cd0169000e3cc80028f3f1e7c001479b8f36000a3cbc797000544ae03b807503d944a60c98085081a057a7a0c4391e81408e3619022a06b0e4c81a4ffd8d8e3ff281bc46f206d0b0e36282c29fc31b1c7f04fc38d8a3f0a7e4c0771f913e9e3618fa69f431b0c7d0480d8d8620327d4c6c31f5109f6363827c82c301dc0b0415d80ee05720b1c07702c5059603b816487eb0f441fa43ef87a20fba050c07501413c4e03a8f12815301d40544f0787a23c1a3a3c6c50e8d0d9617a83648e9f1b143a747498d8a1d220afc07702bd11c61e98470811301cc044408b80e6022a041c07301051b8636186e08db71b0c36d474d8d8a1d32060c2f90181169e36385a696b71b1c5ad45ab8d8e16aa2d1c6c70b453c363638f0c8b4b1b1c2d245a98d8e16a21f8c3d107e115961ea8564845b0bdc11640a380ea028a790c0751e41021e0398086810b01cc0424f0b8d923c2a24bc6c9092d127e364849e89331b2424c449d8d921272052c453014941663439058a24f111c8334fc58ba63f127d9c0731f65224e23984f690db224c436500f82e202bc8078080a24b20cc3d4512388961092880c4b722014486204841509ed447e157832a912b21bc44a50398bda40e288ec7350c75446e2299119856e192288bc5791ef144563d487c100aa024c08f81b10449443e01e910ea2270edc15a82e6a22316342ee510f807e0caa82fc073085e417a886c01100d1442e1ed8fb70c154246039842f034242423d8c8290f6144263da807a80e309c4037c06f000a01c2883c4270a96117a882c71509b13d3e18686751e9e2062141c4010505029603a804505720292881c1dd0655440625a8694a1ff06ac4d250fd869e1e4a87dc8090fcd207e186882f103d1f8645c87e0a1f3178c2f085590b55394603a84bf03c6394287bc7a90f6b22e43da50f587a61092879d0f302f606346cf50f39b4e05cc6da506180ee4182431c863112620da861c4b309ed3946861815e9b1b39446c6817b1ab539460bb818f1ca143c637d874aa1df1c5430650ab84ca01f47ce82d8900342ac40050ed9f3a0b5a875c0f9035943a601d802700d1439e39f82bb0c95439684a84faa1a30e6486881f2a1bf0eb486f50e3879626aa1b1c2f5073e0d8a6a8cd51030605b40c38d589aa3438c0c7817b1aa1438e6b381771c5943863888ed2a1bf0d54517464f8d1217f42d3864ea1bb10ac22f50db94a6291c3ae8a4ea1b30a3479350d788021c4486ac53709b1434e17a8362a1a30c541e250a38d2a428c1ea8424a19f097c16950cd875a0b5a43fc8af10fd432e3c8872f0d4e1e4a864c6d90655431e1328f5e9147228c33a50c58052065c05c80faa187004405150c1852e06c405350bf9e62208283ec16d20f942f61289048a17715bc7bc50b9821a40fa85bc015084942d644288b710020a02859c321078942c623190118ade4042857c0d50fa3229c3e850ad815e0542439c8ad10e51f7e3ef90ab916e20c2840c53f210142a612282bea0ef01d482e8525014611a483b436185ea0d82841c42f00e6420a853c125202a081c852c7df116e1fb2851c5fd0bf61a52053c075014d42861d6820a85070a0c1aa88070fca053a84fc0af01a14276213854d08b5426e2a3845ea107068484150518a92414284cc67b0d121cba84bc73d0c95425637b8360a1270f5434a5091804a0212847c3470789423629884d88507100c141508b9f2e221280ac401202942262a8845ea10f04cc0355085884e153422f449b826a0cac349849aa1070a340445081884e117a83fc03b1f4541f61aa837ca0f7151422f48239126208a3dec8290f791fc644987f0a0f3200445b880e90bf22e442f50778086126a83ac527097641ce364849aa0e319fc397506f9f0e1362141c355050541b63588728a0cb01cc832506b830e1362834c07701723f22833c07520cb00ec05150638306)) (q (ReplayFast.packedGroup 6 0x3f22045c0290346022a98bc4bf032e44ca98ac18500f54c4e0d09230a62312e40b1518d889e4632987d1870f4d4c360c881d122654c2e36185daa433189431086f32431484625f9210a61311440ec80a2a60f107c30e53058d1e17fa981c3c305d11ff63fe888ea58f21342f392c6a6031e643e552ff84c21fda97ec03324b94bee4178164a5f31eec3d987fb107a0f942db85af04694bde3058f2900f94bd60b3822aa34f02bc8d352f39e6a203a978c43d0382025a977c34102794bb625f81f2a5d7200414252e98f922142809c43921ce404c1ed506183c64182973c6b71fa14b9694082db021a43a2971c80525c33c8c11a52d9a5b20f6a96fd1ab02a1499e14b9266a40b481428852dd8cbe42c296dc11f01f14b462f392d1250d4b667ba8234a5af447c0f3c1e701454b560008052a5a7156434a52d1911a2062967c81f11694b362bc83dca59717b43eb52c99f5e0d82963c84110394b162f6881aa58741941d1907ea58311440f49064a57f144424683f0a57b0a8404b52bb8bda0a0295cc1632482057a461c44d00820fcc46183f09ed310fc7b452b7885e066c04252b588f6473c43191a2a5671c3429b84dca5630cc436752af85563d02956c325057d4aae8cd8f751eb14aa640083daa4db49b47e452a7906e20ec3e987b1254e034a94fc033253d4a9e0008054a54b02bc92f46fd8dfa0e843a452a387560b9a950c02f253f48dc89291cea53b0e7c0b1529b88a2078c83252998512021a94bc2ab22fd4a56019884d232648da203cf87080d4a4e8d1924925231f24433528f85563cac7968f40a49b00bc926528d805e48dc3d487a70fc23cd492650b9a17201aa945c1b521cd4a26126856104594a1e2bc8f4aa50300ec88f8f1f25014a162f384a10fad4a0e1959281826e43a293fc11909393d2e2f38f4aa4fb1ef48204f998bda3e6293dc4ad24f310ec3eb511f8146447c7d15277873a0d8293ac4812435447e1d1911ea4e711bc83951a38a66468a938c19924df02e40b1526d83c249ae21281630dfe0d82934c4b309e9499e0d880a8a4cb0bfc1955263895a414a930c31103dd497e0dc84ad029949760be91e9246d496e1f283e7086a124289bc5f10501440e22980a2909b10dc89b44b183c2440a257c4af096211fc33ac84d0ce92166232849108fe214c42c5259a0a214b292bc137221d49567968096a4670f4491952538fe21f12928c04b0655492621e9248a49f04ec4c4524d836a405680a8092a49702bc06952498382024a923c037087206d40b59109a212024a922c5e70c5a182a921c5f51ecb01dc7b25241873e20ba91fc2611ebd48f60178054a47715bc91cd21d00f548de09280549f37112c7cd4f3b85363cea1adc02501090d5e1ab835b1e9d031611880c50f3548d62cc85dca46717d4891523188620a240445009a01244f2917c7d30f7148b63918f5aa3fb1ab48fe522ba3c23d02914c34504e9489e21e81c7012d489607986b901e9419e0ec845120cd488e2a784faa4430cfc7e8513188a644c290fc5751ef1487680483daa43717e490cc5f70d29485e07980f5242b1ae47e852138d6e0c22908c1d102bd483e0578171203148361f282970b1a1922795c5f11e55482e3de8850a413440434a85f90849481e2b383daa40b206c43552038d1e12628ccc4372331480612b8056a0af17d482b51ffa2be1efc02951df887a477a8fec3430dbd47ee8f28f5e81fb0f948028f4081ef03f400480f6a3f3097481351f784c2466c8fad12500ad47ce2608694a3e3435c15b80a503ae074c81e8f09077a0b9a87ac42d0c3a1c9438e910121ea1a528f7c1cd22a147b61ce882ea3d705e40a751e9a1ee01ea8f3cf6123cb43dc03e51e3831611ec80551e18f821ed403e51df838e024a8eecf352379476e23d80d2a3b318e444888031eb9475e78f8068a3ab10b4391861ca3a702048e8cf451eb9473e23d83d8a21344243e051cd8f2e45328e5c46d0a3e12628e4c7050c39471e7cb914ca38b1e543c991c38de21d3a8e0c3a10dfa1d3a7fdc57f1ff546fe2ac85a4a37b0a6c7a04f399e72429a8ddc43f0556429a8dcc409082e18828dbc081236b3d1414051b38146010c19551b19e461edc04051af88d212628d6c7d301a9457e21f915ea3571f9420351a984ca015c89283d8a34f12b442887e9029946962538150a347128c26b4f3382723cca8d0c83b233f1ef403d519d811e052a8ccc5752331466e2ba83daa3330f6c2c78831107a0f928cbd109107d4656358872aa32720f43d3517da2fa462a85ac579216a183a8c8c04100d5463e4048280a31b1cf4291518b815e05d40a651898226045c01151879e6a024a8c2c7e50f8a024a8c1c1cf02c646061b0882f0d1619e424484fca2ff3db404c517d8fbe44f28bdc01100d545e63478588a2ef16641f74f65889e3d928bac041004545ce38686610c1945c62b38234a2df17b414d8280a2db1adc8b5c3411fa145a62048084a2cf00140515161a2c20a028b2c85d09ad458e3058fb7227945864058850a2bf00bc7b4515d883e19128adc29305d145663a7878ea2af0f0c1145155909621f28a9c5bd00ad45460c89132a29f1a2c839514d8f6601fa8a5c2b306c145262518850a28f129c0a7514587860b9a8a1c18b0101450620284d8a12b064484a513f897e229289ec47b07b9) (q (ReplayFast.packedGroup 6 0x51846c0817b28cb510407088cca8c351040709460a8c71084208854d09ed51860bb88cca8bf05ac0da8912a8bb51746e081b91bb551760e381b51cf54ede23d8e4492d30d049db491f923e133c2688968923f247c266892aa8b720d440e545987a20f4c9ed48fb91f623e401154578ef23d6a9bec3490f0240a2894c1cd032644a404280110812028a85cc3a300d601b49be90b9026e09141955455804e04f27cec2d91f3a01fa802d005109950ae7d38fb100dd1446a15851090e31f244385019838e40647978ba8a8a73eac7d38068a8a3025c97982d6a89f097416c40b18162040c0a6544d808e008aa25c1971f79511e8af82a1288d22f60b981b5075a049445e53d1887a4f42a24d40f288f4bcc16a48bd917a081c92990e6a88b10ac7df5443894e43061aa90c09ca339440b15421875e508222dc54708b551061a08300a87f0104036543d806e2132a1dc36b041550e63458679091106ee15b9336806b00d40dd8092a86f02e48a884c11f92489424280f4a86b004c1e783f2a86710dc1f248979016225aa18c44107f250be02083f2a85b15642d1542b90e21f24049542990123caaa13c11f0a5e08a2a12c03b1e41508e0128f26a32700cc7af919310995086388837ca83f1f9ca0ec8090509506e1aa817b02a15066217819b06b502f605e81cb02bd505e19f8300a82b061c8505413808e3e6aa08c0b7025e03e2a07c29b012918de2f88636a81b1144051540b84263c3a990c40d2641502622083fea80f1c542f3904ca80b0bbc1c6881ea80707045bd41bf837e439a9b8c43926e150061fb84590a3245da9ffc42908b94ff62f692dca41b00dc79a883d241a025240cc5ed06aa20649c6c80926b144160c3853309464412860cf311f2e053c860827ea2ab15542b785eb22aa21a295fc4a3108e3cd42999249038200b495f5371907a3cd401b9371012612349c651f7805e47da1f2c03307c94fee29f845a9127059c44953f987b2135643184d4a7ef028c1148043008a41229fac839111a18229f9c46927e3046424c53ef88564daa81fc06b07e2044481f53ed830a3e329f5d19f10cd11c605f8470a7d310a42a28458a7cf07647875387a70e01fa42dc10710b54f9619886d0a4a310ac1ad40498092494298ec19b26394f8e7ea87b2a247078c0b246378e6a18da817c8b50da52e7e019805495bb119423f4a8d873207bc18a83c8819f2b7406780cb01922e7a067c0cf15192aa61e89122902f16fc12d8816954740bc87340cf9546033c55453e182d601ea9efc047089a0fc28bbc44b22ed4f761a383c8a7b7044483953d986420c440a053d7845e0e029eacf9704fd4f4e21c937095df19fc33b903d224d2b765468add019a2bba9e8c1c721cd4f3e0c4807aa79b111c05153cb885e0684044530f888e447a5e6c69d0da12da628e8b47874e1d323e6c6bb0676040c3e6436996d20da4567836715a50da65b4836906da2d825a1cbcd168e16d45a14b7b805e4c3c02b4b7796f22ddc2dd8b7aa79302bc9dc8150a78f12641fa4b6995a22d7c1b98b6896df4f1c5ba8b6706ce2dba9e3d3c716d20dbc5b053c786d60dd45af53c58a0e21629dbc0e9276d042e087810b00454f0e017902f01294f0612f8b4e9fab3cc479a843d1fa908e612f82fd04714efe8d08f80a77b0f6c7ba8238a77715f488053b98fca1ee404053b78d720c1a9dac1130045365e2bc8d96a7671c8435a84f8a76300bc04853af861e1b825d4c0370872026254fc37906da2ea254eca9f153a181c54d53ad883e103430e52b18d3e4ac29d5c8ad11354ea62dc8b0e979b17042db8bcca74f1e741ec53a5883e10549d1c6c70d8a19129d0c02f00ad4e7e02483f2809b0134823539d85ae4bcc7a0539b9e5e40629ccc5c71fc14e5e9cb9399178e16fc5e753998b7a17045e45397968a2d1c2dd8b40a72b1ecc03e5393888a11629c8c02f230f461c3d9538f83c6449a9c6c1b10a494e2e7dd814ca713062c8a193879f12135a9c2c833239d13fe01b83e489f313e420684fea7070e8c15f538188560212946c16925194dfe215845ca6fb045c086806aa6f73e1c26e5379804a4a629bbc44708b54dd60048084a6e70d2c13c5371806e0f8a9b7c71509b5462e253918aa6db218c26d536b87f2116a9b4c82710cd1fa63f48866a6cf04d41de822aa6cb0f649b1c86309ad4d860e680a2a6bf0734893535d88623ef28c1d18302bd4d6e3dd807ca6b317b4142535780660f8a9aac17900f549360928169015e034c3e78f351e6249328b4c02522d241fa94cc43125314d4e3a68747062219e436f53518bae3ea2312c69b0d99187e30f840f0c494d3e12885a49f871bc428c8fc2a69b12fc0b0534b8046411c125832aa6931bcc37a8424a68f0d3c0a0534587261cda9a1c5b110d14d0615d81d783ae029a99fc3fb00823e6a99ec42f034213da99dc7930f221a9c7d452f78ae24bda99cc21f07914cde023844d1f454cd63738736a66719e433e851909320c843a5436382aa0d8a998c5f50c454cbe378874aa65b10a422c508d89464232974c1c7095a4ba40494f198966113c21248438e7a3c622e1c5c30f42210a995c3a70e9d48662389218a653059c0405327a2aa1652992c7d7110a1832991c5f50c394a7694e9132a643107c310531f832a4c7625c84f6a637107c27b53198156) (ReplayFast.packedGroup 6 0x94020844107f240faa3dc449084951e6401916ea8ef057c20a80a2a8eb3c8c40254738852117a88ac02f222951c606d8022a8df1384212546d9e120ba2a35c02f249151a625184d8a5ff15d497f5467884a424e1e99092a3eb09948fa8f92a8cb4ab40f7526d833612e42158073088e4e04004800d24d94a960b492a4a49705a49255463914a1e9a863d1e5218d518625184350fad452e26180a72296190aa2fc6490c8e0e9c2fe93e58a3a1d2a986c4bf26192636092813b13194e4625184daa63b10f495f52df885e4c7296dc25d005e3cec02b52cfa39e04aa288c1c1087a14cc2518510a4ab10f40494f3b8f4e3cd43d488031e754836221845ea3d3085c035519d894649e2895c03b2261116e221845aa0330a8480c4a0d85822832326c21527b9191e32684170c8d40ce1aa85f125bd400e9c0844722cd190e05c815c8c7f18fc32184249fdf090431688689bf7108420c8fef042a14a26d7c69b0b7e0ce43674c5b871e316a487c103259d242e08c81f491f3041409548ed9e8a4aea472c6990b821b3a470c33d123123763c383491eb52336070813c919303840d248ab86aa36ba2a0c69f27c9082635386da83b7088417441d5874a1d320a4c39d0c9503360398d8900ee39340bb80771c9a01d46f080731b12033400080810f663cc41aa919d27a903361048d25019a14bc03b8e4d197601d46f080731b1232dc208841901021ecc79a8fd51dba15040a48e81036a024c21c88aa8293001c00788cd0292234410781d503b6475a0a4c421083206c42948dfb11ca05243cb48aba6d63afa2a0c0751bc23a8c160829b11b9082603b8e4d00ea37840398d8901021ecc7ea8edd019a14bc210841926e23afc47683f723ee3b8a066c0771c9a01d46f080cd1d0206d40398d8911f22334468912b1fda243c03f82090f723b543f884ef0a82082c48587591dd5150e9c8807a841301cc6c480771c9a129c0668e81262a4e1c3dc84730fe20822066c0cd11f2233410988d0819b0064003800f002e23ec03a8de100ee39340e38edd00e636240748007002e150c76a84a711c2233410e88c9270e11cc06680f91c2d082603b8e4d00ea37840398d8901d2001c00b81b520a6082496d8e16909321244554333887e495479540e980e601d41998d3d00ee03a46ab50019e4a08da39cc6ed0e713ce60e08e469c0b00bc8f480569947159c91c4c5b8dda142439c491b8b7a48e2483c3f71f35236635688d892070e641e448f58f663cd43dd88091e7123c614285f11dcd23a61a1830691b30d0c37048d586861ab47e848a588724832450c17706aa208e040837f0547208c3dc40e981d2108403b835511ca37ec450900120662fec1ce890f11d2242c80188d111ba1af41518759038e0aac65a8c6b197a22946514333866601dc1aa88e517f60d9418886791fa1228e14b82e6866701dc62d8c5700ea36cc48d80e90032001c00780171192233446a88a311d20a8c48586b309de23ec1028e2b033e0c22151c8c9066601dc1b588e51bf640cc5fd839d121e400c46888dd0eb2040c14d82a29147235448d88cd05f60eac0f888f100fe1eec3dc88250fe2228c1c041f18d7203bc0f848a38e0a0cf41d584c7119a03a4464807500ee36cc210841108e61a8c27a852f1c0a087c0618e2b0416040c0e08e4710b2150447a8e4f0a32228c35686de91ab01dc48d88cd11b20bec0398019000e003c00b81ad1c8a06ac07788f100fe1eec41288d50756087c1c084cd11f5235648d88cd00ee01cc0d680ef11e206ac72288e911aa242c266871106d623e472788e5042615246fd8bfb06ca2344723890f06421a2c287849911e9235607488c911d20ccc3dd88091236233403b8073035a03bc47880751b66001c0078919067e0d0c03488d5120e0a4c1458d0904c21a7436986011e560b244588903113a1dd4332491b80ee246c0bb818f1c893ffe7ff8e2b02f239e27ffc16b030a3912495c177030638aa48dc91b124b11cc9d3491b82ce03a4210841100ee001c00b80f509fa1acc182891b123f247c0b581711c01247e6fb817d1c55246e0b38411084213f427b8017000e03d403b80750446150c2a78f1d20561b7c48d81711ffe393a48dcfff1c3124663598fd0922717c415590b481d3510407080e900ee01cc03a89131232355ca3381ed1c56246ca3449199226510407080e900e60064003800f002e2464a3294611aca518c10b8d8111e2133c47d4919922601dc03a810d03ee07aca2080e107460e9c07481ed123624640b588cc9233108c039841900ea34f46c0816f12320aac3258d8892371084208853f09ed244ea2080e100e601d4a358925123634f40da816d1225246e492946728d6247ca2080e100ea05aca2f891328ba14fc2a28dd91236378a492d46728d601cc6b2817728ce51ac48f944101c201d4489945d0a7e151473c8e831237246c388892a92375104070891a923f510407080e90842104403984f728da359473c8179124a247c48dd00106aa246aa36c421082213dc039807528da34f46c081b502de244aa36c421082213dc20c807502d6517c49289131bb207fc29b891f28ba24746f1877d0a5151ae03b80731aae519c715944101c2060c46654699c8a06144665467a8820384074807700e6518ca338d571c8a063c4665467a88203a4070946300e6)))) (q (q (ReplayFast.packedGroup 6 0x532e2bc860aa7073c3c9c19336a3b317c414e91d8a9934a1c8458f5ca98f0a7431c54c5832e190aa61c3b305b149c625c9270a98314dca5fc3b104153f6601d804707fd38b615980a707320b92437c86f1fb205f40c58e2c9fb321bc7ec8df8a97b2d6c1fb85a4a977321c0b180bf243529ce5398a750b6a29daa5cc1af223606aaa5bc179296b4faca5941e78086079aa59c4a702f21362a58c6c50d92076429654af881a107c31154ad808a447aa55c2b3014d52a60238f0f03a6447aa53c6c70d92528e02383f49caf05dc0c78e569c07063c0c48e02a6c711ec9b191cea94311a42424c0982ee0d5460480808fbf473c3ef918aa93f3c2c3498f32a9370ef413782e8a923327c23d8c42a91f04cc874548b8aea4b62461c8c3266e0acc1578f0f089a0f4401d8075004e301c8749047026e4a046288c358d8e0fd2461d33705663c3c226912b007609c413688c300ca0fcc1f8905902323c5a461c26d04e24cdc15982af1e1e11341e8912b007601d482388c318a20fd436383cf186948262169208992b102464a52d7886e4d5a93cc4ad0fad47ce25185f124f146c6228803b25ad3f2625681b9029d3d5601d80271ea9321e17c82f502c50a8e05181dd223d023e04782a3186d32062f291c898e3159c87a42a398e20b241518079051531c664082f100fa1ecc3cb802d2262523a62fc27f059608c2624c4511827078c05142a3811e0a8c61b4bff832a07347e488238022028a1bfd1b11eb10bb626191f285470a8c03e87bb0ff65242151cbff2642187c3828c1305460dfc17782ed10450a8e17782ed0546208e0c7882298270bbc21686210bca304a1bfc2ef05da01f43dd882506fe06240bb8c4923de317a151cc8718e2522c151807c97ff023c5ff8c36a85f11440ec80a6a23702e40b24bff85d6446c5ff530b8cf21a242c351b3a07a46ca88dc2b708a617d488d91310c960b8c17280a7022e0e9c1a28f16993728943158a2c98a31b2408c832a982f1b1c9854bff97fe0bc403e87bb0f6620243cb949b266e314464d8033182d475e17182e5068a09e288ec43b223930d601d80751e3e01949da4c33888e30c61fe93fe980f04bc8744bff811e527c5ff82f105d6301ca17807d0ace059c0bb818903061ecc9908c33186230d43cb802d23ad527e01d8f2129370a5c177807d1e8a09faa46c18f247150de086813ca85f01ec3dd882505de0bb4603837f0ace1c1430f5403832250daa00c44128014ba621e92e893033c3c4c0433385560cca9e4c43d280518de21d863682e305c49e4449b8d92126aa0dc3fd1ea942262159088a823129ca0d48e58ece239299cc33d267102d617880b48f330bc43cc53ef87fa002a326c3990c993fbe2d78feea7d3009ca0844ff887213fa39cc38f0e714d6e22093eea68f110c9f453418856022289fc111268d40de229934083a3074489f48778b6621da045c42f0115331e3c29022992f1b2481b4c95882e188a634c7df07b531962148620980b17c41424aa99512294c3b58a8a81ab0f44212408f980a0354a51935b011e1fec4048aa9196a31462f8942e955310b42fa949f18ca325c03b84b91551304e03e8f45050930263dd85f12839035606a8cc70aea301a602c08f01aa0bc4a518c5100fa30243dd87b310121e5c0178c13180a10b403b84b91e5648cc65a4c1587ee3052604c2f1181200bca4d4c51a94616b4628948d27fe118479f84410886153465a8c9518d2526615581c10665315e62b8f2aa91f32d43dd85f1101250ba603cc0700f950be1778284a15f04340f9408f82ee023a818c44328e50a1e221854728e5054622083f908b9023e17882ef292a01ec3dd87b310123cc40a58151011e10141434c9d8972065427d4c579e8a01f2628c0d51939305622093fe98170ecc16b4c078f761feca4740d5980e302c41b87d301aa3102603cc0b10623cc48188c57180e302c41d87bd00f6059c98a88311e6a314465a8c6b004e10fc099943703620aac04b4c07981620ec3de931505e220c43cb802f1e6240c46288cb5180a301c9868c15201b128ca524885910a183a645c44107f24ffa605cc0b201a42bc64583d908e65262645cc0b030a525401b94a1201a315c0c29495006e322c85780b900ee0614a4a802d1816009c1e8942f2512008a857d0af1881529621f85f10556458206ac47b01a940c60bc949698a340c460594a318a252361fe83f9192d3146857818f292a01ec01687bb0ff6314499f8c8a98a33144013806d04ae5232a51c2f1006e526a605cc0b005e063ca4a54a187f2322aa4fc2ed0aea08daa4ec02700d540c61769030a01b05e49aa900d292d5266a4c8c56a9371e5c9ca549998d6425601381332129525e17882ef2349525617891cc9fe73fcc32241db87fa01c413881db08c1073e0e783b7044d524e22083f92139035617882ed031603528ebc0b902c644cc1cf8027026602f48eb50af85e20bb48a1847b215d40268049142a923159ca47c2ed046d42be0c590af0f6d224e1ec889300f541a60cc9068a91b0bb4118522fa45e0342a45c2ef05da060c1d6837aa85f1104a1752b583024ad2a44c53309464e22843c5752471401601390869ed700dc21c90051ed5521e8939383284952160d789a4a9071b7c33d86a9290316ac2ee547f869e1b7a441c58f110551f622083f0a07f) (ReplayFast.packedGroup 6 0x159c12b8f35005e32c4769825908ea1e5c0df8439087e3af491a8ee6837f4a2c0df930098f306147694c7598ea31e2656d0f7274e01f43d98f35107a1edc41a87ab27420f6c3528567005e030c2638cad292a31e4091924910b24f4c2138edb2bae3af263cc33704ae00bc63c8e731e8f096404a809302060e447a34cad830639fa095c3db0d4a0cdc2398f31005e030c88b81f72b3e32c46568ed304b215b423a8797020204ac3ec8fdd016a1e940e2817906b2451ab03d1171a45581621e8aa2a18714fc8615603a22e377ab00c48501ed57fe88b8ee09ce710e421f8e73246a3a4290cd321243157f63428484a4af009c036925700dd57ee1a7813cabf30cacaf582e72bef0e6c32555f585260b8aaf9c8d50bb557ae15895eaaab70be4aad55f182ce328aaf7c54508c1178636386c30bc157b60d88f82a87f0fe4a1f55eb856a0caaaf4cf410c5a13faaf3cf0905c557961308234abc7109caf0c3ff08b9577e004800d24d557761fb844108b949068349271248255b2aedc10500a957668dd8e16aaaf0bccaab55d7888614fc1fb8458abab20d490355d38e1e0ec41c055d18e66436c3af876514d94b8e2bc92e3257553f633b86810d8a53f2ae7c1cd02c957362ff8424ab97471499d8fa90cf21d3aae4c4c50849571e8f9818f229957164009136ab871c14ab955a18e1e5682ae0c5792a5156fe8fe80f6ab7b0ff48938071042e1182addc59922ee4e7c3228ff309321a2c3a544d589aa4b32adcc43d0fad56de38695a0ab6b146432245df8b12177a26dcf8709b556ce2a6842709f556c62f386510c11386e0c78e1a954700bc55155af8d8a191aad6c44521094436099802704560ef4170910d242d560e03e87b52b0556ae20a840d08b948d61fb9234ab53478c68e537189664dc2826c6530bce4132ad1c1772b45569e2a38460ab034aecac08234ab4b04cc038504d8e1e062482655a381021eec41293d506aa0a5c951837ca9370a4ca4d55a18ca65412acfc54d210a067c89054eb8ca653aa87bc07d21ee48f2acec5671ef1566e36186c50f25566641a8f80ab2f08ac0868226a163179c32890b0ab2b0d548a35593855656468da807cab1f0bb40b2558d8aa2118289dc43d227523b6476807cab170ff423043fb87f650faa03c18f280d5626ac386af0bc5561e2f185e10ab216229eac35502ee4f548a655858f6a20cc4495583805e1ea43e08057214e560612b88a281230a5c0d88090aaff093c9a5557d8826102c22f557b884e152c9c95579808e0fc2abbc18521a955d60b581b929b1435638690d4aae713d427d957188e6059c80550b98076509485c9126aadf109c2a58458aadb0664a695269884e14fc934521d8ace4872ab5c40f0c9551a62999468aad3479c75e556786aa4f52ab2c07d2ac753e43dd506183324182ab0c5751dc1118e2f3865108c512be25384aea6df11ec251936eaa1302dca84555f91c203daaaec18b0e1a4132a80d50100a94ee60c2820aa4f310d493c525f82d64ee492f555b85e603e2605c661181517be2f784ab0fad556612885a8a4bf05ac92f5557867a0caaaaac8352335554e2bc917d894e45f2aa8c047089a0fcca3bd33704a24e0a894d4772251553e7d7882aaa9b179c93d47e9aa8e1fa48c5554ba39e218caa35477800a00240e6819328ed5526051801101e60cf41115547894e11ec0ba84d6aa8b1a2caa1d0730a5955061468082aa7f050c53a5325894e4c92a9ec6c90d8a149aa9dc0a5206e114c179833d236554e614e95378be24582a9ac81b1121516ea2d8f80a58b12b496255338692176aa98c77d058554be4b483070d6613e2a96c397078d54ae17e8f76a13f05b409282fd213d54a61ed95039f6e183a8cec5e7233942960b6950f214a53c243ccf5d20f2540a3f5c7eb10f1549e2f384370fad54962bc825d25b1213e427885a9ea311e423a8f50a54f04948e7847b03024a9a992c7152649548e5268a8507361d32a90d3690701547e25192c4a9cb17b4a72544382f6510aa8ec5ed28c1546e8e7847b03024dee9bd8836aa331bfc1b2551786aa3012a8ac1b9095a144aa89c5a107e954460b6950f86aa3f22a86c47b1cf1542e38a8e78aa1302e40f74fad992e03ec07a83411f59541e092825d00b61ea43fa8add85fa08c2306c5ed0c1919d6232867515b954162f3860caa070a7416b46d78dae176aa80c0c70f2d49be0cb926ea9ff212c43e8876a9fb1cbc3c754fba9f63e02a70d4e1107153ee41c94f98af25382956c321255953de2bc92d8a98f0a7450a51ad894e458285ac5ed21691f2e41b82fd015e46b2247c28d010d04862c794c682131f2c19684b0815b0c7c0f74039815a00e4090848f021153d64198f80a9e7043419554f18372539aa77c29729db3e0441c8809257553ae2f3910a9033129c40c508b9f32422c95d54e9873a0afaa63c5f1298d539e0b690a0a94f1134a5354e1911a17b4a708f48904711440f1882302c95396387860ca9c7325c01154e190121fec11a82cb0501536e25394daa9bf0a5c99b54dd8bda08d43fe860ea64b179c32a9324904f209c44754db82de135aa6cc3b30a6a082aa6bd46110ba4412a6ad46122cb128c299818108f64592a69c4b909f953460bf820ca99f223430751ab895a46ac95254cd910e20428d1c18108f6468a88dc4bf2235)) (q (ReplayFast.packedGroup 6 0x12628ccc17d238d3d160408f45226d177e36186c70cee1a0c2ef4fd78d023f5a818c03b097240c2279c4f326921094394c72920db19ec2ff503182c6321c1b08681223d3bde20a8409224241b427d4bcb9dfa3bdc8f98eee968b15148184b4396862f3c5e585b91689443635a84850d1e161a84ac14f080a0a12811c177031e39527ddc177030638c27b1c3b106f93b2e97681629d8b478c7694e75a43e00d2683c47b1da523d601b91989127151c1134633a22e39fa2eec42711ea14fc3d9883111250e46189813e80a3060c0c78e86806b0e4402880350bba384a069d1cf106e3e1c3e9847b0fbe02bcaa381b1284e034a2eed1e31da10e4668385dd07220144762807d0f663cd473a8c751e7e18cc1fc80371d753b16ad68e7598ae3b8a683c03500a21774709830d1a4132b602083f928f917760288ddc872357fc028c39100a209c41fe93ff08c201bc20b959d0bb9324e192831302791776214861d198e178a153c0bf0911093e9a5824f0655014602885dd054e56a4186c30d274d17760288391054e01f49d387bb0f6e1fec412883507b60c3462b8567085234942fa95ad05fa062430e8d1104621c1439193d70762349a153c0510722023c01a8cff00fa1edc41a83db0ace1eac3d9883d1e6a4e9c87b93a1054e095c2ee92351c15177679a95d880a333cc9d3807d0f6e1eac2ee81890fa21eec3fd87b305fa5404000c23100020144068430d861a01f2427d5f109f5177601a8da4872300d488b839104e2580c1fe807d0f661edc41e883507b6159c2ee858d09fe38548f18ed31d7a109caee4799a4ba39fa1c8c035222e580c691807d005e1ecc3db93a70f56540470a430d8f6e1eac3d9802f2a0104ae88b8e14819720cc05ac0cb07b100d60958cad072202d4ace830d085205449d3807d0f6e20d41ed87b3107a3cd40618e7d1d7610e401b84ff27a63d0492380350482119462b886910fa1e643cd430d850e0c344274c8f80820fe4802484f80fa4e9c3d98473212a3b447248ed907f705e47ea430d833e42142a6910d237102d6ace80b482030d549f540b5872232b409580c3061a02d4214807d0f66348473e8f351e6200bc08083d11da218cc0c291bb1dc617d47b28e49036a565205ac287085201f49d387b30f6e3cd441e87ab1a4200bc76c80b5087a187404985e5083e06c40e387d722a2128c72940b588e60a1c0fb8429011e030c87b82a7016a1104a398ed9087a560c10f9268861b0e44656812b18ea47ac2168c79011e030c03e93a7061a1ecc23995e328e6441c79a83d11dca213c1fd842d0e4a185c27784e1084a005c00380fb22d603d2427c42d0c3e27fc7b787251bea1b6c502875b14010fee30e85f507f600bc319ce7d24923b62186c07d0f6e1eac3d9883d1e6a4e9c2208445088618cc87b82a706190356a0480d507fd0fee62b8d30872304ac03c8391004e0fea1c8c12b195a0e4460a807d0f66346479a883d1e8213fc14b858d109e17d47b1484fa55e3492319c07d274e1eec3d987b710123cd4798883d106a0f6c352884f087213fc9e98f831e821afc2aa824108ca23d464787d70c6621a443e85f31095323e2868d1e91eb110c29f9370909f213c6838fbb1a1d228681188dd0455213e0bb8d06872304ac2148cad01863b14080430d805e324c92491bb1d95040604790f7274e01f43d98f35107a1edc3d582a7106a0f6c08093a0854f4e8419b802f08724f4c1f28f831e821b04082823f07223d1c1869249109d04062b3833700fa1ecc79a802f011e39d42fa8259045e18743cb870508ce040464788f5054e22849804ec5982a04aa73ad1bb1d7d324e8dd8e74816b01f43db883507b6159c87b87ab27420cdc12b87b31e623cd49d3802f011e09642b6879708ce040405a8c9323761c149918ec4816b04041ed86a5259e323c05a4c9380fa1ecc0178797192623d4ad182a726013d1e19b802f1e8d3eee1aa81b527d63eec0a55269a1ee560c08f955e995b04ac65692691bb94fae2018284a4d3009c03c83fb84e210a41fe941b07f63cf4ad293ff00de56ac23085e1002200fc87c8417088604dc66381bf0c3a154c2b3878b07b60b9c41d8f710f7a0e741d1808102ca35428f5d0850a9a4446a048460995b37740958cad222210a46798dc11bb24c540c287bb0f6e1ee491c88250f563e1c2b391eb1bb657748188dd50a8a3d7c6f183b10e224f5a8f5c18528d2571c38293231bc132b68888dc100fa4e9c3dd87b30f6e11cc4128f31106a0f6c2b38c79125636cca8783551bb632b49345111885257746ea91111bb20a1c6ed8429031e39cc0408de30f6622eca3085f11bc1444661c8c3d2b3e067c84284730906120420a83d92b6620ec38e87bd0d2a02042be817718f236ca739c18f27d632c6388908c98f310b49389069073e31e2656c7050e460df41d88de298f30d8441785f90c3931d629f90308fb70b6c2ed4359883e13f2095d1170256580c7708027222e09c41fe941b287e5694037803f1d7a39fc09b81bf00fa3b4c3d98185107a48e427f8567222107161ca82e6837f11842f084270a963cf4a4190f88257445c0958ee0816b119c3ec87db1fba02d43d28853038a12bc1ac91eb08fd04aeb0196070186445c87b807d005e1ecc3db93a71e6a1eac41a93a107b60cdc2b3812b195a31d40918c79292a) (q (ReplayFast.packedGroup 6 0x45d2411c4bf1045520e274947d8972321aa33c0f5068203ea904c57f241150e6023844d07a201d4abc943529c5507e0b58d08a7d71ecc98a4c13808e113460953bb8f2a1e4436c87410655016e130805aa61f1264972c68b26094b1e2af85a4a55315fc9dd52a384ae4a8a940c41509f94606217819b256e12e4004815f02c60e7c8c0527d86aa42b290ec28918f9480e1a0952ea38f1c3429b84dd24fa219a8d8c70509b9466605791cc8c2305fc17e870f0c2145a61a98164a25b06e48965139815e0d543cd8805180944ae4049516a1ab12fc0f1815e9eab179c7aa5033894e05bc86a5023806610dc963500184c2464a7b1c70f1ec5209e0198f81224a48da2e1c58f0ca209842b885c328651846ae988270c213d5638a95289c47111c22f4cdd8e2a546a66dd1f310ba51a266ac6b30611326620a816498ab050c5e34c07836244b24a1c4ef19290f3e1e7822d24060fd22adc55b0bfe19e42c14941a2722172461c941045e250a068c17f01a108de256817306aa17c4a0f90ac833b0bf411b40d983120bf48008080813f388c461802718aa00ec89580d9013e3374a7682971e41036601d80751932336a04fc09f11863154895902304ae53dca458efc813f09c44618c55225632dc66a809f1eaa3e0441c88090ff615e4711827121d204dc603819d004e00ec8d8911f0812104c042819701b240cc05081ef073256027aac8c3238d0676013948f033a45a416d808291873d5446150239c4600ec8748c07026e4c3a1ebc4cb07ad335636386770d061b0c2c485da9933411c20990229187027c711802718aa00eca129127088e506ca1181431c46230c89582af0b520acc14b802718aa00ec03a8c9925ca47ac66a4c9999a6326482385750b1e25ba819c07505664d2a7aad4ef2849388e04f8e23004a00eca119251284a449c16d820f00d13a4605790329c473d5404f802518aa00ec895942324a25094893844708560b6c14b82b300d2117c086919924da4a6ca768e911c463bcc95a8ef8a42f15e4a9551c798aa44ac7734f55813e009462a803b28464944a129127088e3d5421582db052e0acc034845f021a466493694ed1c2a341cae283dd239e15d47775199835240c629f81eea04753bc83f41e788a2079a60ec47b09464d9204fd425052e315404f8c1c9f2b0a5c60ed4ed1b0d306e60e8c1b0655220e2ba88829e8b4aa489b4e218d0608b270dc1af02bd31569bc809f22565094619829718a931ee428880b2a2d31566c2919b1072202489b8d888e63510403744f382da35aa04fc731013e56f49af9067088e445c8959085204613ca5e5c44721092bbe311861f0bee161a398d127013e111ca39821704264214a1282af0e62009ca47826d05b62bbc90b8c5501765802398c09f088e42149af9425052e44aca418f452a1a478ca3e44f39796020204fc4f31eaa509414b912b013e4e3c7ff8730813f3d54a1282972256027c0c1873181021eec3db8809106a466c9f5409fa24e01e4a1282b309e61cc40138c7b03ba111c04f8c6d062e4a0263dd50903de06ac18a8801821a485a398cf552256509427982970e62200489b8e169003201440488350f76466c70d80808e6346646fe44f3a256445ca1287311002111c883842705660abc893807900ea0a4c63d810d026e3f5c1b0874924e23eec0f784b30a7e148cab989a528b213ca63dc801004e1cc42138f55284a0acc14b8447224e445c89590e904da117c29f9509242e059c27784e301023e543db8f97106a31ea400c7311eaa509414b9117225620048e38e2323d63882398c731224e50941598c752a12111ca39921d021a04dc0f781992061487601390e904da0b6c90b8c5509d203e27aac3fd1ea91cc622393ff18ea30cc8838427224e50941598297225601d43988067021a1934174813d03de0c5c18784b9243a3e547cb91371c2e37f66fe919b1dc5487638e87250c2e519a8cccdfd233644dc8cc8e7c9bfb20ec3de93ce8e63111c63a9473220e109ca1282b3052e449c01d912b00ea48746fe948309721cc40b384ef01023e543db8f97106a0f6c2b3861d0bca0a026fec0750076509489384470566109c883947318ea487461982971bfa12e439884ef1f2a3e5c89b46378b1e18da398d4250566111c01d80750e6209b4aef80688e63449c0ee942505660abc01d83011fae1cc41b0800900d20b6c1b44dfd9e8a06246fe521d87920b7c16e831500d207bc004800d097249ac0b384ef0102487430f4bcb8f661edcaaa8bca9def3bdca1c91209feb19f47fa53c78d2641649e34dfda7aa47ac6fe51598db20d4418486790d664562a87c3c30a9e08aaa86c177031e37e2a80d13729074f54726547da7aa3912a13c73514e14a0e603928298f7466c89b8efc90033a34400942698ef31dc63d832aa84f44dc74853eba26e3b8a63ec7231929315697389190c3d2006400919a8547059c843409f85660abc7eb8027007644ac1b08c550172027c6368c6f0545027e20a809f02c9315603a81ef0146104c823832b18fa302462a53d7aa1a3802068c2fd01a14dc608681ee8e6307743988162a603575430e52ed86c20592934c68f0b4947aeae2919a8c6f195c31b51c782fa02043dd8809226e3b9a7aad425055e111c9ff912722563d54138806f0bbe118408695fb21f2561cabc867d0a36) (ReplayFast.packedGroup 6 0x482601b873d089e03f63258645052e163407e51e987ee11828cac547241945ee22980a5206e46ca8a8c25d00ad44d62be9208a00b0f6c43184d89c5b44c402182b71c5a579a7a6c6592b893156222845e97ff0ff422e4be587fa3cf25f1cff305792f863228ff321e12ebea318f60975b3ebc8ca4bab8cc6530a5c0c059110f3d34af2486587ee4e4a40dc43f257918361128227068e04fa301c44717fd0f5e2b785e7110e20cc40d83d72b6113561fe958c85a700248bd4295852a0b4c5d7876f17c90b4e3aa876317590a565f08bab0eb22f8a05ec2d308ae15442148427085602f46108c231b0e362c26a8d710cc20a54301860d02664014013806f002203cc19f910f072e0e8c111460d9b02121c6a4847b1701180e21582d30aa202f46c584291b0e13546b88661084e360438685471b06059c8468865111a183214ac42b08520a5426ac42b05a6154405e8d8b08ae10a43018071043a1352301cd871b0a15bc32e8c5489ab10ac21380bd05a6151c21485510c06135205ecaa9017940f623d9388817b02f4214842b051d224e179833f2079180e1698457084e04cc80280272be2180c037801101ea0e8c07995fd067e443a301c2d308ae15440998892817b0b4c2a385510852109c05e8ed31dd239cc76d40bd85a6115c21380bd00de04cc10e82210c0635a64ff89f3059e2752301c4871d360584704818b15a902f616985470aa202f42148427048a35a439689ff00fa280c33086030f663b0476f94611dad3e2e893803b23d135a616985470aa214bc213840d1d363a9474e84a30e1a52dc7c58e371c124d7c6b491509f17062c7c591429f37063c0404f95a0e61a3c2d34bbda87a44d4328858f0bce10dc31c42d3885210ac1698f951553027c73a42d388c20ff405e8429084e10ac2068409052e0b4c74f8ea11ae23a5c74d8f9310623cd441e8aa91b962ea49e981b1091a149474e84a3038e141c71b915102c24e247044aa9a0ce547474e42d388c20ff4214842b05a62aa46c38d850ade197c0a193c095532dcc7bc42d388c2019c1228aa9057a118403383fd0852109c215829726be2ef41698ed31dc2392c0bc908685a7095c1698ed11c9205e49df42d38cbe15bc1ed8839107620543de82d301020eac97a4bbd852e2ef25fed1e31c292ef66c3908b1b092eee004801100d913566c18d8b1b0235246c384a32c2a1c3423d84d496fb583415f4b798af240225b9c5792ac12aa61cb83a3045119065548b7317761904b094b738eb61d8c3aa8bbc92171a3c78546418eea1d7c3b58bfc817b02f4214842b0525122e3a9875d1769076e76b847b1c31058674d847b1c1102f61fc80bd02c20e8c1ce81db07f20104647842708561034035800902ca06b20b0c0bd2c6a0fe4204804107e250c4214890b00de11842a8821f0a8e2dcc0a1942b02c22df4320848a96e709441388599058905865bc816116ee3b9258fc31d0d261262485c3f903b7087423040bdac6a50c412886c707f2102402083f1191e02f40ed81b12c6e242cad3949e92170104037822305be0d141628f9b04e9224e037822305be0d14a9641618eb61d8c5b940bd881a02f41d1839d02c102f62068c87017a58d4a1882510d8e0fe41958f3300de09b415e41dbac6a50c42c683f9081201041f8963903b6224c15a84610a8e242c58f489384a20b1c2d28321072e0e8c3478893093158e6a188c8f04a20af4b1bc311072e0e741808368ac6b50c412886c707f2102402083f10852109c215906726be449c04f960d03a6126433e868b0d260cac799806f068a0cfcac68727051e434c5b74d978aea365ab19d1a107b958c621895d2a807009ca01562f85364bcca07523d8a5e4e227a3cf47247918f631e8251258d488e3919222a6df06349b748ed853623b29a6d4b9269951ee25f807707a251ea876c29d262a0ecc876562d894e1f5c3d99354ac5731240f1882329d30114a7480a682970aac1aa80971e5e052aa28c65528a14fee22193faac53078c29452d3897612f420f844f0e7a4cc431086450e3e4b4aabbd3150f761ee44468f8722e61014abb56278a8a4e4aa66c29b22e6533460556259e1e4ddc28d93deac47145c22f562190420deab0fc24d0ac2169a8a0c07f0f761ee44468f872282183ab0ec09f006940bea02902eac371704958561986921aa43c586dea9ff1afc2aa94feabfb19dcafe56178d2619fc24256158a623602087c10d021e028ab09c75314a15846ae88a7087230c941c853b5845a4ed4195560f888e441ab06cfa30746028aa54c44d29514836215920c88df11bc08a80c0a4ab00bc92a560b8d561b7ab04c80b05090ab608282acac0f011c22683f2ac071f840a655ff85ea0be40e6819102b957c633f869305e60be424280faabbf20f427f55d988f60bf4510544d88623efa17bc07505ee0be41e8944cabaf17d42168f18abab04ccaad4b5f86aa2d7aae9c19306b508d612f8234ab8b3d7414e9079a0f20b5252cca550c562962031c74f0f190176031805d004556f62c3861ca5e74bcc16855a582ae06aaad1c3ad11d545fe01b917eab2b09744ea558384ba2772ac0cf2d257555e650f8a2f06de2942aafd2f321995556092898aaa5f1c1426c5529885a48ca612d1171849546e17e8992a9c70adc22985f50c91523e0cd947ca2eb0f4417b82f9004e))))) (q (q (q (ReplayFast.packedGroup 6 0x28bc17380ff149e170413588a91162406c44e83ed0cd21dec1d28627241a47121f6ca4d11d61d445298793071e1bb42a282ad0c56292c94487390236291428789c303da0e8c04d95090045046e64b802307da046c24e426b8b82586c3678a1f0d3a03bc52140ff949a1cb43a8842b0ef21e14529920d08be291c8658445088e110434481ed16b6270c5258c5b0b6e18ac13540e39f6600a494c872d0ea210aca258fc71e4e51143be82dd0f1223843c383bf241a117c222844703da038c54089cf1512285c536862f0a1237bc72f81b51d15038e906842b2896511422f844703da038c5048a15138228445038a1b18b62304b0d40e38592038c51f8a39143a18bc2e094bd2c35038e11e920d0856512ca22845f088e07b416482ef071603fc53589cd150a316c46288ad0f9a2f344cd80e314b903fe1c582ef047a170407f86ed0ccf18bc156c73704d719a444e88c681ff170435d89d3145a586c45488b11fba1ffc07f810304ce267c0e2c04f02810376014842b28963c9c7d982c9288a199c5438a83038a03743a8875b0eea1dcc5458a5114de41441cd82dd05c228f41e48a1913d20bbc1c58315047a243a0e2c3350672294417089e881bb0374541842b2bba16b43338a870d7600a4042944b1e4e0b24a22866f115222c444e86690c4e09ac52882dd05c228644f481c504b218bc11e8a3d14fa2a2c177838b07363f7407f82ad13a21a7c083874f2962299a135c2c901ba16b45418029085602143338a870cde22c444e8669116a1e8c3ff88a90d763c9c1358a7d0c5a18ac50c8a8b05b641444f48a3d047e0bbc1b383851fba099c51583b502464ce2135c2c901ba16b45418029085602143338a870cde22c444e86690c4e22d43d195dd28963c9c1358a1905b62d6c0e2867b147a0d9c1c28a2b076a03847e8899d062207ec697426b8756189c54182970c5e0b9c545826b04de41442d5952d147903763338a87005210ac0428f2725320b240398a57150603744f482db05c2286452883350eea36bc2dd902e9b5f2a0c486825914fa092433788b1113a19a4313862f0b5216949638a8b07f21104344842517f2117c28a874e8cdf1b3c958869d145603bc5304259848218b433740dd94ae2a0c3338a87005210ac042944b1e4e3ecc94c82c9288a01cc12b83390b82037453e823f038a28f4177825905ba2864316838b0cde1d443ad8773151629bc1cd83c9062a243e15689d10d3e154a337c669113621fc45685950cde1b3a12cc0290856512c12b81c5147a511494c8667150e2a0c2e08fb314a20b9c3ba829704b21e542a2890e9a5f4ed44e8490f86aa38bc7298e611cb64aec8828f87100d09661aa8e62838b2fec1ce81c481bb0964944833904ae1aec48682c9150636bc697832506260c7c129825117f63c6c0118a1905ce3c8451e899d01ba0e2c1e481eb05de28ac3a889d1121e586a697cd2f0b4d36be48683eb0286008c53c80dd045e28aa697c90d0cf6156453c822f145603747e88023067a0fac52887751b5d0966164823b047a286416e8a8314a217043ba82591b5e0fe4a768d2e9b5f17047f085a914f2189ca5e8dae8ccf295c46a8a2b2ac200a479392990592470c4f482db150628647d48a7d0c5a3f1453c85af1fde21ec44c85790ccd3ea61a6824904f20fe47fe867b1f51470e46a91c2aac3175c2e889e9045e29e299cc0e11339470e515822f205f050c53c469f8856512c0148bfb147a02147939445150648342a2869f2386294234fc2dd05c24ce49ee83c9143227a4515899d065a0d2411e8103150e1aec34f85c1205d470e1b38a2b01c223544ce8a8703f61dd48e153b58856512c0148bfb147a2434042944500e655845288367145603749da81ef03d65714022809b05ce0cfc8df95d58cee3f42ae2c443085601cc0118fa3049608b490685630a2e10929dac2f3062a0c9419481171fa219ec9da556185de3c9c164807305ba0b8450c89e9047a0e2c15681172ac23c840f686bd8a8a4832156ca8303de07ac906808d0a8a147428d89030c9a2a2c533832d133a1af431782acaac3243418a831d064a0ca408b83c9276a2944a96c67b06ce3f44515488fac12223aa44d4451d05219eb048866a0ef12fc83b911aa137110c84d5197a32e13fa907c64b0c8a09442d3514d887a06148a64fd582d63f543d993e09e5f483c79793d0a7c7110c22c51159066445222dc42b08b54d562148c549e2711eca444b7585763c4a5b3c17b0f97473c23d87ca96c343ec13f4377a6aa05e49f1437386e62dd41bc8b6086e70ddc1b98b66a98721fc44d54bda75619a2a58c6890d16127c19285aaa9530cfc48c4f439e863bfa8e1c3551c6946fe179833f065543861d291c2970f171c8df4b858ec62fba591c70f21c12c865908b851646143c5c74b21970e2c842828b26970f141c2848b86a9430c4c1928140a4471ea402b448b8ebe122a108c42d244506f61088984807306f401c549f84a252f2a31d4a7295150ae2158f3ca53b02e494e53fb804e57529e0c42727f542062219080a77f1aaca50527388a252c2472c33911c9045608a9272902f1aec40b51558aee4552935c07724d50d5e1778356a2a71eac41a915307b54e2637c842483ab2da40ea80a6a6bf064c9c052bf88822ffe2158bfea29b4afc8a652f5839a3c3a95ec57b29fd) (ReplayFast.packedGroup 6 0x18bc3ad83930d9e230439d46678df21d1a2c9c5792c650b1612282c488c7412c231459180ea114c7be40d382ea034a24ec741074614a213fc40f2635052e78780a30086127208bd45d1c563ce46d940ab829602ac08b87150e1e511401492991f66199c13f826b1d9d09fe35e8ed684d70d54a8890fb26b1052e05581170e2a3ecc215944b1c89045e01492990856512c725802925323ecc215944b010a059c05594450cce052c336866f022e3b4a0d9cf2d04fd053e2f89296822f0d5421580730e22129c38987090366053c3f387e310122104602827f050a0a5c2f281170d7613fc2c686491e061af477c411788be029c1358f21022e145c0f78ef911723bea0d9c355036206d40d981b70d76027c05380a321ae0a5c15982af008609fc402880710821f94a08949701661a5c6708ce319be34d4781832b28660cb42c885931e9d1a5e35e8eda8cdf10ac34b866f036206d434f87110d763c3c76686bd1d911aee6f686bd1be51a7e7618f0f1bcd1a5e1aa8405094e0a147618805106a57748cd8eee8cdf0d542158073029e1f9c4048c0504fe0a1414b85e50cde3b0c7768ef301ba192c28a845e8cdf1c4476d86bd1dd119b601492991f6610aca25808502ce02aca228667029654443f0886b0fce202425681b906aa3b4c299866d050a1ccc20185128cdb301413f82851dce0a5c2f2864a8297111c221814b0cde19b40da8dec8cdf39740e08db8829711042238445086619bc7208e651b7217c40a5466f888e110c22283550cda3bb477c8ded228e43ec795466d86aa1114a8887e7101223c2333d50b1cfd17361558bbc8b730f441ff455d8aba08b22b1c68f0d1213121f6c5790aea3a321dac5370a6a3b3a1d4d11108bd0e2e2219337055e3f6478782b70a36145c1fa92c701b90e1e7c095c1106e10148374331804208b434786890ac65722197c68f0cf61212156d33b05cd09f62db8b5084d7111c85b8f2081bb0f4406e414b855645fa071c0e302962d3c2d88b56829716fc2dc8bf081ff52f436740e38b8216d42dd8b4c81bb110421240ab8856512c0148f271f664a6403980dd1f8e038c055814b150228e446a80fe82970b2413e872f04d60b6c0a5427d8d4e0e2c1d4414b8e5a1a240a582ad04fa0f442209348855b1bc4372868906621d44156866712224d24220832e855b1bc4372868911be286c9a4825908820ab2198c385070e2822197c751055a09641b38a3e855b0cbc3338a17055a284a197ca8914fe0ab62e68ffc84fb16b47d28ffd04fa16bc1b38a3684fb0d9c51a414b8de21b94a54872d0ea2281c471814b145a0e1c9a29349055a231422284410b5a21fc13e8fa5144a3fbc511426b87561cb43a882c905ce0cc41d4872f0d1209ac1c283b50f0a235422f846113b20cbc222949f0b6e28921dac90914524d2448c831306223dc21d4c6a70d6628a2198c3310e5e1a9c1c5c36714750cc6396836704d71bc437286890ea2276c51d88e7147e1e149a4838908c21114a4f8a370b6e096631582ac8157038c1d58fb300524a64215944b1f8e0214164807301560b9c12c836713b608bc51a86af0e5e1a242c442599f8e096419a826b070a0e2450e8a3f0d661bc4397426b8e5a1d4413589d911c61704197872f0cfa1a5c33d86cf1162227433486270bfe0cc422f84250a8a1312198c627088611048708b5b19350cbe47186890dca1bc49a48a2d088a11041568b5b0c562892135c6cb0e5a1d4407086b312321cbc18983110d121b9437a86f30de23dc4212845d07a2005448888d700d216242e080d50bb60ab4134c62716b5096651c890506ce289c35989190e5e0c4c1888f71269102ae071842b28963f1ca5480ab147203fe1b38a26815752a40718fb300524a64215944b1f8e02ac2d685bb1f4a28d41b38a22815752a40148f2705b6038c19a8fb325321cb43a8842b28963f1c16480ab01fe1dec23085cf04d20d9c5038259144909a65048259146d03fe19a80ff02960d9c51f862f1411052e503862f145903fe334889b113222b480d86cf256219b45039345145902aea5480e307563ecc01492990e5a1b2ca7e83350ea210aca2582c91f4a02ac3c980ff0cd2226c45686cf25621a6c51140ff9f6600a494c872d0a8a10aca2580730c4e03fc1e8844126921cbc33e867b098a573207fcfb300524a64396854529523c9c16d80e3075610aca258fc7288a052c22e83ff013e07b41d480ff2a9e4fa20a5c62704fa115452c40ff84da09a478f8fd720e102ae19a86cb07561cb43a8842b010a059c039877b0de2483422f957d08c21cbc2198445088e1a5c33d91c50d9e0c7c1c18bf9116222d41168061113a1e8c0118669076a37747248ed9015607040a540e39f6600a494c872d0ea210aca258fc71e4e0b2407182db05c252a45058a4d145e287c07f8a4f066209ac95882591162292c44e86690c4e18bc529877b08be118422085cf04f909ae2d685bb1f4a292207fc38b149a1cb43a887790f0a294c22f84610dda18bc22284410bae0ab47d2827d149216bc52540e39f6600a494c872d0856512c7e38f2701fe038c1968339065e24645148787143d03fe3968751059227744f289db0efa0b743c389eb13ae279c1c786ed0c5e0ab42d685bb1f4a278a071cfb300524a6439687510856512c7e380850592511403980e3149a)) (q (ReplayFast.packedGroup 6 0xedc02495d5072101264d680830682017c0a083c323fa0edc17992e71fa219dcaab804904a62c42041c34101063f42060c09f07fd020e11d841108165104478834125ce2afc17d86ad018210c404182e12512176c32640c1a88219dc11d841108160d0452c80c101ca07ac0a083b715c610a414941eba88209f455f8a5901820d0411d8409135a0bcc33b911f03d61ab4208840b11e24b9c1f5896100ce04cc94485db142503061a080db018107ae10a81ea91c319f47e8464d96e63dda211c753160908ee1a08fd10cee51044b492e711c2235406d8abf15f629641f589ad12c20b2413e82f30c9a0f0c7dc823b0282013c04f806700be07ac50985db144a093448b89d911e2108c30e4a13813e58745634a098096112ca89464d91c2235455f8afb07d626b44b08b13145a282432683b727b20ff44b1d61d1b3519361f58abf11aa238458989ad145a28244b1808d0c9a0d047e8867d0cee510497380db01ca2bec4b093dd2aae08840998a1328b226747858dfb075219bc2ed4a139426149c01a8d94945b0d047e8867907361d243a593dd089e28b2504cacd0ece1d4c58b4963962626b41a08fd10cee238446a8abf15f60fac4b08a092aae0edc9ec83fd12c52826326831f14124f741108b4d15962bfc3b48b1495971d9c5654b4d806a3502589c8d516252b1e5638d6a96272afc1f589b89623176c1ff4ac981d2008a55fc0e12881296613e83412882036c0708643042a2b240f54963813e587469f43eba8820fac0b3827d01b6190c9388163042a103455f44f382ce020a1f5c3eb02ce020c4b183eb01d226b44b084f304420edc52c80e501b604cc2dc8ae318ce05dc6174ae38682555c1c8957f05c529660b392031491020e04180e52881289e52c818f02ee31824b1ca2706824b9c4b14a59864e0c8c613817b183529567dd8a54944f0fac0b3827d12d20d0417994a904e251047e88a2701ca19dc27c808314b23c224b1d5f315c60fae0b3896907d60884588896322424212588c42b15f5258e1a092e704fa25841f58221076e08541e18b1105c203a452491fd1626258c0bd8c27169a363a4b1c3411aba258c60d4b4daaae258e2ed957d12c52c4e0c783eb04fa0edc10a8b11149204cc08f817718c2342caab8a0921ee36d2588c16714cf190ca2043eb82ce09f41a08a67081a0fac0b180db02790fae533840f0816102417080e9135a25841a082f316222b04a2092e71fa2235460b867b0bb6258c94495f911e20fac2d54b1194ce10bc216829295f3246427c4a6782ce25a45768af915f6354453384fc95f73ef4a204a6788362bb457c80e902ce26b44b08969068213e45138a67027a0d6c47893ef09e52be60b3896929a62afe1a0813d02ce09f41a082f301b63ef452c8a1b157e555a576c34112312b1e69f8ac71ab92afe3218163042a2afc0f54359881e0d624d6c96104fa25a41a0916b0d661ab435b944101c22bb49388fb315f226b2424c8490e2d2be627c822109e6178c138814090b7143c42d4aed88c245ac35b944101ca0384356867704fa0bcc57685e305c23c240418a5913592bb6a2080ab12c20884a2080e101b609f41a08141013e07ac32184f313592ba678f925694c729c4531850f13912b8e51282e289e72b8c2798d5c95c705dc0c18e2e959b2c5458c875b16392b2e58c877316052b065608e2f02f63a12564c09f02812b1e1aa81b515792b060c3816d1ca52afe20a94ac94ff29fc55f8ac90b6a2b2a55fc5c1275129fe5668b130b6e2c420f5c39903d529f6364953d14db284c6534a6780be289a52dc6c50736555a512c3970d8e0944aab41eb944a07aa52cc399076e190c6a84a27844205024bec567144e25f252bc0e11e2129566af816d1ad9292651b8a491a8605ec6a54a4982e63c5251bc1892a190306183867d018128b6110845e92c303a44b08a2c90ab21545e48bc50b6a2f1a42ac85514a928b61a088d525ce16b451682e104f2019c5bb4a2da8820d047e8867b11aa4b9c2d680e30b4e0f449cb83eb251223c24b0d44101ca03841a092e711aa036c17988e11fa219dc4b0866f12c6038a514cae315d21d745764a259d9605724b1c24d1449258618f8a291e2e3c7c1e885ad07fe258442a89629453038c128841d081618744ec4a278b7e16ec49c497d927625f42de897293b33ef4afa427d86820e544ec8fd081c7038c5ac8bf504fa2fca512c25311e10e1e0c38715070d24a626984d114b5245e48b8921125a24a43518fe894471c548a04a1b9436307c0c38c269437063c0c18c72943323c420d91331c89285e1ca83609427284c50b8af90a1e2c1250bc5090a0e2bea509cac1157e14145634a11808a4f32504c045055e02824ecc67906c1275e4cf89b1099a26ba4cfc9bb14c2133c537499d87d241ca487c3391fe10e461a082f306563c7c1c88247048623c607294708cdf091c33748c7a69e0fd244cc43d1c0a478c03d87b70f561ecc79a8f4690d704cca01481b8bfa1092403c1812525144601785108fff1f24a3547e5838258123e6cf3724911e8e8f092488e8310e49e99209091a107c8c645dd89661772314c62907c91c4e7f9932e8e1317d405282b729c64e64053864b1e3a187207ec037087203f235dc6db1f421a9c30e469f888e51ca34bc1c1103519be12180228cdb1a6c2dd86ce8727) (q (ReplayFast.packedGroup 6 0x1e8a2c1c6910cfe160c42a492380664732490c2f505f212fc89149179e6e495248ac16b036a2682470c4a1094e128c63182f505f2573a466c31d008e113489893c6919316d448248b387fa569a43ac67f275d1ce68dd87c10f8620cc3d5873907b521ce7958f2d237521be782807c89931324a93479d857e029a3b4c2bf285d1ce62d993a08e0701f47948f4a8d4719fc18786de8c9b00dca24462f84be2d22312ca2b06ce28f229ec29b2b0246f228fc51f21e114e61fe85868a0f1e741ee44d38e06424a211caef028510461fe814288131d4c50243eb8d6e16221a0c39b0e950c1e1cd8781079907ae43781eb1ab2352c0b48d6684fb114404e42479e6a1f3a121c5ed299907ae0f58fe51a8907ae0c0816f1a8503a639a8b2681cb0c9ca5640e199ca09846ba40db88f637da04ec045014501260248341013a0c7c1e28221042a086c0708aed288225a427c8243048e030c07280db11aa03a41838ac908163ef400d8d8102ee2862074c0e90cde51644908915125a249c49186a3099a041c9e240e1868224640704147920a237c16588d681c3235413e81eb028e28f413e8a3b01c209f44ed83410092027418f83c5044209f451980490682027418f83c7078a07dc269875107d619320a3c0e106e20d04024809d063e0f1410a89d101c209f40248341013a0c7c1e28215043608844b484f92882190c0a341eb92d22984070827d12d20dc451840e18682012404e831f078a086c4b489af0682012404e831f078a086c11081eb0e0a235407083c70ea207dc35189b11372133436683eb916621d429e423b90e614e20f5c8d501c2012404e827d06820c7c1e28215078e086c110896913761df44d884110c4903862d688d922da0d04024809d063e0f1410d84f2813b02742d688d9013a012407085ad068209d2070c09d07d6038439c823b22da13ca04ec341013a1acc20481eb07d6038439c823b12d210464d7869d137110263c386de87770edc9f142fb8c5e4d120f5c049013a0eec17d83eb01c21ce411d81eb0732296c13e89b10812141c4d443bb84421e241e542fb84760fac0708739137102764b4827d14b607ac1cc823b07d6038439c834125ce027446a82fb15ca2b0c5868af516122bf428486a307210bee46a809d07d6038439c823b03d60e6452d827d12d21da417d8a29077610442118b008ed31a6c3528af68c4b26a420489b90a0f0e444de42fb91aa296c04e80490c4a0bec099878d07950eee2838b1c85f70fac070873912d2027427c823b03d60d0408f82fb027a0eec3b445078a0e2c0c1c88b188ed3393c6c58e191dae02bc91791428c4b0fac070873912d213e411d81eb068205041dd89d71dad02761f580e10e7208ec0f5809d14b6012413e822107961d443c589a7068225a41c192e7119218945868af5160e2c2481a86a30ed118964db834107064b9c46489bd206a23144568625137123265758b1d15b62c2c58a8b190dda18bc39b88c5115a18921c8c75d072123062e888d88d471a743518b188ed32304366473984362322070ca5701c21ce41108fb324051ce60708fb325dd193619c8bcc81c30d0448c823b14b6012407083cb043625a44d783cb043608844dd91fd1362133476b84118ed21d5c58d40e187d60bcc0f5832320920384208935d00920394aa0450796062b142848b1c89e726cc4dc85bf134510461a082f303d60c8c824813c81c303840d443eb86820fac10d88cc881326c44d0850913790fae13e81eb0732299a1c8c6cd11821ce211dc1eb073209f41a08167047608841c8864302790e464b4823b009208841e5878902ce0fac207834114b6027457d839087d70d044b4804914b6027411d822107961e241c8816703d6102497384d107d61042268c4310c3910261a089690092296c04e823b04420f2c3c4839109e60124300828c87d710bc1ad93d88723059c6a883590722192c26892e723a90e4620492808477059c0f58399013a296c024827d12d208ec1e583910c860fac6a884f904fe4484391864b09a30a4452a85070c9a13446a981831c5119366b081831c65141e0b681771ac635bc268c655053a2d721f5c27d03d60e641c8823b12d20d0457692e707d51046208818702f638c21f5c16709f2190c183935d082215e41f544119d0e05b472a43eb946a0dc453c4391a5de08ee11d9440860f059c494899e847709f452d81eb07320eec18391fd02ce190c4b4823b1bf6149ca2c83b707d60e442088147105a1a2c9a4844920e5051e0b38a3d133e051c722441189a20dc451d87691dad0fae2938a33082214a425e882d07d510461a0844911c24f6a1dbc409081a14a211dc1670c8608eca228d8c847708ec785867d0d161cac1db8a3307d70dc453743b78722142451f837115150e464e289cf13a6133c3ae8ed68477298c11d89d30a0a271a183c16712d20d0457c423b8a0e142453441eb868201241e295570cee0c1c13e82150436190c11083c714b625a453e8677060e3174a9e817702f607ac1c886c91f6613e43918291164107ae6158fb31989027652d804904fa25a41a08397144a0f14aab8221042a086c36486772a7a0c1c32181eb057a0afc04e823b14da0e46a228a26847709fc32241eb868201241cb83c5042a020e15e9103057d017e1cc81ee809308ec2058411135a0d04041805f0282) (ReplayFast.packedGroup 6 0x2e32564c4e109de4ae2563c7610ee62e5a562cb93172a1d745c54ac384ca4f22554c9ff13aa0b2c4f64a99863e169c7f947cd8f9a4102481d01d120528d61a58a3494fb380c6a2818d1acd29e625f84512c51274674f8ddd013e348247cc46b090914b61a38397119a0cac088852c916b0e641cb80a690570b7c4e847dd8b5e19a2368c4f1105501761a5810b00ba04fa10dc21b211d0b861a282e1078919c619e83c48cd318b47f794c30cd1124625984fa820b0cec3ae810511f21f643ee8fcf116a124433886d094e709945bd4007802e001c0794a6d824a39e2534c1032809261680e898494cf1914128864a94c7587c2d383d5004521c6438851294b717d43224a598902120c8514a57875a060c7ce4a55a84a0914a434a3f86de2b3a51ec0af203128ee210859086b313f41ac8a33883628ca4c0c1d9130128d612288cc8a9f153c3ca4a3388421872441c25f110528b636486c707dd28ae22083f7265928a65f68bef0ed62eda38fc315062207ca30cc6130c321092210c4b50842105489a47198e321c7c8494a2784ba1efa512c6230c421c142b390048a4314849f84635848218d44344a198bea10a435d4739811a39d231cd1bb0f8e22543e1802f0be20aac21f873922a618e2509c29b2455276e28982970e66192a4b0c25d12c12766a77933693af17b4a2d49d3a3de07340c8841522951e063c0874893a30d141228272939f4f440e384ad015e271eb0187c08977110c25d8424938b58340f749bb88523dba4d6c02f23e926a614d908a87e7012c2d083f2934322949ca499fa0f23d723dfc02f27421efc7b449618caa511a4a2c3fd285524b62f690ee9253114c7164927a3ca48fa492c64b0abe169a384c44508521a7c7b382b7266e1c22474c9a3136e0b3c4d544eb89d651ba470c779265d216e10a943690af1a7442d88570da123361d194f290ab1aaca3f46878efa0f1a1d4c15506bd0e2e35688e885ef1e1c1e342eb98fa441a13cc6671bea188a0fac44126d501361638caf03ea320c02680ab051248c40c98279188501360268c2083eb013461081f5190602ac62141f580c2303433f86930186122418e8061061e050402682c71906030c6578c2118da0a240fa9491291e09e642a8c5883eb049454c40e7824a265a026cc8301ce16b401a807900c2013401581f505ee310c6068c6d25fa3232073c0e7085224a403a869f07163d9a0fac0e70852018464181f5006a09e42d6854d075109e6026949103ea320c073842900c201e401a83d90b5a20ec1d487bd0aa20204348868d0cfe059c3958a49190e107cade41f581ce0a1c026869f179614bca488c9f11c2063c9b240e7858e32ba026c2c7195e0c6418e82f5009a001413c82eb0d0e23341438c9f0a9a49c4acf81f501ce0892466c27900c20c3c18e82f30282249407b468780c219fc18c830f0d260c7417984470d3e028c343814101ee1214a4190308d0f19fc34982f31796085cb0042eb84f2013400280610cfe0c3c349831d05e6131c24280f702820bac223869f042e028a175c2870d0e063c175427984f2059c46642eb85d630046528c3923c251ac44c48cd990610a47b3845580f61edc41a892684f30134496800d000e00142148c8308aa09e479080a322620a5c109838b2bba233463a89210a2e10942f28c8d196e316464f84372c5923360b38319063a07bc0ab8425010217948da438b80c2320c1ff838b119909e629781670852018464186910cfe0c6c18780350b5a1b841ff82790b0e038c82c85f52466187425084e30e0a3e3464f492d82ce1a7c8d08c83124f466c01a404d88520184641830f063a0134ab8955b0282087434f83a9083316b401a404d80c219fc18d830f0d260c7417982f901e603ec0a0848517961534842957d0832110402648758be210dc428485585ea0bcc17e8b5e8f470a248dc46a3891a1442343c061181916262f3843f10a1160e0f589b6858f15e42f68f812b823ddc41c836f271901862c186270b124164348867f0b0e320c04f86a304ae018443a8855187e0b1c15592e30d0d0b1e04f8c3f0be2564c61640618d46095c2c18c83013e162403082c70f4623f615591ea8f4700d461642c7a91630fa030c5830c4e1624351806500c20c6418d8c83013e0b1c0399379208e1e8c1558c388f471a4433f858716e62512351c5830c4e162482c86910cfe161c641809f061e1b840718c3f006a0aac61694ed0d0f4de466945899906160c313831b06321a1c1fe82710b1211849ff84411ee243e4173878b0d451626348867f0b12320c2c18627061e0c741fe82712b0e1e8c230806f0d461544a2a47a38d220c6c1fe8271287e52022c1cc830b062aa46109379195d160e64187a30d2219fc3008589124e15e4840831b061e1a4c37084851952160c1fc85a714e5160e33f830f0dc223f4348831b0b06169c8ba9491177d249e33f830f07fa09c423085e30a8a1b7a3d1c92d196e249c3d18b1f195a2582493cc83124e30a24b0cc830d2619fcad6848527f652441ec8831191a308464f93792a3a32ba496cc83013e24a673a8c828f471e8c646804108820fe458f83f08f4731b43d18ca4924f4de40558ccf242e31323d1c7a31906249c9bc8c20924f320c6578927188602ac6104927886a4ad464f8c21291e17b48d58c588f47320c04f8c39006e)))) (q (q (ReplayFast.packedGroup 6 0x3e2c230485b868e216a183c349060d25de223936092e31114996496d884e430a290c46d0a410fce22583f292d70e6ca9840c78e0a031a4b3c31122b12596acd93ba902f098c40b40c59e4603124afc4392411257622595ba92af04d4aa449518bce455249fc40d25a524ee32d90ec9267178487c48c38d8653f22f7c43b0bdd1e0620f94ba8d57061ca6040c780b2031c49c83490d5624ec20e841311de2c047d585cb0ba247f436f8679127e0e6c18387810c920b744618932927f24fc4bb822f12a125360e38e2a8d5724e44a6841b081655f4355821f09fa255a4adc93b1221255e10f801f001a088407a840b010a106c10c815f0a5e29243e54939927223aa4a6c90900b21d9c48242418482237a3e5c7cb043e233a49ec51b03dd24ee49d890d12f20162269c41d08360c8c1ca84d29277016449d894d23fa255cb0c893d12cd255e02c894d0eaa24ecb0c8965127b3eac02c893d0eaa256a4a6c94d0eaa1d5c4b5494d92fe1d844b6493b927201644af875512b924e649c890c90ab21ec43b46ab801a0f4c00f88550d56582c5858343160924e655f893b00b21dbc49c8970927701643b783d507a61aa449d8fd306d6255a49cc9651f5624e48fe894c96170f4c2748b0a96230e9c9f2495b92b625c2580cb010b712c361e98484957f2afc02c4b0b8d5612124bec6a70de21c9a4bac41d0826253e1cb95f6927b24f44ba822f129d25ce4be8972960b03cc24442c3874e0b0a55fc76b1211261e1898fb493071b14378909292f31d4c484496387aa2afa4adc939129b08bc4a640c7818e241249dc93b0ec61dbc4c3493b93061d644bf49378ec62442063c9090ece243202cc9371dd2031c20e8059081656743104937a22e031a49ac1c1221123f61aa909489ef551c92581fd23150ac603e85ed25f24bda0edcffb0c390166209890512b623f41ea82b107a22d6c16d89352afa031c00a803501462da402c894b1e01016606384130816256c47e84f7030602043db883507b211cc1ed856707aa0ac41e88b5b05b60b24026957d00b21074006801b003e176c60b91fd0526187487a8cc701f2076a27bc01512b623f420980c7120a0f5415883d116b60b6c49a80350146445c164804d2afa0a5c27b841d003631fc74a8e9327aa38d40f18f4518e2154a47ec2b1018e256c482805909ee102c006801508263c8449b941b08ba258c580893b1b8223f474a493b830648e42dd8908926f00547908937127525be79a883d2bd124de063895b006a16b42dc49358b5a0f5449a89370b7a17044b78abf12f124ee205841308b90ac6482895b161a2c2c49d82b1083a104c32483d507a23ff427b85a706260c7c1e482e68563102c1ea800d002a104c1e882db056211742d38b051f4e01a42dc4b0b818e256c585801516212c36063895b002a16b45868b119e4200d2586c95b0b5a031c585c2b7006924ee063895b083a104c2c691190c920b6c20c80c712b6241401a893587aa16d42db85af12762afc49a4b05883a104c324897905b6170449b4abf8d52161a4adc4f707963a94ad18b0492ab09242d5494b920218ac48840c79b16016627b895500b223ac0069299079501664aa894b09ee0f444ad82891d4a0eb473b8d13161600cc12e82fd04621fcc3fd87970f5e20e402c80c707b1256e205800d010d25561638ee8929713dc55f8ea50796568c4ad8413186213dc55f8ea507aa2c2c74782fd1296161c35b88e2929325241b7895492b713dc55f83cb1d4a256cad18b0ba912381a4adc4f7157e0f2c7528b0b161a050c7478f43075a256a586c41317fd2c2e2d681431297030c12f85751296505c49a4abfa846494420e83d5001a005420983d101564a64a0d8143157e0b6c7fe94170c922c344a58e252162389a55fc015001a506c0348abf161a2c2c1638e24961b0b1c77f4b0b8286252a4b9c971126a17044b9494b85fa15d44a54b0991c60d9c1ba88e723da2432583c8e311fe08bc46b4b0589ee3a0a581c8e306ce239a57ec5751e852bee11788fe89ef13dcabe47cb8042003400a801f11f513de3e58d270a9a151c57d84f703ee003400f8b030426085c07a8afc96073b5c00a84130146106c00f8cbd19823b7c6f18d8b1132059c0bc815f1c9d2bee2a684f7288a2bf227bc4f715f6362a27bc47307b220ec3de957109ee020257dc00d288a417c24347cb8f96153457d840b001a362c76b8085288a4d7c10f8e1901a7034c72747cb95f61f2c6c594452122121a3e5c40b15f6106c0068d8b267a0214a22935f1dae059c70c87cb1c9d2c06006801528a52bee57d800d002a55f410e806b07fa0f541e8800d002a01a47fe8ee51ef224142d7890095fb076c4794afb919e13de20d801f07a206240bb818f15fa2bec727815f036213dc7638aff806e10e48c3807c89ef007c20d81771c9e058c643840b2b66153437b84f70d62330c8494afd831e05dc00a841326c2421472c4afb8836102c00f8deb1b5a36ec2a6929d1ca1206e2288075097a206a57cc315202d0dce1b989a495ef01dc25c952895eb17d4222864a95df0aac5d44aed886a00dc0e0809324a64282575c42915b52b9624c947b20e52b8e01791a895b715447114acf894614c49fc4a7d94fa060c0c3817f1a952b365338fe10c892b2e23d937b22792b1e9b6913c958b2b145638b8f0eb6) (ReplayFast.packedGroup 6 0xe541b688e6837b008400f800d002a012408388f30d62051c58684e711f6131c47181f70ea21df44888083047606f211ec049020e23cc35881f100b20f1c1878349130624243ae8910828f012408388f30d62086c46781f10816003404283d507a60f2c124823d0d2a0c3c0a3423d862e0c8c1e241f18816003410d8085020e012420e841b07aa00841e980150826007c164823d0efa1e241e1804d11e623ec48888cf120a1ac404182490d2a1b1c9d18b2503e1092620d801f0dee1c6c0b18d50847b0b24024804d04921ac44c1823c8493041c479421b8092041c1e988f30d6213c424241bd809201642a087871211006e1ea83d10036168a083c04907aa008400683d3002a007c10d805904921b14378839b020e23ec48282590ee61a543538908820f01241248f1d11a63f0c47b81070736086c99785010de21b140de825707aa0f4c12c86950d5e1a9c4b9890f12110966187804d05920f1a124c21b047b01640248911120a1d6c46e8908843706f40248021001a005400f877d0f121e1c482891111f624242e083390d3a020c1c9839111be239c1cb882e83e3252c6684083810614220dec04907aa00840068015003e235c0de896b0b0a24444808905129607c43a887890f0e23ec484869d0b6a1b34454887b2036086c47f86af11de175466b8cd90e32160210dc585120201244b58911002a104c31a934311be0c2c16f8397058a1cec04180a283e3012402c875b12123f6c2eb88ee837b235c20e8413037a006c2e48644837b25d40de8345009210741ea801508260f443be932f079a4c247fc8248837b10741ea841307a20b7c124414786320f1207fc5791d41031e2ba85791d65020e28085050cd623da024c083009218041f585d2809308f404180c7009224e412c957d0a8a104c8838e69028e1e3c205841d08360f541e980ff1d423a6c74e861d256a159c35b8e09291a3f4c9378d7081ff0f4411e80c7009224e412c957d0a8a104c205845d010610741ea80151d42187407f85670d6e0c54188853903de028c68a81171b96404c74b41478816104c22e80c7010608f420e88c10c3a174c750404981060cf411e804904b240a44ad404981060cf417982cd047a0f541e883c506420c7c269897500921adc35685ab0bb616e207fc41d08164b9c30e40c7859a235c48680c70ea2020c166848f067a08f420e841b0816003400a8147072e236c33892e70c3a143c47f80ff0d42239c1b886eb119e1f2c0f881bd0436087c47988d300d2232c27a84cd066e34a438b8ccb04b629a445f40ff881600345fd829103260212041c0ff059a123c0a3839711c6243411e841d002a104c1bc836f11ce41441d480a30106299c16040ff8c0e0b3446b80ff12190de648688e306f2233a2dcc2cd0816003400a841300d216e422e46078c0e0b3411e848f26fa256c3c5957c8c0f181c35486c307aa0f4c02686952616181c20584130ba21172303c2cd160d174e287890c8a131424469401b883a003400d80150826007c1e88a6714c61912247c8d7120a0b3c47542cd859a180411e8607059a180411e840b001a123a1f5c3d507d50b3620e840b0cda1874166833f25cd0b36205841d0cda243406382cd0c3a174c3c790510cd119b611e828d11b519a64a38948859b0b34122823d068a09d4415841d081619b430e86230baa0e5c006801500d619a4145466d868a20ac1cb840b001a181c1e2905f1f7e574c7698e150ccb2d9c7254607851e236a287c8ff0c0e241219dc50f1b190b36209841d059a192c2c2823d121a244446f89051202031c3aa9035118a21fc4568fef11fe174c3c7878d12121a642da86cf25620cec47188cb05e61adc11084d30ce1174e2e98962859b243406382cd0f0655f2124c6490492169c2e4c5cf11dd16161ea83d112a90b3648680c711d619b4166877f2af90b3646f8905059a031c3a8841d07aa104c1e889090d320cd42c286490492169c2d685cf0b921b3c9d586648cdb19b40634585a3821612336c5452af9125e20d83d308260f4424b9073023214a2335c3d307a2046424f46698816003410d808484cf1adc2c342598aa255f211ec23d121a099c12c46658b5a2414063875107aa0f4447f85d90c0e16ac313866484cf16b406389050ea20b24205841308ba17542eb85cf11fe242448086070cd219ac46f889b05be22b447583350cd90966205841307a257841e883d5047a3ff4480890504b216d42d7890912c623fa12cc09f047a0f441ea8ffd121a096416d88da84b32404482841d001a104c46f86490c5a00d46cc929902863bf430388fe847b0b2446b890d04b203fe48489050816104c1e888e50b8222a480d823d04ce013c22e80ff07fd08f6063875107aa0f44185823d047e2afc46f890112222d6c313933481ff2394458889d0b821a6419c80c70ea2102c209957d08ba03fc33585450c4e181c47f85c712961e0c8e088eb0b0b0dac4734259818e1d44164840b082616142d689052afa11743c5877f0b9623ac48882591201161646c88e311ae102c006801508260f4422e83ff00d216143548afa957f0f541e8823d047e237c5fb890094ab4ad468e42678672099a4a3c37506d6251a133c2671fce239212cc6e7071209624bcc9792171134e1cd84d292ff027c52a44bb87a612ea343c39b0d0d0bde1a182f692f3)) (q (ReplayFast.packedGroup 6 0x1c9427e49118796270a11ccf75047121ee0e0894c909f10b4427861c8e0f14dc38384d88fb34b3c3ec887b1f9e21dc92d490f8ace4722486c1cd05e1174e145861e80a70974a078f3b00a61f0a23ec47708fa212a062c6e50ba5014e062805292130ecc29b820a920b06d41cb49018a66505247fc4a30a66144a47dd30b0ac6131433e858691ef01dc05c802291e71dec99748f18b6e13fa477cbe30c9123ae29990a491cf0a34a1148e3875a2cda46fc9e513c616ec4f348db8d62135c39548d788f64db48e748d39b0211ec6a448cf863e3f847f948cb82f23422464c227045628d41724241848216aa462d21b0849210e5be8fa28e870f2c5264483890649d2327c7430c9d166e2cd884291834e1441f46eb8bf21baa45fc24114c5226e44d8dd89163349404f8de0915b271c7c144b7896e109244ec0092571226e04f8d1c910f0adc1bc91f090ff02bc1f546298fae20f4314482fa3621872415c5f523a9206e0c78cb09003417c004842f0feb12e48c147f3833612e421784fb0c2e410c95c42a7854e4ae23d3c7a7173d08d63fa857104691f9670e92951de51e7e01b879e8f9702bc1aa879f8f0e1e7c202941c8f2f510c42e478b815e0d54a0882fd0fce1fec4048c5e810b009421881a901091e1e0b980af06aa1e6c3f190ac87d700dc1f5477f9c3a4de4680477da39e4774418475d8bda4ba239dc16d036a3e141aa86b38d661f0239bc1b506aa05b484a473196ce38da38fc19324211c6e41891ce8e33221c7bf471784c22dea389d2db1d411b9622786e48dd712f421246e5897a17f421246cfa4b2208a1b6c1251a910c2e22985f506da4e8c18546cd824a3692337c66f23791ace3f08803212909fe22784b3164a10bc03984d30bfa068c52c827e860717d4181845327451ab61d690248d43419483f92c328c91a76259845108491a1e3ac8a848ce70cf41804671abf624ca337c29b1ed919b638a906a87c31afc36083e08cd7065c334c0b9253a127a321c1250fc918fe81d82a12abd18d60928e0e850b0a1441046199eba3b52303d2530d55174e22793a31ee610922e4c1872a4251a21c0c2fd0e220e022dcc1731c5516c615a95f48b2b135c262400d801a206a2c8c00d0c310176006805c89d700342754585801a4622127c00d049d1606006866e821700340854541801a23c229cc00d0b21046e006811a8a1f00349214509801a575a282c00d226913d6006863e89e3003482344d7801a4d22269c00d1e311326006934a893f00349354497801a3d92212c00d0849123e0068f1a804700340114485a08a13243d9442182f238aa12ad10f04a90ce619c883e883b4f5c805441ba82e1cc2185c00d085a1644210830a8827466ca4588310b6e577a205cd5121fd0fae9cd91de83670a6c0d943d58be20aac7b641b386aa06cc91343d388f6135a1e3c29b06aa0f1a1e8c5f1053a46b21e3c1b323790e5e8c2914687274aac74743918e020d921c4c7f3050b3e5c14240d790c21f4406b4303801a17d4218859108a601ccaeb83030842165c26891d50e26296a1c2c5f1094e0d54b04887486f31b1cad7436d8bea114ca7193a30b2e0c0a19dc173139d0ce641983da860b0c141ed433587361df4997430b85164c82182d125247d0c0e00685f508a601d42168a3b21e90bee14e825d133d0bde23d8af085e3064432142df8be20a74a9a911c859b0bc43cb42c5838e10f40bc910884d33a6c0558d8084b3129c8294253834612e40f9c0b9005249bc0af929d03e61c7c0869225060603ca126c71f100207ca124c42d24810906006824d04a6008a11ec00d21e24e243a5423b94ea16fc540421ba72e3f845a141f18cbe42aa0dec1851269051e0a38eef1d5619647794147828e3aa43288eac828f195432f8ef0820f341c70a4105862a42ca041cd2300b339fc0928e14809338040b68df6804314cc6c0401f854248aa00dc4a32a7100569668fb72995003600a8059001a0124475890500361dd448486a713060c3ca2b401b802a016400688eb126e241200ad57d00920f541e987510ef6007c00d858d00420cd408282f30d662414488894b0712041c38c86950dca1cdc46288ad002a020a083c31712310416abe80490ef62444010801b0ea204144718107118a22b446492b0820f007c1c4802100361634abe80490ef61d44482894b11ce16d439b92b10ce622a443d859523da0902082c01f06ce238a010d57d00921e14484401baafa01243c28909120a006c48086c70042041400f804907aa0f4c58182f50dee1a543578b06820b0084abe80490ef6107420985850c962c2400f4021aafa01243bd801f0d8e1acc1ea83d305e61a5437b80210dca1d441e881051152406c48882fb0e6e09a446f410580921b1c35983d507a60bcc34a871b003e0cd43a886cf0d3a3ebc479401baafa01243bd85ad00362402041c3eb11fd00861c4838512b1007e00688ea802b1a6c2d886ce801b07c408380490042003400a801f11e6051c0fb81bd12d20c1419e86871196030c488821b05ee0f1c484878911f6020c082849711ed086e0f88049037a0cf43438911060a041c4798969028e086c467840b001a021420d83d308260f441908399253a550c11288d3093e139c19d88f6837b012408388f30d62086c467800d0042005400f88e3161a139c47d81bd047a) (q (ReplayFast.packedGroup 6 0x2fce12f8f4c8f7f09943df4bf185360a746f04bef8e7a229c323841f17db0fa48c64be797ce385a5f5c599089645dc9cf849892af028c002895697cf04947404be39daa478c70b4be18056008a1cfc42f033612e4144904302be4ae4988839f192a25ea5e9c4b9033219a25e8d1f322c92f3e7dc946c979b2174a9748858bda4b2c4424bc98bda2f1e965857911092f161638d22977b00d46734bb7886201cc22886eb03c6208c93b80a68d6b10b421284b5091219ec35a90f4976b065ca25840d03e522660c78898913b10bc25c819b256e227427d4bb38b9e0ba24ccc1251331075e15981d6976338ac19d8e7a96af098417e8b56871309841c44331808e1134787895b02320cc42c2466d8bda19b2555c487177d03be0778486954f06d41994aa5954a2aac1b38aa680074c6400146b786121adc2ed47d5a13e44ac3ea40ad864a02b25d0c39d12f519b6253866c82f7061c0bd8e2a973b51dc1fa4b97a33e21d2380c7b526291bfe37f8700942b08b4011497b86c21bfc50a43cf81ea519ca50897a855f113402393371e1e0abc0ee83ce972b2fe47fb4b8f971e355a543c1d9281a00440f38451097e208c97690510d162a1a050c5f10502301414b83530142029c0088c9897270494705486784c23b82336c8670cd919ae25f866a971f129c2f88c7a971b0a242189299011200a40d4486786aa219a380c701084907f605784a702de0f4c89e917d03fa3f324e5c14313952e2e38a8579259a2e1441c8405299d2e169b692cc8c7f195431f408588a200ec03a843125364b0483f835b010a0afc85490e90496123a5bec4bf26992dde4018f5d1b112dd682784051f1d2da63e495ec96bf325c24c80230d1e08b25aec1931c912d6691288f901e92d5e2bc93bc969b129ca524b49a7ea44f226dc18b0e1a450caae87b9080a136a4a5c56f12952d0ea148838966f315c751446f97fa361a1f8c3f1286a11ba58cc47b16312c9e9558e12964b129c2518e3e9643128c21d953890d706c443548838cb2220a031c39b00c51e0e3c182bc8ebb1d7471b4b1d9cd234540928e0895f7020496587b28e430eb457d42a7833612e421792df09f61c84153409390f6024a58dc43d095a05b44aa94e6963315e4a7092cc802b179c00a4a5983022962165d1fb059648aa58bd36f10c6473a2c4c5890d2d0e6e3ca839b0f192c5621e89628c0b1ecc3dc95b91f0e18149c84583834e160a589c44b13e1052e93f814a928f09744a34b0d8c7a0fd2585c705193923be20788ee961315e4a9f45898f92162255fcabf170a2ed2583c65b10f30ecc43c4b05887e4a2a581d5751fc64f82580d51121f6545a49ac1c128d6494c49a4747a3e64faa37dc6670e8e1bec2124afb824a534231dc65b08761cd414e863a85bf128c32d843b05bd1f9e251843b2a6d1e1e85f837a80030bf4256878706aa05cc85687e700021f8a31dc5f10c763d7248bd1d100f9225e48b807c84670bf49e78f25046518ee44b863a95e71c445634af18bee16aa3a9cbcf17a61d4c5e84a1594122fec03b842492b30a8450a4149aa320522383c41517c112962528706920b05bc482430b894e2562181c3030615048632c81208c9f113c32748018326200210dc5ad04352afe3b78abe81cb0c6c07246758d8219d240bc6c11ea11a6e34d881692a31afc4a8454f8786153a072c32501c9053e21f814e95c30d0415e4adf843a01ba563c18f1f192a2633d86890e5503162fa807308620312543c1d92a85102650084091405253e6ab81731a910af64a782bc8ed71dac544876f0eea2a1a544ca4f0ece29423bbd0db2ba258443bb8a8895072a04542875315052a7e5f48be70eb22ec23afca4d14720dac5414687949a1a1c54146258c4a1d7c3ba876315111d7e540875f15091dae5418a810ed62932237c46f004529de7278e1916ce3b5a1b8ca77153e2e741b88ba0829341440a48bfa957f1d543b68bb694ef2bcc570836f15bd28a61d3823c91bf07845ba448b9452122c5f5875917651b263648c3482c702e417681628c4b2934527875b14a508ee46f823b0b8216f453b42bd94ce0af43254375aaf218941b5837514390e8e1d383a30c9528fe56b8a3f15a129a61d58b6e94c715d411c4a598aea0f4a51dc18107a52826380836093e341440a4836093df098474f40018ff61f4400049e785fa368a35cc17b06aa1ae24f1c18d26c5278619284991411273e12e89e0938f0e9c99749c593de27c41b389f2938700bc16243899eae0d541c4499f8e221aac1d881b122d20df24c1d1f7005e47e404680351d3525d612e8973805e409a4b4c179094e41524b1c02f0379256e4e280a2905745c4415495982de06d421e853312aa53c211cc239227925563f787ed0fc23cd49c54331a5120fd200cc0190661253629b81b50fd10f4e89e886307a5252e23d8ac68fef097c3fb43b9a43e3b42156c2b50e7e0ee415649498a6230724a3c25f19d124e6ab3885c8feb4c2c467874b159916060ca87f481b315d406c42758b0209d22e4c4d10e0a17222f0c61f26424bea12ac42d097214e209cc4a529fd01c60c49198801709c400580712226178409881391e6657ac12a4937831a0ebc388908d26d20e0249ac535297d241621c803712091e7e05783550f3d1ae66589369284115762ae92890bb513f621683090d72) (ReplayFast.packedGroup 6 0x289c6914389a3ee3452108c08b00e6189c012941905aa3ecc1088ebb1c9231647094211887e06fc150865904be193460041bf986a38220cec2a104ba457c1d692f2811710bc039819d26f20a24045849104224d04a0483ff28e6138c06e85e519e637741c48db281174de40fb8289011610fc63a8491022e06fc38b8502833b06746ef90b11bb9140e61a8cfe89fb3854725928d1a4512460559180837f348470987d51c9106767d98b73037e067470941bfa16230d470a414f9b0206540df8d3d19ce00bc24884fd1b0a0fdc9e0814e89fb18e46734491a51e35e2240cce7046b47dc6c241bf832a06fc69e823507fa10fc9e08d7109021104a18956f0b1a52646ca865b23b112066b882a10c4e35e43878f40846b36145f98d708457097c1508659046906fe69e84270456009c24083fd02a209c4a0d806f007e04dc0df44818c4e30ac0138cad286201041fc943f293a4f0422dc90b1e190b562208cad28620fe4a1a93c1023508ae213819503ee189c11583fd02a209c40378c93058724cc1a781be845706542138d85045605446bc422b806e17346c38c75029f360c0e0814e832b02640ca8e78844f15ac7a7419585aa02640ca82271bb2188ca22842b24a24afc1fe95d302ce116c74d8e0f1d6e3b3c51e8e44844f0b5404c81951bb2089c8ca81cf288a34747078eb71d9e08ac769923103260004722422b8af23e0441c8831111a3cd441e952727a613fc28692451751089e92883fd04e22b7c23041959b02026616a80991aca073c0ca40158caa00520e7c44107ee4dfa0cac195039e37020cfc96d09221ac47e5819e839f189c0e78e69054228320e7c3fd1a22289c73441959aca42040e7819504230a244a19340807b02ac0128271007a506a0e7d08101560ff40ca82892682066c7158d111c02000473d41959cde39ec73f8f810bce1e7c41895c11d0649e4382854b183638aa01ec06f007e00f4338409985aa189c3bf8099085e06842a69445270213f484093cb0012073c9898211210a160420a91212b661ac430d88a109121a3c1618227032a08aa161c9870b563dec2ed41cfa102420ca22854d034242144008ef7034210bc1e1950f044e0656acb902b1f81026669e82d5032a1dfc04c8ce6833f148c2924099839e189c0cf908109fa15341649367009a4214acf841508e61204ad98c231b0635e404c8d8704221c749168ffb1b160b0c63c91b90e6a1ddc7e38d5705ba0aac1aa8b988133421420a95b30e0a00bc21f854d0c4e0f6441c8831111a3cd441e952709fe4d5c286854f0a06142c04c82c30c5a2fa22a7c43f0786089c0d895050c5a02620cac77f032a204227ec44107ee4272161c54d2b660b0c4b58226839f289c6b841958efe34f4673802f0a9a11848428417082a420421386270f7e153c6c58d491b061cd417e894f1aae06540e78c9d09fa1d344508ba517461dcc5d3494f828a30b22a7d1d50e4617442a747bf9b0e421421990810a9a109c2f387bf1aae2c2cae047bf828a179c6a48d83129e309a3cfc57929d51dfe1fe83dd8a9a118216ac2d507ba39e21f8c06b286a123a1eec2d507ba3604768944507e231fc6ec86239a3a289c74d43f187e2188c68d8dd70f7e3a62311ce9b1ed637621f8d44507fe31f45ab828918c64c2c8dc43dd85aa3b443118627288a0fc416a877f1d6e10dc2c783dd0cb247621eec2d507ba42c4755477f8c4e51141f893790efe38346eb8c671d851dfe9bc842b2ba6511402790b11bce1dfc3cf8e548c47360416ac2d51cfa2f045bb8d650c4602ac62646238c4631366e08e690f7e3442311c4410c452f0673e8d651f662ddc6b28dc117820b246308c5a97832f0468787bf1ccd2f067b58e6896ef39f46b28fb3207e2ddc5f98c6096ef3ecc81f8c4c85ab0b545e08c5e902334f43138ce71ae2457c387cb770f810b5616a8d850a9a31c42209473220e1c3a16acd3d2926189c615423585aa08d44084449889212cc21243f1885601cc220802500820fe4ae983f098ff110463d8e7918fb189c5ca8b571da12e5691894730512087c1748b9505c92d5e7078d1d16ae3b4a63dc42b02a1319e2b8819c8c47109c6339473051202241cf84ef0c46179473e8e2b071233bc61a8cfc98cf39f47008d1116ae39fa5e0c44121091c3e6c3856f07b620e4446870f2b61148e16185228423084420a908487bb31846c08bc11b9a3aa40b083dd28792f06243862726f20ffc9ff87a3285a4c2c6318e8527ae163c5e04c63a7fe1e8c1448c950d5e56343954c6198c2318c6338c5f1ccd318e6308d3b1afa30d46a34c6198c6319c6304c718a9a3172633c42d26f20a241ff808912874ffc4a1846098c7361447a8d3c87bb20fc2ba83dc989b316c6268e7c98c339a462fc54d212231761ff846098b731348588e7e87bb20cc1ee4c4da1220ffc6264c59806e44e2626d09d03421534ac68ef6940f106c5034c3f98ae3a02464c3c32606566c4644c358aea0672617cb4307b130b689c8d56985735e46c288f51b1130a61638d86983710bc25c8c1a984f071c8d34b8b88f606345c54c1f9e3e0b9a0fec47b03f92aae6cb814311a62aaa60dc19b09f51c3e3878d8a980b23b473447fd8ffa3d22600ce9717e63aea5ffc2c1298d0676795947503392ff69bc8d7897f312b46844bf7897e10925fac63d0849)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b409a95eb0c920b9c2d0937284cf0b24026854d0bea11149d18af514ce191415a90e50b3e443413380f689f315442a68c8f09f1238622284290bea172c2e885cd1fe6238430e4321a65e271c1908311027e088a317c5750c5d13e622285f509f22a249078a99265d24160129251120a08749ad4391aa320e4421248fd80e610bc269464d8e2a19322c5c70d159d0f0e21c87d70bca229216ac1b1075d0ab62f69044826315c41308b80817b426c2a383c30a5a23f2032c2c9009a154445d958d07860ab405e959b05aa4514098806505920134222855111760f0c8ab82ad0b16103c05e82d50c92587c2c2495d8aa2148c20795dc8a5b14b462a474197d6176633e917887e70fdc1f98599246a3d4c2ec44d589aa2112357c3f7089e5774ac6840f12b9002e1fe800a8aff111439e85450e810fbe222859907ee0fbc322939f2395044601383f9195a24140888ae8818b10ac03984450bea1094164942b28e60a2428f804d137616042bf857d0baa171c06282e90f12186a28fc42b00e611142fa8425285651cc144929907fe26ec2c080050d5e0fd43228ff30ef6147a477c42b07f23cf2025c4450b32241caee804b11dd1826386865d0c1114b6207852c92d724c4918495fa4a2068c81f494f8cc627324a1c07709721092467c9110f651c7622284290bea01cc212856311f6154c907877b09a11ad622284290bea145c28e8425200e2bd227dc4450bea1fd20fcc4450bea30c48838c8b09f24d5438e84ef09d6233c0fc86b51375067e2218429096611ac29f819e88d710a4391854b09f611ac98346af8d5e15642c349318bea10a42228073126210924a0c5f508521114039842524a224c62719354923b10a445b45958b2a1092467cacd119e4cba35ac34105ba2bd2291c3f712b913e622284290bea1fd430e44b592822b32244c1a5011a07b42fa8445274610a499f8cad07f250c40fa8b1f2af6167c50c83cb0d5a122421284eb0d6a43d425a910124263c2c99980cf0c82353c6ff8fd51c3d122648e8523126111ae27d84f9276611ac24449418e96186c18f8fe0890712e403b842509060922126c5f5085201dc22284250986143c05c819713e20932488c43d1e6a211c04b8513052e1ccc57a424da98a0e8c126490b859227242a583ad122124161fc91908a4f11141e58105130a1cf42a296270a4e14a4236899d22b923f6213840d0e7a15148c683b7219604648a7429185920a42296c5450a5a1182464c427088a2f4a3f6c1c1263a1fb4a0a48a78536070421e8097111751e43e0444f888a113a296c4450e7a151445b8645081a2fb2227c3f70b3257748bb888b08c10a4614889f28777113c39e8a670a590246b13840f0a8a1cf44538091077514b622785450e7a229c55683bb119a14b487e45df884e14fc2ef427f8a7e09fa450cd97139514662b895e4882717b42b78413221509b622283f9195a28b40a8943f08c2125428c840f04da57ac325488b881e56d243fc88b1f0e40ca43dc35512092116222873d0a8a22dc1db8461081a103c533918d07f2191408c8f949023041c4cb474192be1d0420f884516d214a2400c44f0cd51fce2138be5007d1f56221853f26d5177e1fe93928b630ff413885df0b62495a1f8d251005201cc95f844107f201041f841f3835249420afc1971f6610c4928815f088619aa0afc0b9032e00a40f98b5927b242bc0af445ba57e116a3dfc3fd26591e8e1fe956e8f2b110c5fb47938ca229ea3bfc47312d9057e0cb80b902be2824a6242118582264201fc03f04211c5e8c788388e1f2504a6d403d98f60ff401e4707a6f22e543d194092616318a22dc3f9008232b4a18943f08b601aa338c5792a064b32326c57104c25372198c075066118e66098a86810b4de404241f3832e07ca049c43d0125188e0278b1c875f05dc47e4381875e0e0230dc41f0e0d048621b81208b9b111452d40e5862603922c0c4292661153e214923288e313042384539885214e2287c4290a1d148e6a68077031234e403981691ab601d40e08d368a1b061c4cf4381831a0e0227bc47b09ed142e2a888c888933fec63243338aa25634a04947285ab02f460f42c38f2643843ca403f884e009ca0d827107fa054401f82c300dd091e0d8906910f5084613883fd084e0544037846105861534649419d8a9a4444a394003832a053c0458211033a12440018a270922000c2f8866f066634640e094c908820fdc68f8d230a7e4cb2001c19b087e345401782ab000508ae1d682d0833b0844045819d048e02ac513822a848f02ac5538e36833b11241238cff033a3822123c2470a16049416a450b848e08ae150862704563422123cd151c6e427c1238b04889307dc09d81cf2102045c0f689cd1316112467f8e0b009238444b78935106238647c09107243a3852224c12502fe342468c887f1a3d084604581f70c4e4afc1fe9251283200f49e08167022e07b422482a1042111267d98e091d3a3a5c43f8e3680070ccc04a81b100061f02115c3ad058208aa16ac02f04ba47fa115c1f7036a27044c28a0a84230b044e0408b811608446ee822b1b9633cc32c82fa8457377401280730c4e0b546e588831ba908460458211045634845138e9e84572fcc115843f085e01cc68a900104c24f245bd8e971d3a06d429f84490fe638da115c3890456) (ReplayFast.packedGroup 6 0x250c3028ce71a3e3424498923103663452302c08d001610a422285f5128607b44a08d651af207e424445a1801618142d0867323c639e2339c0370f9a478c76745a1806e19cc6888d1f0b423472339c4450ce635949bc8c311cd24aac73e4673806e10a422285f50cba01cc9bc9251084a4d540b384a10a5e4d8c7678aed1d3519766c188d3100e3602302c037087210a422285f5011a250c08b860503124422302c08d085211142fa8943022e3e0c3e087e10c0a01cc4a084251a22342425080608c0b360c6b292a51aad13f679a852f085211142fa81c125e2244414b84a115ea109403b8fed2041137623d883110ba44f448784dc80170b1c70a865d0c0a0b1c005802f011a13f42a38ee10ce6361c8f18e751da63a84259842704ca561491146738c0a465427ec2c7001600bc3cc82c70016013c6c38e7f09fa4a8476984910e2519761638e150c0a0b1c32e8547232a361c8f18ed3084e17744328ebc8cbb0b1c005802f0cba1e646c3465d8c0a0b1c0058e7f241a073c29f8ebd253e3b4a302c2c71c2a1974163800b0c0a19cc6c38edb011a3cbc7708e4b23c639d47698ea1084e153498f847315c519ce3028edb085622ec77495ad1da6341c5918ace8cbb0b1c70a82c70016197461486730e723a847628445213a0fdc5098ebc8ce700bc73f87cd1db51976222842b0c0a56b4aee8edb1da63af425182428c0b39fc3218eda8bbf47dc709432186420f6226ad5ad1b01104e29f920c882339d474d43eba49a38da1e9d2a11cdd0f0e25381750e1a2e121ddc8a50f4d0e8e73489ad1cf90a561f78e6f04870f0c38d41699cea3a72095c4272bba35e2065c439015e4f440e383eb0f82032c551400b80162f12030c0af02d206d4456400b8016018409541df887a070429984a313b64bc2030c00b07461ce403081df0e72047c39c82430bba0a5403e87b7106a3e4c60288b309aa3b44772847b09b50a568f18e9a84871ce414a8a131d36058474e818b04850a5650995ad1cd1090e804914309461812030c3a300161ce403081df9d7a23b474b406180161ce4030811f94263a82030c17d2476018408f8a131d3d047e0be85df023e11ec2c9411f94263a6a030c0370f9a284c74e400b8746002c030811f1c2a251470489a91c25047e1d1800b0ce6047c7698ea10efa3af208fc3a300c249440b389450856002c33981df023e0a541dd88bb18aa39f42978242877749440b3842b077639bc7608ebb2ba61c3471e84a712950eee21c93fd085639f4ae988191c910a562158e692ba61cc2121c56f25ba10141e941df888a047c215845f0a5e337208fc9451d3626a476840619a92002c33984871b0235e46b88d8711a60184032c9a91b0901861fe80611aca56346c5866114b9018601b88071b060ff4af782431b15002e339811f001625140ef8e151c26104c705400b859201842438d871aca234c00580651b0a362c2b7865d17b610445e1411f8ce6111408f842b128a117c29781df1c1e0e1c70a41df96e654aa08fcd490ce636046bc8d8711a6060408f91cf256a20dc6c18f87108a4acc6c5411f9b0e0b240308be504e2562c1fe840d081e01bc5dd85ed023e14bc21c8d8111a6308c24381f729aa1c3c6c18d570776386c6c581df0a3a216cafd9589052919ce33986950d6235248488e008d631a5404681f70d6250646fb8e09210251740f686f08d63352434ac6950d6225148488e7d1cfe4ff473446b19b0e35c42138be50d611a5604681f70d2a2514a0c908103da045c3788e371d3a3a7c95287e3106a3e4c75046f183ee109c485852f18a91a566c38d791ae21a542ef86b1a7fa361234ac037088a360c924829b27fa1f1c6c288150f46302c6c54673884e111479e91072b5a2f94840845f0d2a109c046807324a212442088b7309de0e440f6811716622cac1b5836f165a19cc59446959b16361c6c2856f0cba0f6c41c888d29c919261d6871506f9168623d88068ab3208483e43f388e21a521d1c3a31a4615641d183f319fe2de468e43f38746348c2ac83a30af21ce468a83f30fee34821d1c5590e720e8c99f8b731d421fdc77043a38ab21ce499f83a32926192470485a11c2519262bc90091da23a6c2d0c65f16110e8e99f85790ab21ce41d18e090fee384a1d1d33f0af2156439c85a1074640249fe8ed08b73109c3ea45a1884e05422acc55917890fce1f983f727821d022acc5590b3f241481f4559a67e0fe479e8427155513e60bf85b889b7198426d43a39c123a7c734816102fa15bcb194335914e090c68f8d270a8a21944d48d208643218c95942bda63a4592096c6890de2483a004c445210a42248ca944500e610a42fa84d71fea3fac4f8859513764d7c0c996310512002415e815d06420e8c09641cb885217d42228073084a4654844861b210a4d5479f94452746160430e8289242615642e3858726161fd447d867d0cfe2b84589890513c24d7c0c98277001205741d1821703960d4419542bd866a0af21a0d1ed1fbe2bd2133c19101ed088e21485f5044626ec30e82dd066a2bd2111cf3f09f20ffc2a8826726160d0209ac6b111f104b680f8af4800f15442a68445085217d479e84f907fe04b411181350c3a167c00388db01ed167e4168919205a135a09ac4291e7a13e41ff855104ce4c2c588412d859201342fa84452746)) (q (ReplayFast.packedGroup 6 0x21ec76941f9801202ac74b82691c6e129c0b781f887a70fac163829f1aca35e46c38d57123a06d46c5842107a63602210c08d123a362c6b28d57036a1114284814906aa0ec4497890312a50fae163829f0012143c6c383e1885620021e9c6071f050a7e1f583d30012023414f83e11cfe39ec0af81b31c550f861f08009011a2ed42108eb91d6e0c2c71e4421811a045c7c187c10fc2200c21087371c8d108604681171f061f143f88901036639121fdc94507f5107676988eb1c950fee38e9354853f0a7c1e983eb07c200240468ea11cd23a5c134815f10f638da1f5c3d3053e11146c18d651af235c46c3843d038217d47c187c510da0fac6c084a30a66144c39980fc87d710a42228c230012308424181b31aad0f4e14f83d31d7239bc4538e9687a70a7c1e983e1001214f401b84391cd23a7413492490bda1f248a443e19f6600221e9cd831af200dc6b2829f1ae2222c924429f888a00240558d831aca35e414f8d87085217d401b81c1087a0b240268009249203f43e087c50e661f8443683d311fe36021e9cc23090654446ab429f801202ac6b28d83038235e414f8f82859b00240558601059201346b28d83053e51ac67385b10382023446481ed11410a7e00480ab087a1f0414f951f1b010a7e3e08009015610f446492c51aad099e0c18f62849b42ec01b843900fa4e9c7bc922b0f661a942b5829f107a0b341f093d309fe1194434895110fa41143eb86e9109504b622284290bea01ec80592390f661ee423985671f0e1874382812d049a20b413341df83be4faa19dc26512e5077e4238f35227617940ef42bd830a1082126c3fb211a390a070c94701c1090e7b693b083f306d421c857f12aa1aac75241cb96fe2e242668b9082030a6c1aa82830d66025a062c10110310126014824c801726ec7f585808013002c02482870012072c062800b0092143c6fb8e01123e24740da84fd1c32150c707853708022bca0e5c0c50016012428780091bee013c2fa84450852352403988fd232a1b9421284bb1c1e380425081f91c12072c70583ef0bbd072e0b781b5087215fc4aa89091c3103160058049001200bc06282870a1e062427e91e324ba39e2062c00b00920a1c00580090092143c017804f085211142fa80c5091201cc3728425097607e425082bd0396090c1f7833b27ae46a473e433ba51a4a9c722424387a63ada0e5c4450396090c53642bd9cd205841f541f98bea11149d182c9009a147c1448448818b143c2fa88fd1aae4a346b240498012002c21484450bea03140248e1103f2380415e833b1c1d0eee2fa844513410cee70884a308521114a3988bb0a5e2bcc70c42bd818a002c2fa8445085200240248e1103f256b470041f9887a258c7ea8e0f128637da024c0c50012013c0058429088a17d40468e111a9210f40398295084a3804250946b03821f0c3e2884110da012470785330a261ccc322858d07ca382c1f78e130a3e2b0c70440499c02002c21484450bea250c498846b009224d470c40c5801203140fc91e3130507e600480c5005e002c21484450bea250c0c4807b0f663cd479895ad011a045c04990151c8d03160058445011a0314842848703f20a5621484450bea13720fcc4451b06360446984a3048635e421484450bea51cc45d86af0a5e29746c586bb27f21d9c52f40c5801200bc0058429088a17d40fc82bd00e6109425080c506764f5c73c8e6915c60a5473e433b8c864a9c76740c5809e031215ec65d1ac907e6046800b085211142fa8943022e07b4027813b03f20af4498846b07962ec409286ad151d0af6aaa8d6483f310a422285f5128625ac6c1833b1aad072e22285f50775002600584290396426c15e800b0396143c0048df719fe38049238c8b1c150026005850f001233fc6a4908103e5072e15e800b085211142fa81f9001233fc0a889a11c15002600584290bea023467f8d4917ca22ec00486bb039507e615e800b083a07e47008e111c1e14cc0e084a3119e4c520fcc41d057a002c21484450bea250c27d8e011bee491c0fc44fb9a0633f47ea8cfa883b0af4005844519fe35249bc8c31164e382215ec00b08520af484d82bd083a56b4ad4800b085211142fa815123c6268475b441d857a002c21484450bea0234842841d09bb01cc0049089084a072c79f861b0b96286220ec4290bea339c6c188d31b0205445f288bb1b162b3c27d91c8857b002c15e850f09ba062427e85a108391a56297954a8b43143c82087b30f6e1ee479887d11f0e168468e84f71a1116862d091e319163ada2d0d0410f6611142fa88a489fb01e480581a50efd137600582bd0a1e420424481f31a22347468481b50fbd12262878d81123a355c6c5894d1ac90af60058429088a168424484dd057a13f49eb8e7b1cf239bc251923d03e913f622282bd00f210a42fa904102fa1ecc3dc8f8709fa3b3c75c847b201207d42b3852f105d13f64238f35085211142fa84fd03be07d475b44dd885217d46888d1f1a3a070429981810946244426e42bd8c0a1a546c182bd1ac91a56618859f1d764aac74b42bd9b0235e41fc82bc8c0b322c5fe44898b42002c21484450bea250c30284891a22347c7ea8d088913002c0fc8c8b1cdd07e603c808d001610a422285f5128607b40fc84890ce73ae47ea8e3c8c0b002c21484450bea) (q (ReplayFast.packedGroup 6 0x1eec3fd800900fe02f4657804b1d424cfc7ac8ee081fb02f4032804100fe109c29f84b310ca03f4ac287a926aa04460468d231dc239d49d082651d4103f62dc807e817b0194020807f017a03f408885f5023e344473d8e79005e0b1471580770a9e0fbc8fb8e7c823f010403280bd01fa044403f808d023e04b408b8fff0a8601ec21e87b31e6a4ec414b905702d104b603f85f500ee153c1f7812d02d347dc76c412da3c251aa08fc07f0896347c0ef8d1c822339fc6918edb162a3b4a07ec065017a010403f8009011a109c46481ed022e03f42fa8111025a05a43d98f35023e3cfc9aa891511a2138c06a412d811a045c6888e7b005e0a7a08fce4728d63422088c3f72af6148a07ece7f1db63f5472540bd80fe01040328c8b00fe0fe42258e7f1db6453479e84271da50196020807f08960024046806501fa02f408882c9023e01cc2158fb30dca19ac293812d25b63442096c12d03ca09949d087af102a0a6c11541e586ca0b2468483ad06aa09dc0498b3e825b34847248ac1005e06d41d6829b04ba04ae141962e823f0b246c38d651b0a143c48e93551aae362c35a81b5129d04460208065017a002408f80ab0221047e0208065090202f605e807e81fb01940208009011a03f408f812b025a057c7d9811703ca344473d8e7d087a29ca0f2c1e503f247dc76c830b1c9107e67688ac31d9d079668f8d0906163472096ce7f1a463b6c5618ee0825735946738d831586361208fc07f08960fe44778d871aca360c4b8852f023e1fb46c0411f9b06070403f8af71636355a07ec04100fe002404680bd01fa35c47508e691a2a3a74039815f1f660704017946b087a153c71b82690f821f14250816f072e14cc42f87f12876136207ec07f008202f40328009015635946738d831b0a09849e440bd91de322c6c34065808201fc2278064812350042e6406580fe0fdc8bb848d120e003c002933f00122fac234846d1f5a153c6c38e7f1a463b6c0d185111da5010688b80408097009c136404180fe0024020804b288a323c67389ad0d5e3612025c04100ca012c048409384ba097c690404b88560b24004809300963ecc05e80fd02030e8c68840fd853617b40da824300fe0cd468e40bd9a1226b4724404b811a01fc164804a812700240468bb507c20022048c065008201fc1ef8d6519ce26b46c2812b07ee113c6c091770d46360a032c07f11de010403f933f00c9010603f8009008251146b884d50d5e36147c9856f107220c444685ed0c0244ec3048d83017a362a020c04d008202446b88e69012603f474d8e371a2a00bc215807f0eba3a74080811187123a7a080c1b50b320fdca0096270c8e3a9414b903325224ec207ecd15005e0134004827f0eba3a72049c04d008202446b8800911923a6c0cb80b9005234546428e69009a17b40498e9d097e4c5c93783cf06a611cc97592cc812301fc00480ab1aca339c01785ed01fa355c0da92e91b0642046c0844f1b0a3e4c2b788391062223479a86092762362c14b854517de024207ec009015623246c08d6519ce01fc2f680931b06113c11a404180fe01044778d70808301fc22580410d920fe4004802704da044479e82b508c20b34207864b0e7e154a049c43d0ffe452203fc0fd012601fc080812d023e3af471e8d19005e0a1cad68eb9058a3ada096c10101fa024c03f8445001204cc08f8ebd1c7a10a484288bb17ca426c75b8eb902f204b208fc10101fa284c1dd80fd0e723a82080d11701fb002403f94450202361c2fa8d79006e10e40498d57088a13541439473094e360c07e852f038e477c39988708203002403f94450126355c0808d81094e35e421c89d6820301fc0049445098e1352049c00900fe047c08080931d2e4c3475c843d00fa0a6c3d9886f1e6a3464435809681270404509811f0202024c1dd8ea0823f1ce4080c00900fe51140498d870bea11146bc80fd0bea111403b8429084a130c986947311762c447ef82f08127445c004807f261a51146c188c91b02128c6bc871508722f2203fc10100fe024c08f8e6f1c7a06d49f087bb0f66202479883ae823f047c1dd8e7e823f491c1dd8e4a812701fc08080931cde38f49f087bb101202348b78e751d2d024e0fc92470e72284c71b407f80fe040428780931d7a1ce408f4093820207e400488c900fe12fc05c850f020211140498c911d6e323498a87bb0f7220943f8850d1d82151439e918d0a52046483981e50cfa1a2c39790cb0f1a0d2462883c50dc257ac2cd4093820201fc00488c91426002401b84390306020488487bb0f6606c44128f35107a446c04a835304ce024c38a837d03fe288c5ba87dd09fd024e046841080ff040403f80931cfe0eec737429f887a24ac88440938202024c339808d022e3e0c3e087b502d324ac03d409380fe04042228009119205a41dd803708723b6c0de8ed280ff040403f829f1cf639bc01b807d1e6e024a14fc08d00fe045c0808aff0ce501fe080807f03f31ce4602407f820223b403f41699d72077c75b407f82020024464818300fe1ecc3dc8f351f0e05a40e091051f063ada0b4c08d02d104061f5800907a602ac0808e6f1cd20f1c7154101853e0f4c0048fb307d60b1c0fc84211d6e38f40da816f02011086210846510f611142fa8baf255634244a28e4888cb1cec72244219c96) (ReplayFast.packedGroup 6 0x3a4206dc095182a465406d8b4d201a391a06dc0950c4e02340c9923105820254a2282ab0be2036c70481078cde382a06dc18d134d014e01b843f0c4e0254a228015019a131c0468ee11c260634243870708f63a7c15082c107a22d7456c4037819a090c0038095288a00542158ee71c2e305475f8439006e1f2c72695d30326349491880531d45005600a80db012a51145c581bc8203097414d92e281b700542f3843f012a5114215871517162f1c33884a3094e036c05a8e10802b025400a81ff1716380200ac03f087e025421584c725a2005425393d7289638aa066c107020210e401b81bf019a00fa0dfc095288a00dc21c83df000e10ac06681bd037e574c5b38e4c837f180404a9445037a11ec26384870ade16b41ff8143177d0336066884c8203041c0038095020251140df8ebf1c16179c328856f22c506fe04a8441288a180426390890e5a131c24386010b5a050c2bc871517ba071c23d81bc8203041c263803f1cde179c328856f02023804a858b488203041c00385ad012a02ac1f88100820f041c2d68095098e02340df80071d021c1c9558ea2837f041c0038ee6820f02540838037037e39fca2282331c2906fe04a81f9288a3dac0df41f9806e02541198e011ed607fa083c1070c4e02540fc8a2704fe39bc688829f87e2167a13fc095288a289c5318503120a382a0fcc09503f207fea2280ab1cd107e626381bf27ae30ba0dfc6270b5a0254263808d0e0e06fa083c5ad012a131c75e8e7f0882511424381072112050c5b9872d1dd22c8c5ee41c7a02207fa04ac1c7003e02540038d891b0e10fc2f382ab03f242d2138c4a7080e40ca0e3c01f012a001c6c481c71b0d09b639a823484cf408c6bc4095800e007c046809504da360c13382c1003e110c04a8d71085209c432d907b1b1509c600f809512b235c2136c267087e025400f84a32a7235c2133c01f1b11025604a801f049b001c6c44095849a0aac21f83d50129093600f802f006e181467341ff8ade56c20fcc4cb22c1071e5a192cc82730a6c7a087c3108200dc21c83ad2c5e23c49ce40cd87ae20fa05ac19326ea1c7a00fcc57003d025e26b8728803f001c00f8429038d007e00f8ebf2bba3b8c8fb81fe803f007c0ff808d012e39d4751401f83f207fc923801f016a177421c8cb5019a3b9c76a8e4d08524c540c287950f7a48e480591971c0a1794428847508f204e20ffc01f1a4907e600f80b508863a042a39473038f445c77340978596093200fc739003d00262a98e791d06002473d401f800e2cdc62b801f038e10a4003807d14260a6c3dd87b31d7e202479a8c8f195a3a049788edd0502125424984030bca2b9404b81b51c99007e003801f18ae385a00bc2f9002e02fc17688c4838f001c62b8266837b001c70b4151882e107c33440b598ae07e40038edd016a39340e38896816b07e400380b51dba007c70b90690362225a05acedd087a00bc76a81bd197232d444c401f803e0c3400380b520821eec4048f2b1a49007e00381ff084e054400f41ff98ae3b5400f80b5262a1edc41a847b259a322c77340b5816a30fa025c18b23b5007e05a804b003e00fe0038e80803f21cc05a804b1a2207fc003804b016a030c7378e81003e39a447a8e7d007e09c41fe8e7927ae121c2f189df20120e2c1178a2083ff012c05a856704da00dc5098e69000e3a048048e790fe639f419c884c837b3b540de8edc809709fc39c8e970e7209fc82087b31e6a02d402580370f9a07fc9578eb083ff177462b81fe84ff0a6c13f42838bd217ac993427fa0821ecc79a8f4104db02d40258c571d7d08d6a918a85075637d49a9876a83cb001c75140b5846a07940468e75000e02d4133cea311da3b9a121c0071dc502d621f80b50542023473a91171d4108d60f2802f009e030c0468235000e2f8c12191f91d45090e20c819c816b429c9e187c10f6a20cc05a807a846b21cc0f24233918221320f2cc5703c9088e2bc870283cb001c0f281f91d46088c0ff422b8aea08ca111c0070fe637f20ffc00723c63b520fcc0071a49079600391e31a4a001c76a949314263afa0efc7bd10e905a621b8818825b10dca9b411f8caa0bea088c4512c5503f6226804727ce4cdc78785630a42231a05ec25d25c102467ae8f97101e0a7403fc25d045501964f78d14808307b448540098a62122a003c04b000e0a1c020400780fe00240258c8f0082019404880bd01fa001c088811f272a3cd419d8e9d27a238da08fcd1f1a120ddc68e41119a423b6472489c31da1001e05e800900fe012c020809108960234003816708a903f607e921f017903f6004807f0896012c02080910322001c05e8c8f1d3e25d46904007800e51ca05ec0090096511403f80410122361464791f719cd001e111800681232574515406580fe112c842804a808301fc02080090096323ca22808d1b0e348c3578ee11cea0cec750404b80fe019403c80bd01fa012c08885f50852143c48e8fff01221aec08f8d1103be39f208fc5f508521aec2878fff00f61ee43f88079023e05a409681dfa47238142b38257035613ca096cd09025a349a0b4ce491dca04b60da86aa823f34748fb8ed0812310a42cc80908223019402580fd017a010403f8e7f1da64c543db87ab089e0442025c04b191601fa025c065008239fc07e8ed3262a)))) (q (q (ReplayFast.packedGroup 6 0x3712129c00319ed09360018dbe848f000c6ee4243800633e2119c0031be107fe0018dc683f3000c67941e58006300a0e3c003187507060018c3c837f000c61c41bd800630da0dac787234906ce9ea9267075d025632c8094817b02f4409419f80220014079417588ea11e43d2415f83c641da0a7c4c7009e04040af814f07ba4f04a0c83cb03da1ab408b8b2e82bf131c0ca41398006376a080c08d01960404230412b8006377a077c72301dd041e0018de28203000c32d854b1bc5032e04680cb019903be20b8415109d03360018dca8197109c7b3408d807a3a6c001889a8107000c01e889b1a2d010622380472c1a3c3c07283f727be046424c8c511e1219f436c9586807f10a401d84472c1a5094012897f057e1a8401f8068807b532468e8083007a2fcc777403d811a00f44ff82c90c4e10a471180410515025612f8a56811b000c5f98de4810b0a744f640839a3a00f404182c90c4e2ffa041cd1d18660ff46648ccd12f2009448b8d90808310c41ad803b004a111c893942512fe583410992ad00d20afc042895b007f512c649403d805e3b4c32c8c331da100be0018dd8803f111c86e401587ee5542003c6d90bc5000e0178041000e005400f80cd00063b540808ecf007a09a470786bd1dae194c2bc8610807b000c0808041000e005476a82a10caa10fc0178ecf019a18fc86680831d6e203c0d881b51e6a391485393170b3e3472001c015003e023400180cd005e001c2098edc805f10f401e803f005e025406694450196091c87387c30f564542065c03f012a0104003801512c23b5204ac0cd007a007c00a8269000e02ac04a8ea2807f00f400a801f007e09a406681a30156494468a403f807a033401485010082001c00a9445007e494422d81a31d6e3b5431f8e78807f033401e85010082001c00a808d1a3a3494083825317f2162201ec0cd007a04ac2a582a7007a005400f808d000604ac01e80071c9a00fc75f80618882441a01fc4ad007a0334077800700c200fc84880cb1a4904ae095803d0082001c00a801f011a04e40018eeb007e3a8c1d986610e8504e609580cd007a01040038015003e02342488003007e09ac726412b825600f406681a10a9a10f402091151f0104ae01e80cd212207dc083c007002a007c04681951a4900f608080cd0082001c00a81f7020e04ac01e813921623b5201ec007002a00f468e4139802a3b42095c64301dd041e00380151daa010400a8e9b12c2041c00a8d1707aa1a5a083c0cd0b3e0f540e080150d2e2bbc74c4083875a020a077c0151c1e001c04a8e16810701041509450808304ac0fb810701de033400a801f011a3ecc00380830a5e152c29f80031c2e3b74775817f038224d46929379283201040f24083819a041c0af819b000e03bc09581f7002a007c046800301064de44af958b03ca3afc09c8ee28107001c07780cd020e0054046801f00063ecc70b82fd025607dc09d8d2501062f9c14480db1325057e00380cd020e3ecc077812b03ee005400f808d24a248c444e8003010504ae0838015003e0234001810701de03347d980071d024c4c2a681a11d4622740cf8e4d03663b72083c10701de033400a801f011a34749bc80071d360b0414d8ed51eba065440481f7075a1f1c505869707961af47674107800e041c08081f7009e03bc0668015003e289c74d82690512383c09d812501b6546a083c0151da9040600a8101000e3b52080c08d002a007c0ca40ef802a007c0468ed3000e000c77340cd802a007c046814f0499025600a808d003e000a041ce811a4a385c72688bd1d4500de0458194802b005404a842b0106033400380371a4a0fc4a258ebf10f6393201bc007010600dc7738095019a02ac0808ea2806f02540668083000e00dc726801503ee02340af40378106025406680ab000e3a8c12e802f002a05bc0da83ad006d03360038083002a03346928e17024a07dc09d84c7090e11ec4cb40cd81060254066800726f2385c5c58ee6819b0254041859f002a02340f280071c2e3afc17e82c1053604e450383fd1dc5020e00a8aa7019a020c71b80950856512c04180cd002a07dc0838d15163a03ba083c0cd010602542cf928f1d2d03be00a80830c4e07dc046804f02760b0415589908107020c04a80ab098e121c9bc828901b603bcaec8cfe81df0254055801501de04948fb8e13039e4a3c70540ef802a0254055828903ee4de409d898e81b7505c180833d05d1020e066801503ee025426380db1d4202ac70a818705fa041c041813b1312264c0778810820f189c00a81f7012a31ec01e8ebd11ea3b8206dc71512250336046862705920b042f882a1002a10fc0fb8095098e289c06680db1a122fcca9c866f02be34842518d19090e33fc68f83f708f64d1c5cd865b1a4d036e04682c90582025421584c701b6512c243859f141e11ec08340db802a07dc04a84c703e619bc1f88e3c819b0b2447394c91a45014e25e86f9084900de14d812a802b00dc0668e7d012a005473f80071d0210fc0298e7b088630c4688802f0be2036c71584a72a7220740ff879b015e380206dc037012a005473f80071d0217c415584c7011a057c9eb871707b1014e01b8007201a3a0201bc053006e025400a842b01b605d472580b5201a3b6a0bac015006e014c06d8095288a385421f84a702ea) (ReplayFast.packedGroup 6 0x10a401f944b01d10b1620f841712ee073400880a702ca0e7497642c1808e3c3c9ef960d023224f214fc5ed10fe45ca13ec82303c629e41d080a704fa0afa14ec3250086210a14ac58f0f250a1e91892990426459a0f4c1e92955076e21484bb03b509fe03e95730f6e107c98042798e6a194c542426b8856111c0f188231742029a12fc0290156436206bc74903d2035a0eac44703a90936223937e84874c547c4946883e74eb429c41ed885607ca0f2d1170255068e223844503ca068c00582cb2b8e0a820d1c447088a07b412182cb0256093422380cd0882111c0d1830a849b111422382a084871114223812b087a0a820f6c2a103da07ce73a82ca83db10f409541e5888e06e62218138834719542f381a2836b473c41c87fb15b9068e242807c832b0d541f54193809e04ea0bfc313108505b62db85c11771054e956809b12b6210c0a9824b0045056e1d2823c829f114437540d18bea14e4052861b09d603420a4c00b176e0a1c5c64105a6561d3c06bc3a5014d03469cc861c810b011c5ce40499086010c0f7879c807b111c1ff93fe80370234695400b810a111421880730bea109402484c31286006c144942b28e61604005877b0f1204145d98644803700f4068817f010a111421885f50092250c24b801b018605241cb83e104d60e8c09291a308f6035a0a4c0d10862021422285f50092250c00d803d0292541c17d414981a200f417e83ad010a111421880730bea109402484c10986125c9d1801b14c6541c12181e504a63fec2e440d1810a17d42188049092e0a541664049810a111421880730bea00f4061804909a61bac8ca81a913e248c41e780d104fe38ac1e982ed0f162b9a068c431007a006c0428049232a030c03985f509a606a4918817f05fa034419c839705f602bc1d6835503690346218803d010a01248ca80c300e617d426981a924620bf40a480d10675052601e817f0862021422280730bea1094250909f0f9e3cc493e4049809207dc0a48085007a030c08f81f703da05fc17e811715750526042803d018624c40d44049810a006c01e829505e238ac000825e8037006c150925102ce00f40619379086201cc2fa844512824d5421284a100920a542a980e902b6047c3c182cd05fa287450f83ad06d6235c1d1411f8bea335490984d08093250401e80c30a1e46540f9403d809200f409c404980924654166404980920b2404291950862143c22283c70292149c86f4049810a01242fa8073086212ec22286eb27460134224828901990126042810500920332082d3790a3d01269558246807b140401e810500920a541ad8fb304fd012601e8105088a17d4280843103ee01241c4893112860d940f6814902da047a074c94101d101260c981f7009205b40a74193888a07dc02481490a0207b4055819306760e8c0dc835512622af20c9c1f70092064c0d19355077614bc8524193888a07dc02481490a0207b408f814f9f660eea08fc1b906aa2af2082c01b05363ecc162403d80360a84280803d023e0a541ad40e991de0fea042c01b054100f62998431056a512c05580cd214a0f1a00dc01b246202ac144807901b600f40fb93cb0326121c0ca82b516ce0bf49db8b62807b006c05582890c4e10c401e839f21020bac0f68279010a0d6c1b28377071606e40744085803600f41cf908126f2021417e801b007a131c055828901b64de403c813b032a000c54b4085867208dc129403d803602ac14480db26f200f404282fb08f60bf42438b62810b0b3401e801b01560a2406d9379024a0bf409d8a96807b006c05582b48037006c06686270582021200dc0cd003607dc03c8195003651147ae8805106a473c15a401b887e013c066814f007a041400d83fd075a0a747ae8f97101e091c32c90ce820b189c14f824d0be23d7421b8883101607fc61891490886097a00dc43f08560414a2580cd009e053c01e937f0866110c00d83d10669006e066843f009e053c01e843300350416082844326fd041621f841b029e07cc06692512b5604141d68a1f05fa0ad2082c10521a23c44169806f02ca0b841ae8a16829f10fc03c803707fa562c2a5814e806f131c03c8036887f03340fc8f5d1f2e203c14e825d05a20eb4166443d8af23d5404541978af210ec25187151109047ea2282cc8117022c0cb81f9023e0332045c02f00f2065405584910116073c8408438832f013c2f3843d011a065c2bc82b5227a20e444687150c1d065e027843d011a4944313829f032e02ac18583c7019a10dc992443da4a2189c14f8079098e068c0cd819501160ff49e084398bce0c2c15a8139078e10dc8d54421894614cc52c44118be25182203c3271c410fc60c1900a846301d434e40d184ba08c409287f90ff61f4c3d792d501a10fae2f6888f1259000e00186cc87c3000c4f343d7800622c21eac00313a10f4e00188aa879f000c87943c7800636ca1ddc0031b69072600181c8875f000c6e443a3800637321cbc00319e10e2e0018dac8713000c6d34377800636a21b2c0031b3d0d6e0018da08677000c6d84339800633b219ac0031b6d0c360018dd08617000c6ea42fb800633d2178c00319dd0bb60018dbc859b000c6e042cb800634f2162c0031b550ad60018da48557000c6e942a18006378214dc0031bd109fe0018dc284d7000c6e7425f8006)) (q (ReplayFast.packedGroup 6 0x128400d8517014e0a5c692812d1a31006e68f807319ce0254084801b2b8e3492084c0a1007a020c164804d085202540848075088e583c34f8f67179608c421286fb09d6138c26f861d06b2174418b832318320f243204109807a020c2d68073177902860fc803d082e02540ce801b0bca020c164804d0d3e2f2c29f8c1501ca34440ec808f1a3e34946078c111a32060c1f89063181248e423987bb0f661edc684856d049220242f78cff0502028401c847d05520a94084419d80e6339c2fb803d010607e420b80e5012a30542d585f9059201341298d11058a232c0ce42538bee00f404181f9082e039404a8c150b560b240268185033b349407292390102159c3dd87b3101247cc68f8c11226e079c0f4829706563c24a9982e6812b02540fc40e1830a474a01ec03d03f102563848252807b01cc01e8ce9012a3454129827701c233ac32c828b1675025601e84470e124ffc0398ceb19d23f64790829723d500f601e80950096347a01ec2631a2a1c240ce8d11007a418c0c193370f76421c14b8809226e34c20cec333033a006c0c78e73210e34ca131c2c904a60a9c16940959a22060c16a8d1504a6098c04a8d2484c7094c1318d1485ab111c214869f0e1203947b390871a5a02d41ff42d38592094c6888183210e098a153c2a7179620ec00d87bd1f350a9e57582c904a6466c5e58d331ce6006a151cfd91ecd01de03b8794850b0f2c5234263a3a634c2129c07304a6012c28785f50852098c0fc82310355098e129804b1a22143c0ec941f123a1ab487142538106094c222842904c628640fc80751ece388c81b83ff047a3c3c10c86251a4d098e57581f884a7020c68a8d1104c607642fa842904fe34746908d1f0a66094c382861d0ace1fda13fc4290a961c8c13f42639a4e34540418d1103b2348403e87bb102a024c5d54083982a020a129d3150f723e1c0c2946927da094c250824f80ea111c21242418bea2bc2041c0730106339a0ecc07319cd020e21481f9088e117c29780751a2a093c6888083029e42040e48c0d18223474693824112763424a5b8d250e0a17d40ed40839a2a093c68881f9088e10a404181d9181a304468c8d1f1a4a1d1c2f8807d00361ecc24192791a110766223824f1a2210a422f852f27fe14e425082631a3a06147c681d92471098e214844708be01d488380d08107111c1278d110106303468f8cff06062952041cd1f19fe349495a8083220e349c39a865b0469093e0fc807319ce2f2c575804b1a3e34747398d268483143cb1541ed92f607841ce80a683a302049ea87bb0f660a5c4048f3105aa029a039c07903a209040fc80730856111c05581ed0d3e1c24918828925320a1c00d9081220e066c06d80050722089454680a283db02ac0fc844704820b1c6948d052c1e12445e58d351a1a13e468882fd07620d540f6837b080a0a12120c4c7015607e42238bc50d3e0a1c688814919fe4ad468f4097812e13aa112c42f011213bc5b741f591920a9a0e8c1d119cd07b60b98355218258820e8cd1529f6348c0fc8447085630349558d21003e14bc0e88d250a720c0c2508d1d13c633fca26944b1a2234240bd83ad28860d54410883106fa0f6c0ecc7050ace07ca0e8d4fb1a4607e49558d21182a346400f842b1eba201441a81d11a3a0e148e78d09289633fa0e8c1f9088e441c29f8d270c76347a0e4c42920f505c621484510d3e039405a40d587f2589205ac45100ea011c787851b0a2e0fd496380d480bb002c97f82ca809702d402e804b0207002c90f82ca816b012c2a380b503da01740fc800b0596091c51591e7061502d60f6805d009610a42a384430f7e07d49aa824701630c2c44182a08097076402e80cd00ba012c05a82cb016204aa05ac42b016902c6025930d00ba02c408182b50392017423d84db020d040e02e81d1054102c60e48655280d012e02e83c70206017402594450596089403e87b7106a1eac3d9883d1e621eec44681c902f2129c0fb8f93048e05c4185803307b6549c1ec8b9f1ebe11d405882630fb105c602e86af250e0a82081c05d009651141658225039205e404087b7106a07e402e8f931166091a025c05d02560724253805d03ee140412080af232a0b2c03e8171201e1edc1c687d108f640f402584db02061fac29d424180ba0ad20cac195078d07b60ec805d0199076602e81ed2135072602e81d9005d040e08181c8844b017409541d98886421204ed5c3208901760f3854727ce017411281d908a2426c20683b70a4a453c06b405d80ba01341648319044a0764228809d0ed101760ec854908a24f9c0f3942f00ba12741d2907480bb15240ec81e72a7a284422893f7285e4c24002801100ea093c872834f05464c24009801100ea001402e81e727ce089483390730d1e0904575958d07fe17642ed42a38a9207642288525081a388a114c345237e2dba112c225081a426a112d0812612010c0228047000a004483381d908a249cc1518547206e149400f8639044a126c0d6860c844b0894114953b21d50a8e2a3898081771a3c05d8a1484571a9c39341459f223a0a06cc5ad020e38640a2822b1c9e03646c5900303621f7c5e58ed6845738640838603225225dc2438ed71b163f640c582f6828b38640838261028a393c894822b1b1505160a282a31b16068453b40e9813e) (q (ReplayFast.packedGroup 6 0x41740658045008624840f4832b008e00f44948f0905d20d2449940cb9892000a01ec00308a212fc0f1804b0022059401e845703d902c660980028133012c15e80810f6e20d47c08e7e8117012c63a863280ef39f49fe8e7e80eb013c164828f028609dc12e83ed167101860e8800280bb012c73c40558006012c89880ab000a00d60d49380805f000c384804b0d3e1ad4893400b80ea000e01780350852000c5f282a100aa00bc00582cb0006013c02e95c70535017602a8501006a000c1fe804f098e1fcc08082a504da041a02ac003006a00bc0dc8c308007006c01780350b5a000c0058263059500d61238103005d003e275861c800700d4123830b005e000c2fa83ef120e003c2a740038616000c1248c8b005d000e01a830b054200bc001854d1456091a001c441005e02640308055145614fc001405583fe0c345838232806b00bc18580351916006a01ac05d005d000e017800b059610a400181bf03820b340668139020e120c58183c6805f00d4095802f222e0b2a017c02f1f66000a01cc3f9003500d60f282cb025600d412380030156033421e82a1128a549400d403583ca0b2c01a812a806f0aa400d4035800602ac066865f0856512c0ca4003800600bc04582b50162006c07383f9006a000c24380cb0072110c01b847b239e20c441b8f310fa63e1c27b83c700ee041c42281c900a901de1858321025610a42878077054217dc32b858f0b462f7a073c035088602c400d80cb006e118422e852f08520ad4140812b0ade1c3456540cb8072091a058d2a70569015609582a1087a0b54165403782ce061401b4039807204ac01a8055088630c201cc039020e015401a83fd2bdd00e605882cb01160ad402a803908f6471a058c055128a08c2045c2d30069015601a804b02760ad40018487059a11ec073801a8073059c0c58037a4a20b2a01ac03502720ad401b803900aa04ac005808a80ab0ad423d80550117478c1654055885622ec2c58106807300d409c84a3056a0b342998f1314760b2c0058579025500de001802f02720ad42518039059600dc214903d0a5e068c22f4039801600de150812b087a0b2c0c5819c806b00bc001c08b007201542a6947300160b2c1538891006e1104185827f006a000c15081070c6e04e204cc00b0596322c11a4037806e56b4166408b806e022cad682c7075d022e01b81e5098e02641504039819a00dc01c808b025602c41668003054204e42a684270caa179c03e87b308761f5c250809c816300dc01c808b0256000c15a80b1059a16b431384270a9a2f94432801b00fa3de49d387b30aee11cc23b883d263e06f418581c702720f1c21a91fb07ca49e412d828281634ff4123408b80720b2c0958037087a0b34ad682a08073033401c801b00160b2c8f3800b059600dc166854d00fa1edc41a830b14560b1201cc03700720ff41ee82cc807300e402ac037059900e612380cd0a9a4d54a4980b0806f0ad40fb8037027600e4150801b024a131c02a82cb02fa4bf4185807b08821edc41a808b02563e4c12383f72ade4134083408b898e0a8402a82cb046a03345f8821080ab002c045812a807300dc00d81f70276000c09c8039078e4a943f187d1213d00e600d812500720b2c0be80810f6e1eac02a4039884e11144a185f50256124401c80cd020e19844cd40398a9607d201bc003006e04e4065812b01de0b2c73a803881df50644a283c7048e4a942b78c68807303340de81c7088a109c0be807b0f761ecc3db87b9111a20543f88f99048e0ff49c9933f0f4614bc1858107007210d41d9866129b2302c965820d055a40e40e18299095612a4093870b044d032e09c844503ee109c00585f50596250c08b9263078d00de02784c7055600dc00582cb02fa0a84066807b0f76225406580ef020221e408340cb819a0a841fc83fd061604841234037800600dc06582cb257e506415084390255032e26382ab006e0ff4065817d00f61eec44682a1250e04aa152c3fd0a96118201bc037054a0b2a16ac2a10256118c1234037806e0a82155c04f0fe60aac165803707ad0aae3f9804f02fa421c16483d48197013c06582aa85a7012c166400380960b3400184130595000e001801b0a7e562c15a8c75054b05f491c82470ade04aa001c53f0966109c02782a52b0a1ea400182b500ab01540168b9f20820c2c3db8907106a0b168cd8246857310d41f291fb07b211dca7f42a98ae21ff428c423d8c82227c11e40ef884e152c07784588537023414d423588320a841528139048e09fc08387350cae08d2153c7b510660f642399329224102762f3809c8493092401742a58492420401742498462092415082cb0af2179c03e85070f761ecc44688090c16183c26587d70c624aea140c545020d094e29781a3265909260958253049208c4165801b0b5a098e8f380350199094e1248c150615092600d805d048d08c6150843d001604aa0fcc44700ea028c79084b10572054a0ecd60d09923c820c8c44703b257fc0e6819112ae45ea0ecc447121a25dc0e694e8833b10ec2f3919f229104b633c906c821315142968c5c8143111caf14095812a111c07282b708be029ca2f851d1249006e00d8bc48083529c0204095888641ea039c6ff21a500f60f18a7920a22df200dc1f9012a028401e842900ea111c34f8425182a) (ReplayFast.packedGroup 6 0x12842be861d02931c140a48d831b1236046b2818719b505265638ed52a6e10ec76740bf8276259a00bc00b1286120c2fb85f9048200ac1168023017e005c7fd86d68257000c223812101460774072812912ee00f434f926d05122f3c2a9412985920132090c2c90242013409541218006001494c844727fe1a7c21483170cee1a0409081ed0292057417083c9182e583c2b386151436093c250923902510576001869f088e4ffc18b86770d02048421481ed02921b0c008803d02ba154c564823d1985057600180050d8a1b0c94c869f0a5e10a4b07878f14361c1430b824f094232847c68c228293000c00881490baa187c2f08ac90e56026c3c482e48293000c00882e905c60f2404d8789295e0592095c00300860044223869f085203941958f09025607b40a48aeb039a0ef40b2815d083e1304261821d1ff61874416872b0d4e0d420a4c0030852111c02180e506563c240f680110d3e04ac01e85531f720b9c04d8165083e130c2608ffb0c3a1c140ae8167094214bc0948f8d000604a40218447182a1c24072832b1e1204ac73c8ed51d6e077c831412b8006002c223842903da004401e8c1502961a7c072894309724c44120816509d2026c23882e70a0a54ca094c003000a4a640218011088e00f460a84290e12039404f801b1aca30846118d831b123c242f8843b03da04a46c08943220e12e424186670482362c0b2813b06da1cd404d8ab9154218b455b412980061a7c22380e5098e154c8b08fb911450486001869f0a5e00f48948bcb0242360c6c089d30946278c6a441218006111c0e680a7052e25dc0088bcb08521c2401e8121023e3b54767843b2a6e12840f68164823f000c38491e3023d04864e98002823f385c3f38e10822f000c08b811f1cfe44a44e9846e823f000c08b81212252073408f90d7024f445c6c44121822e00f473d91171aca02ac58b8e00823f000c894803d222e360c4e991f30e36352208bc0031cf23b4c89491171b0104460018eb725ea39e2083c0031c562f2c722410380063b8c3848ee081ab474c771402f800600bc6a4826b00b7420402a402f8006012c700845100f200bc709805b27824ffcaf78e0f022e385470c81850a6e20a438694b51bed00be001804b00f211440178e09007a445c70a8c7503921c2470c85830cae385a017c00300963804081801b271e37dc9f087bb111a00bc7cc8e14805f000c0258e010206006c9c78df727c21eec44a8429005e035470b81211c15040e001800b009601e42288265020638540e48e190cc6041c70591931c2e02c428481ab123e26da083c003009631146208f0f182606c46fb891f201648e42b48573095e4152081c003218e197c7cf94df1c15016e0018103008a079c1fe801b009604ec1fb8e0b1886311c6228c411c02016c2eb85cb0ba2420470781070c4e02c402a81eb1a92045c4c4807b1366402c4d189b50252048c3dc86a508ea08fca7f88771f0e2204252881f1c320e0c864405b87fa006c025813b07ee382c2d68e010a02420408380b100aa07ac6a48117131226e403d9239201604a409187b30f6e20f43d5805b1ebd041e707804b1c2e10dc0668df700aa07ac2538d490b0601ec31487b2819b00f40664103a102000c6248df7281a06c41fe801b009604ec1fb8e0b0b5a311470085011c1e0154253816f1a92045c03d9055131248e480587010f660cdc09186a508ea20fc798914700b626e42e589b50aaa08fc1ab405b8d4a00cc3698ff111520f9c96b885480ab10ac08388b70222016c02580551c56380473f8e8327ae0f0a02ac0030856041c45b811100b611440258127023e0154081411f823e2c6470c41279c2a04e4725411f853e04aa083c0030222016c2158107013e1af400d811f254e386470b879f1c29047e0018451009638ac09c8e00820f012c0d4800308a24e049288005003650347d1960d108606c485483130d7a04440258127079a041c08183b32b05044600580030856114402581c9022206a40a483cb07224e041ba8005023d016e02d8181003602344a28ed4830306040258e791c1e3adc4138ed28303000c21583f72c49016e001842b0096016c06a801b027639e47078ed3028615e44cc405b80063b4402d801b013e509414b8ed321163a6a02dc04b030239c47068ec3024a3e4c41d87b100b50606001842b0096060404a818b0ade0c120c5c7e51d0d06060198ed323ea3a6a0bfc003056e0b9a0acd119000504e634a845e82571c347158df70a6e06042bc8aca824f3b5c70c8ee92aa6393a083ce791cfe3a0c74093d7020e56da08bc04b022d047e08f817f0601045e0d38115807a02c40664111800610a40258bb703524e0404480050c2e50341278517003d041e44488352599040e0018e9b1c12058475080ff0302164c0fe8d7104d638da080c00301ca3f5c2ff86830d22447a077c26b0005039e001809f249d03360888002816302c400180cd057612fc0f180e7022a05941b0868b03ce41ca073c003097e078c22886ce819b000c0f18451014d00f600180e70196114413580ef019a00f49ff829281df000c22881e3014e0adc25f80cb0022059402180471fb257bc37e95450006032c22881e3002212fc0b281e906c1039e00188231052056400190d503c612fc0b2845103da414427683b6819b000c22884bf03c6))))) (q (q (q (ReplayFast.packedGroup 6 0xc093809f012a0ffcaf74095824e02540d185e7032a04c4004818b086e06e46b58d5d1b1e09c46cd41b98006062c22380e5024e02542d482950345062e0018127012a068c0ca81310012027c6aa8d7d031635ea04ac003088e039404f82b7021206ec898864f014e02540948b112ad5068e0988d88833b017c2e7945e80bf000c223800900bd065609881952102360a0cbc2b70c9506562808126804300846b2418b894e099c00d41818bfe093a0bfc003293e157c0b2c563049d04c60989081024d04c6055800900aa049a01ac0ab001200d2093c003088e0024a7694f7052e095c02fcf2105ce029c021805e822f0c54930410180161d3c37c84b6817f10b424140978ea6025c5ec875b17a9025e3aa876717ad00f655f8a9e806f35fc2e18d9c802f08144d540098006005c01e80092c1e00dc76d8ed3012e16b40b28e7f017e361c05592b51c2902fe00180092c1e005c01b8ed3013e006c04b85ad02ca39fc98a87b3007a3b6c8f98ee70376249c75e40978006111c05d800901ca0b240268017006e32cc7dc960f1da600f476d80bf1dc2045c784817f256a3b9c70a80ab23e64fac6c340419cf635942518f8e806f000c004960f007a027c00d80370066010404b81011d9e10d409382b11b01049e001809f003602ac31a81308203000c020809f0c9a006a020c003006e0024b07803d002e045c0208ed91da217b4a6b404180060b240268009088e02ec05f80e500820adc1bc8fb9225d010600181f705920134004960f007a111c05d80bf01ca027c0208ca10656445c134813b0201010601e91170082049c0cb8d828083000c00f852f070d00de00182c9009a0024b07803d088e02ec00b80bf01ca00dc08b818100823adc75c8c911f723c240bf8ebf17a2445c70580ab1af101060018047120e0fdc02041818006583c7689117029202ac6c24037807a002404b818b006e06020c5c0030012583c04f801b0376193475b41818006583c76a8edd024e4ad40558e16806f1944001809f006d025e00180092c1e025a0b2c00312ee05762a88128825b05740968a930b7a2aba0aecab3152a16cc558412d8b5e16dc54840418006111c07293df2c0e2c7c24c804124d10446161959b219104061df826f12cd0026164804d000600f40048447056e029c0e6812d06f2005c494810102220a4a080c003056e0de40808928825b000c0dd9131013e02842a981288257000c023930f07e9002609580bf007a1d3400b8009022e04440fb83b50aa604b4093865314d504b676d94271dcd0026001812b001202fc01e874d002e027c00d8603084e1244aee812d1db639fc7738d871d7a1cd497e8e150332060c4de412d824e09e488b8d82825700f400b8edf1dd23bac21d85e70256124488b8d8a825700f400b811702223b5c6c584a324164c52088c0032252154c00f40bb8006010c0ee80a28013000c223809f00123c3caf18009000600f422380a30252154c0fb8097802e045a004c003017607340ee803d002e111c072809f001202ac08880970aa6050c57e8ed70e5a0a4c0e5412980063f6423041118006002405580bb039a077405f803d0e9a005c22380e5013e025c2a9829302223ec440682e882230a4c56240978006111c213894324e255b406f86f7260a1262004c003039a025c080800882073f6400141018922005c14940098006027c05f803d0e9a005c2238553003e11847ec83ff1f46040c16e8c9707ea527c33d86890db61c9c3bb80091dbe3b5c95a8e18812f000c04f81cd03ba02fc01e874d088e03948eb809b012e154c00f846107fe040c64b83f5293e19ec36d8ac51dbe3b5c70c92b51d05025e001809f088e039409d80bf007a1d3400b801b084e250c22f92c70202000c0058943025a1b6c2ad81ed012e0c245b7834501c610240a28a9d1dfd02ee00181cd03ba00f422380e5013e46bc001844701be154c19784610b4a02ec1ff40df8006111c21389432bc64b1ca5140bb9fb20fd200bc003013e037c0e6844708521a7c01e80bb0aa62f4c05f801701ca1c244a192c709224ffcaf18fd907ea325c081c0030016027c1578be08177000c06f81cd007a02fc00b844727fe1a7c29784290e121804072809f2c1e0ffc7ec9337052e02ec12784a102ae148491883f5170e188430e82db0e0a1e140888103030e060c11d8d8e820713cc081411182222b1c6b241119d0a47ac74440bb8006111c9ff809f017e005c1ff94a707be3f64b07842903da037c0e681dd007a1a7c297870901ca107c2fb92c707ea2c7c64b84991f72127c33e81670b0e02ec055828906120ba430f93510e0a04a473d8e01183a0442094c003013e04ec00d812b029204a40928be719b638420a4ce13256a3b62095c6351da204a65528a9b0b5e16ec55a40bb8006002c22393ff1fb203940d780bb01d604861ba86171389040e7688d851cfa040c3a38ed881bf000c05f8017088e4ffc04f8f0f07fd02fe00184470566078405340178006005c22381211f460a5c4bb803d182a1c246488ca7197631bc21b85f1226e202440587bb2292418c65084911845005e0018447182a048405181291f460a5c0ee8977007a1a7c29784290e12039404f832b1e1207b409580170aa63ee436c80bf0aba23dc0ae835101be19a425084c3020a05243c7415d85fe03ac334815102c6) (ReplayFast.packedGroup 6 0x1c2400495dd016900ae001802b179600dc03983bd04de0b9c14b803d00e2016c08f803480e3000c004803500f2292422380611bf100f6001800900b62f2c214844727fe1c241de826f05ce05fc18b82c9009a025401e80e521ca01c4055800300b61c2401a80090142395c6048106815700d40c780a1806a48e4805856708e656fc2ed40718006002402d8bcb0852111c9ff8709077a09bc173817f012a51cc01a81670426028c008800500e2235465185da80e3000c02d826f05ce0a5c22393ff08520d4407c85d1175a18742f2807080e7002c001802b00b610a42238095001200f40398bcb059201340729473006a46cc36386770d021a1436195fd0e563f442628425014202cc07b8213043e02aa059c00b0006111c004805b085200f403994730442085c055cb6f014e18543ed40a1989e312c7398c528057000c164804d001e016c22380c127fd003e001800b088e039402d842900122f2c00c8095007a4ffca398709006a01e404f80472bba518ca0593371e1e03f418a83bd001e085c21283f50bee17e464b91af0932008c33e802b0b0e1b6c07b872b244208f40718f011812398a01bc003013e006c01a81f700b61c2400480a1182a02ac06d8037052e023cac8807d080617c42f987b30f6e3b7475f8e4d107a20d492f83e51ebe0f6c05992bc81b7479401a40ab8006016c63a803503ee1c240048fff01021eec3db87b910121eac3f880ab052e5402055c003013e006c02d844728e614bc79080a7005a06c402b92a30415028600181f7088e039402d93ff28e61c24004809f07fe05c405a40978006002c22693df2c0e4cdc787852117e9016e01a91170006111c04b8ed3220e3ba40048e4b006a42148408e7f1db64f843d987b7108e1eac02d8037056e3b9a04bc03500f200242638097015606ac05040ab812e39fa050c0030142111c04b8009006a0af4164804d262a1ecc7258f31094e02ac06d89ab03f608148a3836b27d9036e00180091c96129c659803501ca3ee4774853715e502ae00180350086079c8988edb0e8e3b9a050c0971cfe000c2238009006a025c15e809f00364c544c487b7021e1eac0a0852b173e0d3c4d18ebd1372062c77085bf2471025e0258edb026200d4ae38ee680e346dc01a405f80e200d202dc43b0e6a14d4a8a40179362005c4c440378006111c04f801b1f46017c0169200806b00dc00180972262001422382b7014e04c40dd8009013e02aca15801f006a016c883819d014100de00180970e1200da05ac003088e011c787933712b6003c08c8f06812f025c06d8d83020a036c004804b18ea355c6c48d81016a062c1c28d78816b000c06d804b020a35940048d5718ea36040b78d89088e03945a28d8b27fe1a7c214809f016a36146bc85a90b1e195c0d58b0e820b036c01bc0371b0d036e06d80ab012e00dc004805b1db5036e0058003015610ac22380090d3e48c494c828900b6036a04bc00b0006111c0048501012e10ac05581050d3e48c494c828901b70a1c00281a90722036c0519107151a0892082c0371dce025c05580370012392c11b8e14812f00dc6c38003012e362421d8501088e0394004869f27fe14bc6ab8d79095a011c60a8f0f266e17c40d8800f07ea1234902400f8006002c2148447170e4b1c007817e812f362401b80970852361a04bc003086a111c004845f1aae025c6c0854d1602359204bc009171d025656d8002806f025401b803d8006111c0eb4037800602545e5860102620b24026804b088e002401b845d007a0c5418b83bd020a3c2404b82e7015605fc08883430d6d04460058003012a2f2c01b8e230aa21804223803d00121cb41de807306e9041600181310096111c004809f1fb20ffc79080fd02fe04ac12740978006025401b8bcb020a00f60018601012a04c4164804d0096111c072800923661a043418685098a060201bc003012a0b24026844701ca10ac01b8c23236500de04a813100960ef401e80370aa2471436c8128806f000c04a804b179610ac01e83bd0c0204c4396874d22b6000c023809f012a04c400d826f069a3f6404b8036807b10ac01e80030012111c5fd8111014602541de8bcb0c0204c40258159042606b4075829305d2572c0934159800600245fd8095077a2f2c30082c9009a0a4c174850b067e049e3968b6e82230254082c601293500f60018009088e2fec051842b012a2f2c300803d0aa2084c22b872d2936000c18b842b012a2f2c098804b088e0394004943906e2049c1a18893043500f6001844701463c8404a83bd062a10ac09882c9009a012c072809f08c2041401e8b4702220ffa01ec0030856180404a8131088e3c841de831517960b24026804b01ca0564088872d000602545e5804b1b1600f4b0a8d8282b3000c0608460820b000c04a8bcb0c0204c4025844701ca47a40ac83f50b4a19ec3449099020a1e4436d87771b1505660058003088e025402580e516bd00de01b8d9a8263000c89882c9009a40dc44381bb0096111c07282a3081e05640cb85a70d1205743a541279b3235746c781691af90256001844701ca0b2409381e703d20254026819508be416c78481311f720b9c4b282970e0a42d20cac1270a8a04c60988195001235946ab8d811b1640ccacc8860832f065c001418b8006111c00483f7058247a204ac00313b2)) (q (ReplayFast.packedGroup 6 0x3fe00480fe818f002406341478012051a135c0092151099e5758002801b0034001426580122be2131c00b0b21096e00588be84b3388c0014255916a000a124c00b09d5091e0058584848b002418342439ece000a11dc9770005042e005810a846f002c2a042358a72000a08dc00b0235037600580dc84672f2c00142318012423a113c0091d4905860048160821f043c0014225ac0e000a110d5ff00050876b06800283cf079c001421ba7be000a108d4a70005083600493830005081684b800283ff002c27a41fd9866000a0fdd26d000507d6894800283d34ddc00141e5a66e000a0f1d41300050786a21800283bf002c27841dd8016135a0eccf0f00050296052800283af22e400141d39f46000a0e8c1e1000502a60548002808b011400140438086000a0e6c4530005072e0048eb2838f002475041c380123aba0e0c0091d4d06fe0048e9c837b002473641bb80123ad20dcc0091c7506b60048c888353002464241a580123ab20d1c0091ae506860048e6a833f002c247419d801238220cbc009057d06560048e388317002471b41898576000a04dc09b0005060600483c482fb00241e5417380120f320b8c009051505be004828c82d3002474b4165801209ea0aec00904e500ee01d80028047002c01140a7814e000a051c0a30005056679080028293078c0014141839a000a098c1d3000504b60048d76825700246b14129888e000a023c0470005049e0048ea2824b002474d411f8012359474089171cd104467278e831dae09646c54109801235c2082c003033e03cca8480a281d3002400d813b0c4604b2073c0032ab216a40228f2080cb002403240e5869e233206dc0030016111c0ec40d58006002414e40c1800601141228f20816700246b981871ac502be00580031452056c05340ab86520c8c0f740a1972639ba04fc00904ed025600185fb02c9024e34485fd241d01ce071800e80e300240018191274a47ba02fc0091cd100fe004828e8057026473c400f80060024007802b1b0a017c0d08071284642041468941007d01c6004800f0056361402f81a11cfa3ecc7098e9f003609dc049898c80bf000c004800f005636147d98e1324da39240b98e9f24a209dc04989a28057000c0158e7d1796003a015c009000600ac74f800f00be3b648308e4902d602043dd807129f23b82038c003001600ac007805f1db24184724816b01021eec40485092a2e3b8a02fc00b000607dc0158447195632a4280805f0076449ca1280272c1a5424011911704963b84941825700e1017e0048e9f0126017c771807104463b82038c0030012017c7718e9f0056003c2138447195632a42418e4902d6474a02fc003001200ac74f800f084e111c6558ca9222e3b842418e4902d602043dd87b90ff61fc4aba882b1dc900ae0048e9f1c2600acab28ee0805700240058e9f001e00ac73e817d00be39248968ed90a12035202fc0090006003c74f825501a900ae001800b0012003c21384471d3e012c2a68aeb1db24d5477286fb1dc61cd40158277012627aa015c003001e180c724804b1db2301c893400f8012003c6c28e9f005639f4768805f1dc2558c98a405f8012000c02d802b1db239f4768800f1b0a061474f931504861edc382883523a63b8c90381f280b7000c004802b1cfa3b440078d85030a3a7c223805b1dc2072477285370766017c771850f0a7228640d584a113724fb43b3874280bf000c004802b1cfa3a7c223805b1dc207247728ed1001e24ec6c2405b8012000c0158e7d1da2003c6c28e9f088e55dc98a8ee50f761ecc2a28809007a3b8c13e8e49094e549c75d9337052e4aea01ec8450211003e0158e7d1da200f4770800f01de392433686bd0a6e3b92007c42b1db2003ca258e13005639f47688533094600f477085791475003e015803d001e3b8201ec003085600ac73e8ed1088e00f477286bd08ba0524014944b01d20cc41ff403d8012000c74f8447005639f41d68ed10e2200d476c80ef1c9241f4a218820806b00243a8802b1d3e140431d855326aa3b8a015c00900063b4474f804b1db200d46c29129288a3924709802b1dc22bac49b8ee4806b00d47684037a33a4e5201ac0090006111c655818f006a384c0c880611c9100d6001804b1db24f3c3dc8f8710363b94575936f1dc100ae76894451c26000c223879726dd003e7688e491cfa14cc3364009859200f4026804b001e000c01e804b00b6111c01b8035001200ac0c494730a5e017c592936280bf000c04f801b006600f40258035006e00ac004805f2286391c3d98003006e016c38480091c7a1044726403d800600dc004803500f200ac06184c7034e00f4715844700b610a409c403d800600d401581890186027c00d812501cd00de01b800300b6111c9ff8709013e0b2402683ff02e2003c01e4037800600ac02d8009013e006c60a803703ee2f2c75b81070066017a01bc003006a00240158189018601e404f801b027600dc09281a5131100de001805b182a00d4004802b0312027c00d8e2b015e248c737402b8056012c02d8c75006e01cc0388e7880e7000c02d8429088e4ffc384809f2bba05c2038c009006e00ac0258e2b094e00d415e800300b61c2401a8e6f172e3a02015c003001200dc0158e2b00b61c2401a8c091d0100f6001844701ca016c21493ff28e6) (q (ReplayFast.packedGroup 6 0x4be2a58d8b0a7e360c6c487350212196c0ea8a8480d300ec01380a303a601a451a801a812f00e404b404f809e04fa096c04f02c9027e027815c80d7013c04f401b80d6006a034c06900350196032801a80df01bc00d412b825e006a093c1370035019e033801a82470ff400d411d8266006a012c0250035009e013801a807700ec00d409d8caa0272068c0d126a9046620a84b482171d4411e40fd862208a2074c129027103960e6920e81c7012c5be40df839a27c206ec1cd1599035e49f8234805f02e40174019803209e2063c4430255030e36180e48127073404940bf83da0a0205bc40f02a102b696e8032814f1de44be401583c60052042c4e50269020e094910680db04a49ff406b807601aa034c03b00d9019601d806880c707f4041405b84223242029c34502e500ce0068047009e01940298063014e02b40658033016e0fdc04f8143017e007c04283e900b6038c46c913f277e03dc0b381c72476042202dc00d015a014c02380cb016e0fdc053805a817f076409480c2816f04a40a98460815b029c031805300ca00340238129043a07940ec804f010a04640f78015023212642ec868f0d1619f49f9809f269e003c07480e311b244fc3708349218a03dc397836302e22dba042c00d00ca04a404240a780c6014c032800d008e04a410e81e503b2013c2139081220e577422f8227014e0fd4128863d269e037c124867b04e21b6c132823c814f109c08c852109324b9406e406380a601940068047025208742148c1508ba117c05b80ad00c6441c25c80bf010a029c64b849e816f04a4214845f182a07940ec80470a362c3405b4063824a06fc031800d025210a422f845d00a60194056805f2336108441d819d0f7a512c0d1810880c7003460a800e80a701940068047025208740f281d9009e012c11d823300c610a460a82670486117c0bf809f01fa02fc02980dd0c2601ca031c00d008e08ec025806500c600540dd81bd0396070c06b81b880c716b413080c700c5035eaa6883080c716b40a1804f013e08cc00681d90262011c11d804b00ca07940948b4107b620e43d080d700c61b2c2e2858d07ea126433e868b0db61b84995855107821e42031cb53169e16b40718b5102fe4d3c3b384570d12018c11340d7846616b4032804f013e050c5a783db10721e845a0800d008e08ec07e81d90262012c0f28211009a43845aa80d701ba10ac22b8b4b0ec2089c08580e3217a0b0a085c5ad028e1b2c2e2862b291a04b206bc5ad0252103c31e86f308be038c3c2822a816b00340238907018d014e214812904ce08640294065801a011c483804f001e0194a4540b38166063c0c181a0815b30540ec80ad0169030e28d8084817f1b8c50c8313041902de0ec81292c460372019c04b009e04ec01940a7884e04a42a584ef044e05f411e4053847a089a019c04b090e058413e89968033014c06b400d801a030c0e0842b289602fc019826902d2062c1c28126801b030c0e0802908563ef40b3944b288a02fc09480a50246007c0a685f5001a154c0a581d7003205ac02180b70216091c08e400d846a4e9425085f50a5e04a402688b7001a0a0c0ed80a70e0a0a5c0bb81a1032a09b4ab3855882ef136449c818a82d704a40f780a7052e06fc02f818b2a220d545b0414d8186097c0e0412b8a2a14740ff80a68247030c0e0804f04be0ffc79f40c38066042205fc03303823ecc0844033838200cc0d48191031604a4030403382d2063426380c30066017c05f818b02d64f84a4a900b24721ecc3db86a51e6220f43d58f5f173e04ac19b812310b24b5c1f183e708021afc11f887710fa2204429881f08fe06dc233814c817f0634094804d02ee06a405f4177a22e071a030c17700c1063614a8125011e10a40b48129031e01ec80592390f661edc3dc85670f563e1c5cf805f0246063411381c9037e51a46409460852b049402f8185052703fc91c41c1818606720d1c125262a017a0c6c185262a1ee47c384a50f6620f4019881b115e0f941f18555102d04ae79886a5086a49e47e483e30aae1bbc33a40c3825606340b482930186070402581a125fa01540d14293831a42040df418d831a05a20fdc0c7247106360c6812b0212049497e823300bd06f67c081ca831b00cc095818d00be48dc3d487e1254a04940fd818a831b04ac119812482570634149818d02d2131c06191e3253e04ac0de805581de01520c6c04b037e0a54094818d129242241134295a3c60422149d1cf106e3e1c8d1805e83c70fdc0f1428f883e10a409492a908be092430e428d825208d414541f984aa0d240c0402f802202dc1384009805e3842001c003001207e20c8c003001206420eac1d50005012600480490005054e160800280170024001800b02a502160048085000507b60f6800281af035c001401580120054001415b8016056a142c00905090a2e00488430005093e1278002849b093400141db8016076a144c009210507ce0f9800281070024041414f8016053c00140d18006002c068415f82be000a029c00b00a50a1e34f8002803f007c001414b8296000a0d9c1b3000503f607e80028507002435a428180160e4213fc00b0b2909d6005800904e909f6004862284f70024914427980161bea13bc8df000509ce00485d284e3256c001426f8606000a136c0090d59) (ReplayFast.packedGroup 6 0x13c7698ecf1c1e016c01581f50002041a02dc25d0b5a15d4331806b169d013e0fb8033009a3854004804f0211002600481f50d7237da026c033239e20e44128380806b006c16380350aea01340e38ed304723852026c01b006a16b424382671c32089c76b80d908f600ec317823b018209ec0694035858e07dc00780350852099c0318e191dae00ac07481f51c9d00d60e38ee90aa2563409183f7003e55a4084401b806a0134133805b0066006c113405b806a01341338191288a042402d805d1dae3b047278c1502f20dfc007405da88a04240fb801b009f487c015401b803600e4027405ba88a042402d801b0246024202dc1f7124e00aa027c12904ce012c21480af0076035c013811d0036048c10e80a300ca3eac060827b04d601cc2e64035a88a0424163804b196606a4653805b04ce479c66192ab0036048c01a404d8322511408482c7025201847254031811a3b5200dc027023a006a015c1090066245c0078c15005600cc01481090852099c09480af122e003c60a806d029600c457a85cd052e173c019804d04ba27aa026c03300fa1edc3d587bb102a01347af82d10ec63b02026c25d006500c60478a8514ca00ac47085cd1502173c2e389e5264629d41a0807d14721edc1c7869b0f5600c4aed402ba3ce3afa014c1090052012c0458e78805300a401580cd013210a4026402b80524d54058802a8053012c03e87b91f0e0054297804f18de01740588e2b013252cc214814f0bea1c140ed802880bb012c2a2803300fa013c741852f0f723e1c3dd888d02523a0432d95b71cfe10a400c80cd1c5652cc741803300fa1eec40a8a850eb2513a027c53f00b900ae025808b00550136025803303d200a41fb91e71cdd00a6025808b1ffe421c0074015802a109c12c801504660c6c18c830f063a0bd417981290a7e152c0b9804d007600a413884b928fa0a34277803f16dd01361878319002a08cc2a581730cfe1b7c29f8427009a0c7417982f9025207146368cbf0766042c27784e701e2033c6214029807600940ef4015809e059cb0b80152016042400f82f514620bcc510836706de290c530821f0f12037a00ad491002a00ec01381de802b524402781672c2e0134187831d05e60be406481c501f200a408491e7210e323400a800e81935244a22804b061e0c6c04f804d0212327c6528e7304ba275465f8267007d013eb0b804d0d1a0c6c187869305e604a407d804b009e511411095f101ee13140028027051a028c04f8217042a23a406480fd099e273a07ecc25199103260268a5d026a277a027d617061e0c741799491135e03f402780c9188503f601d81df01f608ec0128a4881f70c3c18e82f905e6585c078813d01f6310ca4880c9944203244cb40fb861e0c7417c82f32c2e03c4a4889ae81e303dc07d81c5004d03b6060812c81d7016408440df861e0c640b940dbab0600ca05bc26b041e019202cc2c700b1021e01983ad1329016604382891f6605bc7938025032601644c740879da610ac0438fbf1c2a021c0fa8664810f39fc04380b70856036ca25819300b2121c40840db8066107476d40b784be0152043c42b004a05bc04340b58076049c06d409b83c6003a049ce9503c639da040c33f013d01d618a8113021a09d4032407382521d44aac863d01ca1ddc32082490d1e115c2a9814104fd01c60d78a7d1349014618b80a50076009c09380a300ca00fc19f80fd07520dca009c0bb014a0caa001c1092b3a05c42c088c900e2042402880030cf61a242fd80df002628fc7e8833d026d004e00188c9065e000c344817100e217ec06f81d70172004c039823103020cf405a802701f101ce33d8b6f11aa3f4491080eb062623dc2b0855d00e5004e2fd86910d06160402380130086011401d800d0aca0cac05a859701fa219c4718074800705c42c088c900e2042402880b70102000c0238043008a00ec00689a5012603b405a8b6f01e2230c8df809b155103c61798071119202e4a5c93a524ca563a05ac0b5030103b60e8813903ad024e0228013000a011c05882f520a20554049832303120d741ca86470f1e169c08d86d507e5024e82880450086011c3a883610d16024c7eb90730db20cb450289bf13ee215c5004003919201c42c08051000603b44d2400384ee160403880b1119203c40c088c316de0bcc09b80eb000504de56b8ad306d62b42078c317061e0c4c11688f7004e02d45b780eb05fe058a05ac313062e0c542c080fd067a02d4078836f167a08bc5c840f1966a08bc5b640b596ca2ccc12e80b4810316040288b8315aa020413b80ed16d60dac1b78b71026e2d8a076c12902aa028a05bc581119201c40288081016e09dc0c0921525922dba05bc8c9062608b447b80ed01e202dc51f8faf01bd020601d8047001a02043db87ab005a454209cc41f297104de19e8180826b0b3c5214133868e0712071c14901c504be1898311032d04260108c2881af04a401d81d281234aac0074021885204bc6c08c21184605c40488d89046a17d42c089bb09421bd47f588bb01ae35946c1818700422892048c109025e36047ae88051e463d6400780630122359402582671b060b7c6c5412f825e04c62138258825f04a429f854b084e02bc0978d8b02123084098823504de2864270800f0cc62a0a098c1091b16361c330803f13fd)))) (q (q (ReplayFast.packedGroup 6 0x63c03c803b0252087405180d7007e011c145826b0496521401d8027007208dc47b819f06be0da2023c0110756010c0758079007e0124009818f01ae0a5c094807b0f76202420580a50076087405d8047257631da024c011008603ac009818f00f25212009c0110756010c0758079007604a410e8015011a31cc744803f00c238ac0098071008f004405d803b014a009c47b8051213208b2021c04302120004031803b00162d141c9404580c6002a021c0111cf2063c03d87b700c620d48cd800e8063004476a402b863e0c4404f40298022154a00dc2410bb50066008808d034900060088001002204a43a8802b003610ac01880190052077439586a70c4900a6008803100aa1d442158019005200cc320824d0d0e3eac02182cf0ede27a2014c75100521902018c011085604a43a88553015e0114018401b82e2006a022c011050e1cb2021c75114a21d543b68a53148e006422b8a408053009c00a81290d8600a401ac12300d100c60188a5314a21d5c523403180622a2c3b88a7080631d643b28a6e80571d440be40298dc60d3c1a68064804b0044055806903d5006e012801b140900960948751004a0064057402593fe0044214802513e61dd43b78a01014e280a012c009048a28044fa877308ae27e200cc1290032031c12c401b93fe1d543ad87631406280446e89f2802300d400d8045010608cc0be801104da0a4200dc03300550046008804502110046008802b0036059c03c807b0052011c3d94011805600cc00d8167046600d40cd8199021201ec3d987b7107a20d401893a71ef21a9473f8025002239bc7008c6b086a0ae42558afa802300ac11980330036066c0848129084e250c2f280ad004a3a040f18e7c800b0044002804328ce071407a4047846600ac01a80331c5601dc73f8e7b0bda49e493d8e6f03c63a0200dc047003600ac1198129021e07141a58133005635a40194047803600ac11981931f66011a00dc0490035009601280308037263c1198427011200d408489a50c6600ac01981290466080410189f313f2152c00d959480930114023c035007d011601a8058805708cc015803b0252087406b8427002a048c79e828b04d60c9c0378069192500ae0948427006a0164098854b012e0114073802a808b04c421380d7025214fc2a5815b012e00ec051803500b201144a180dd04e2045c13286e30c4a2bf401f89fa808b04c421381290a96035c01a80590c7a00ae01f803513fe27f40158a010b6a003a01cc02700c900d6840842d04b2013c022804d04da07dc0be8035025201242168601098e1b8c0298243020602bc0ac821d008e00e4068955900b609ac4ee405b949a05b4007404781da293c5268a5314a2277434c804711c9013e02281f7006a10b418a8313048604a4081827109720a32026c04d02520124216854b009e1e341cd810102e21602027c42d009200d4026827302e21aa42114035806a0134024842d04861744139404d808a07dc024842d049a3ecc840808302fa09b4026803500c6175c06d404d849a07dc081804f001605140c98086808b00c4024842d002a013401a86c3008a28cc1274045809a01142a5803523fa08cc0be8129085a02fc090404d809a08cc022854b02fa1404024842d009d014e094810b0c820e9c1d281d50e8a08142fa823502324c8a027c129048602bc081864102b2286409786e2809b01142a582331d050126022853f09c208d427787250e4610b40948233049e098c30b804d0d863d6c189831112f61e04024404d846610b412c842d006a26ec8dc86210e4a13bc12180bf01aa040c138828b064e1e0201ac03500d9011e3738848806b020c00a826f07ee08cc0948035085a011429f814b008e1c9427784e109ce092413186170bb603041468011257248641918048808f0054137853f046605f40ea8641025210b405f875f008e09b474140479496294c3158eea808b10b412c4035806a00541fb826f16b616ac0228158806b17dc3638691085a0a3c1274031a102002473d4025884e002403e87bb111a1ecc012854b2b423a0a012c09d08764a12005c12902b2028c0129381001601d411a815704e100ae02c86dd0dc60d241048311007e25ec5b7401b84aa014a004c2330003000402381088003016400d856703ee00c400081f5047600ac0168718800300c401982670852000402381091f7e29dc0268008806304a4133804b085202bc00d803b00c6025c11d8073006204242148063012e035c025803b047604a413380af00e655647d0800f014608741358035004e28dc12c821314fd00d601d804b0476018c0948267085202bc04b807301ae0874135955901463e840078065023a083c51b8a7e806304a401d80a3043a035c01280b727010006163804b02523b4c2148267015e00d40008063012e01cc0184001806a39141638ed30852012c76780471b023efc0008e0e808f567400d4035858e3b4c00d856703ee07d411d804700763adc182802a8037006c163804b025200d43a8804f0076028c11d81b100b610a403180af012e003c2ba8073006201740ce917d031501ce21485f5012a039202ec035009e012c163801b007608ec09480a30362016c031800f0cc615d4243805d00120424524923880bb11ec5ed405b9db63b4c70a8e4b0a621fa2027c01b006a0b1c0fb804b0066) (q (ReplayFast.packedGroup 5 0x22e094825481130004113408780220582041c129043901fe00a8c5080ef000ca27407582520782039c00306f901c6001820a80db000c521406b800628ba034c003149d019e0018a5280cb000c4ee40618006291202ec0110249015e00880011b25015600080111de901460008e18809f0004727404d80060b5a01fc00305a100f600182d8805f00040088ec6805b04a405140238002362a00fc009008d007600e8011001239e200ec01d0042000400883df001a10a476b8287168a3d842978ecf0f5a42943f88e450e42512c707401d80223adc60a801d052e079200ec011001239e4019800f0aea02f403f4019803200740088eb7024a01f43dd8809003e078c30c401f80220ee200ec017003200cc12e800302520024019807d0f6e00743dd881505a20a5c3dc87f10f56007c0d880a9005a015a00fc0030252002473781850416081c297853301423ae44b4815f1c790076001803300fa1eec40a82d1052e1ee43f88079040a06c497f800f07ee078c12993b9023d005e075801700330f7c8f3800c802f3af400b809b038e03ac004804d1dce038473f4017a5fe03aa009c00300d6560a001c00303ee0eac00b8013003e01441d6805500b2000c0fb80170026007c1d58051075a01540948027007606a400e8023005e042401e804f0031007600e8017003e009c02d8039007e0174079403f8022005c00f801d00b600e406b824b000607dc00983ab00a20eb402a81290076028c10e80270356055405d91bf01f200fc7d786d114d1017e00e810500bb4894910405b804e04ac05a4055802204a401d80a3004e035c00a8429168a025c121802f0016096c01180b304960a34ad28b59025602d403380c314fe06b2029c65f001d0146008803500c6230a00fc01f0005013e0c281fa809b0044769404580223ada021c049006b005409480348083000466140178006005c00fc3ad0065005e00181f70076005c00f804500b1007e0088003003e0eb40b0401fa74e042200bc0110076004c00181f7075601542a281e70196069c0f58017090e04f44d7834b11d20582009c00100060eb411340058022000476b40038012017c00f8003000a3a040088b211cf1001602385451cf5000e0088013003e14bc09480470a8a0134084807d0f761ecc4048f310086063c73d804109462b1c81e93870e0a38042398003035638ac00281b2809b0044009801f0a5e04a42158e7900b208d425089e31c02097496c944b0ace05ec71581f303c22f32023c0011d05007e023801f023d011e009801f0212011c024d21f001d011e03e87b70f56078c7b08e6e8087004473c401380220eac02180eb0026) (ReplayFast.packedGroup 4 0xfdc0f1824d1b11004600c83f7049a042400c81e3000e004c32a80111dba14cc03881b103b10046009865503c601f43dd882510120fdc12680070c920d4c00880c51c9900660298012800f00640848033000e006e0098093001d001e02e800700360112003c1e3003a006408480310007004c32a83f7044a167410d807d0e061eec2b38815007a013412b8297000e081403f83990005007600c801b00260224017805703c6088c02a401b87be0036009952500190066009860100b1005e12b803e8027005c00c801d00be0084214809903ee00cc0278029050e093412e92d90026159c2ba808b013a1e240c0800f09a20c4c1a28c150035004e0198013182a023c03086c10b5a01ac177842904ba4b64032857b0ada175c060809f010200ac034832d02420dd4369824f11e60214454806700da1bb40ba402983ee00a404a8533012d013e2148099168a03bc0be804f06aa01aa02fc01d0212002402f80331cde3054048405f801200cc00f86bd04ba06d421492d90ace39ec70084a3086a512ca9c8e2b02f63a0403a8355264620843828072804b04a402f40038006293200ac01502520092049c00303e10006000809280230044071409d825207e204dc0010022044204cc129017d025e0018284812b000476f408f8252052a046c01114f9))) (q (ReplayFast.packedGroup 3 0x7600785750036002449592388037042400cc0590017000c002800100c62d14133800b004200040318048800b001400c800100c6003c9558088803301640114005803e004c006801900f20024002805101363c4c0a48094803300040208042802706c40064007852e001a008c00301050036001802c800f000406b400380760006006803300261804008801903c6016400081091d02000c02340018026180400c805907ee012cac6801107be025400480070026042401b80008023004c00894f50fdd004600c8011003601f43dd881500ed006e0e781088033004c300801b01d5004600380130cbe19540088185001e) (q (ReplayFast.packedGroup 2 0x400a807b0f721fc43dd8815001600fc0268071123614bc007812308c1002e005800929f239fa00ac00b0526006a006c115000b001400680010032002c00d801d02465634af780ab002a00d400b808701fe58ca00bc011001a001400380190002006c00e81232b1a57bc00a807b0f7620549b8801700dd) (ReplayFast.packedGroup 1 0xe059c000800900320232000c001000a000c01388f7080e0014001800100120044006802711ee02e402d80250071001e00380130036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33974 : (runProg 6 (evenMask 217) (s33974,get4 s33974 0) p33974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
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
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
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
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h30 h34 h36 h38 h44 h72 h82 h85 h94 h98 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u22 := (R u30 (R u21 (R u18 Z1100 18) 21) 30)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s33974 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3517,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z789,(R (R (R Z4810 u8 8) u22 22) u72 72),Z789,Z789⟩,⟨(R u37 Z1879 37),(R (R Z5927 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2753,(R (R Z7195 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),Z3792,(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R (R Z4898 u8 8) u72 72) u120 120),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨Z2150,(R (R Z6465 u44 44) u108 108),Z2150,Z2150⟩,⟨(R u121 Z2935 121),(R (R Z7472 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z515 27),(R (R Z4032 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R (R Z1354 u82 82) u94 94),Z5175,(R (R Z1354 u82 82) u94 94),(R (R Z1354 u82 82) u94 94)⟩,⟨Z2382,Z6758,Z2382,Z2382⟩,⟨(R u121 Z3150 121),Z7851,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z684,(R Z4718 u120 120),Z684,Z684⟩,⟨(R u30 (R Z1526 u22 22) 30),(R (R Z5477 u22 22) u120 120),(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨(R Z2588 u98 98),(R (R Z7016 u44 44) u108 108),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3598,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z822,(R (R Z4829 u8 8) u72 72),Z822,Z822⟩,⟨(R u101 Z1902 101),(R (R Z6074 u44 44) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2802 u120 120),Z7287,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R Z347 u72 72),Z3833,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1158,Z4978,Z1158,Z1158⟩,⟨Z2276,(R (R Z6632 u44 44) u108 108),Z2276,Z2276⟩,⟨(R u57 Z2951 57),(R (R Z7670 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z566,Z4156,Z566,Z566⟩,⟨(R u91 Z1388 91),(R Z5214 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2421,(R (R Z6865 u44 44) u108 108),Z2421,Z2421⟩,Z3196⟩,⟨⟨Z712,(R (R Z4751 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1592 91),(R Z5615 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2639,Z7038,Z2639,Z2639⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z954 27),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z6205 u44 44) u108 108),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2850,Z7367,Z2850,Z2850⟩⟩,⟨⟨Z455,Z3880,Z455,Z455⟩,⟨(R Z1197 u85 85),Z5066,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2320 101),(R (R Z6651 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7781 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4320 u22 22),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1423 91),(R Z5376 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2464,Z6900,Z2464,Z2464⟩,Z3247⟩,⟨⟨Z733,(R (R Z4770 u8 8) u72 72),Z733,Z733⟩,⟨Z1651,(R Z5756 u36 36),Z1651,Z1651⟩,⟨Z2665,(R (R Z7075 u44 44) u108 108),Z2665,Z2665⟩,Z3384⟩⟩,⟨⟨⟨Z177,Z3745,Z177,Z177⟩,⟨(R u18 Z1005 18),(R (R Z4874 u8 8) u72 72),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R (R u104 (R Z2062 u72 72) 104) u120 120),Z6272,(R (R u104 (R Z2062 u72 72) 104) u120 120),(R (R u104 (R Z2062 u72 72) 104) u120 120)⟩,⟨Z2874,Z7392,Z2874,Z2874⟩⟩,⟨⟨Z497,(R (R Z3998 u8 8) u72 72),Z497,Z497⟩,⟨Z1238,(R Z5128 u36 36),Z1238,Z1238⟩,⟨Z2358,Z6707,Z2358,Z2358⟩,⟨(R Z3102 u108 108),(R (R Z7827 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z668,(R Z4568 u36 36),Z668,Z668⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5432 u22 22),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u121 Z2529 121),Z6930,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3272⟩,⟨⟨Z764,(R (R Z4792 u8 8) u72 72),Z764,Z764⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z5812 u120 120),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R Z2698 u120 120),(R (R Z7156 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z799 u8 8),(R (R Z4814 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1889 101),Z5993,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2774 u38 38),(R (R Z7231 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z297 u72 72),Z3813,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1137,(R (R Z4902 u8 8) u72 72),Z1137,Z1137⟩,⟨(R (R Z2167 u98 98) u108 108),Z6480,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2939 121),Z7477,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z534,(R (R Z4040 u8 8) u72 72),Z534,Z534⟩,⟨(R (R Z1358 u82 82) u94 94),Z5180,(R (R Z1358 u82 82) u94 94),(R (R Z1358 u82 82) u94 94)⟩,⟨Z2392,(R (R Z6772 u44 44) u108 108),Z2392,Z2392⟩,(R u30 Z3168 30)⟩,⟨⟨(R u30 Z688 30),(R (R Z4733 u8 8) u72 72),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u27 Z1560 27),(R Z5488 u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2592 u82 82) u98 98),(R (R Z7020 u44 44) u108 108),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z828 u72 72),(R (R Z4835 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z6082,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2807,Z7295,Z2807,Z2807⟩⟩,⟨⟨Z352,Z3858,Z352,Z352⟩,⟨(R u21 Z1163 21),Z5003,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z2287 37),(R (R Z6638 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2974 121),Z7674,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z582,Z4180,Z582,Z582⟩,⟨(R u91 Z1392 91),Z5241,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2432,Z6871,Z2432,Z2432⟩,(R Z3206 u94 94)⟩,⟨⟨(R Z720 u94 94),(R (R Z4756 u8 8) u72 72),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1603,(R Z5670 u36 36),Z1603,Z1603⟩,⟨Z2645,Z7048,Z2645,Z2645⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z971 91),(R (R Z4853 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1995 101),Z6209,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2855 u120 120),(R (R Z7379 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z471,(R (R Z3974 u8 8) u72 72),Z471,Z471⟩,⟨Z1201,Z5083,Z1201,Z1201⟩,⟨Z2332,Z6662,Z2332,Z2332⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7788,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z630,Z4428,Z630,Z630⟩,⟨(R u91 Z1427 91),Z5384,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2471,(R (R Z6910 u44 44) u108 108),Z2471,Z2471⟩,Z3259⟩,⟨⟨Z749,(R (R Z4777 u8 8) u72 72),Z749,Z749⟩,⟨(R Z1655 u94 94),(R Z5776 u36 36),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2677,Z7079,Z2677,Z2677⟩,Z3390⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3750,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1021,(R (R Z4882 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u121 Z2093 121),Z6313,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2884 u40 40),(R (R Z7427 u44 44) u108 108),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z501,(R (R Z4006 u8 8) u72 72),Z501,Z501⟩,⟨(R (R Z1253 u72 72) u120 120),Z5135,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2368,Z6727,Z2368,Z2368⟩,⟨(R u57 Z3111 57),(R (R Z7831 u44 44) u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z672,Z4614,Z672,Z672⟩,⟨(R u30 Z1503 30),(R Z5443 u22 22),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u34 Z2544 34),Z6941,(R u34 Z2544 34),(R u34 Z2544 34)⟩,Z3276⟩,⟨⟨Z770,(R (R Z4797 u8 8) u72 72),Z770,Z770⟩,⟨Z1799,(R Z5849 u120 120),Z1799,Z1799⟩,⟨(R u37 Z2706 37),Z7161,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z806,(R (R Z4819 u8 8) u72 72),Z806,Z806⟩,⟨(R u101 Z1893 101),(R (R Z6004 u44 44) u108 108),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7273 u44 44) u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3820,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R (R Z1145 u85 85) u94 94),Z4946,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R Z2193 u44 44),(R (R Z6576 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2943 121),Z7486,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4048 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1379 91),Z5184,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2404,(R (R Z6786 u44 44) u108 108),Z2404,Z2404⟩,(R u30 Z3174 30)⟩,⟨⟨Z698,(R (R Z4737 u8 8) u72 72),Z698,Z698⟩,⟨(R u27 Z1570 27),(R Z5497 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2606,Z7024,Z2606,Z2606⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22),(R (R Z4840 u8 8) u72 72),(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22)⟩,⟨(R u101 Z1941 101),Z6101,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2816,Z7304,Z2816,Z2816⟩⟩,⟨⟨(R u1 Z417 1),Z3862,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1181,(R Z5043 u120 120),Z1181,Z1181⟩,⟨(R u37 Z2296 37),(R (R Z6643 u44 44) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2978 121),Z7680,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z596,Z4210,Z596,Z596⟩,⟨(R u27 Z1398 27),Z5301,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2438,Z6879,Z2438,Z2438⟩,(R Z3210 u94 94)⟩,⟨⟨Z724,(R (R Z4761 u8 8) u72 72),Z724,Z724⟩,⟨(R u30 Z1622 30),(R Z5734 u120 120),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2649,Z7056,Z2649,Z2649⟩,Z3359⟩⟩,⟨⟨⟨Z149,Z3670,Z149,Z149⟩,⟨(R u91 Z980 91),(R (R Z4857 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1999 101),Z6217,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2860,Z7383,Z2860,Z2860⟩⟩,⟨⟨(R Z480 u2 2),(R (R Z3982 u8 8) u72 72),(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5090 u22 22),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2345,Z6684,Z2345,Z2345⟩,⟨(R Z3075 u44 44),(R (R Z7819 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z643 u5 5),Z4468,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1446,Z5405,Z1446,Z1446⟩,⟨(R u104 Z2481 104),Z6917,(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3264⟩,⟨⟨Z754,(R (R Z4782 u8 8) u72 72),Z754,Z754⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5784 u36 36) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2687,Z7114,Z2687,Z2687⟩,Z3415⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3757,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1034,(R (R Z4888 u8 8) u72 72),Z1034,Z1034⟩,⟨Z2112,Z6325,Z2112,Z2112⟩,⟨(R u57 Z2917 57),Z7455,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z505,(R (R Z4014 u8 8) u72 72),Z505,Z505⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5148 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2374,Z6736,Z2374,Z2374⟩,⟨(R u121 Z3132 121),Z7838,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z676,(R Z4680 u120 120),Z676,Z676⟩,⟨(R u30 Z1510 30),(R Z5455 u22 22),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u18 Z2554 18),(R (R Z6975 u44 44) u108 108),(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3280⟩,⟨⟨Z774,(R (R (R Z4801 u8 8) u22 22) u72 72),Z774,Z774⟩,⟨Z1813,(R Z5853 u120 120),Z1813,Z1813⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7169,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3574,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z813,(R (R Z4824 u8 8) u72 72),Z813,Z813⟩,⟨(R u101 Z1897 101),Z6028,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2796,(R (R Z7277 u44 44) u108 108),Z2796,Z2796⟩⟩,⟨⟨(R Z326 u5 5),Z3826,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 Z1149 21),(R Z4957 u22 22),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z2219 u108 108),Z6590,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2947 57),Z7654,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4134,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1383 91),Z5190,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2414,(R (R Z6849 u44 44) u108 108),Z2414,Z2414⟩,Z3186⟩,⟨⟨Z704,(R (R Z4745 u8 8) u72 72),Z704,Z704⟩,⟨(R u91 Z1585 91),Z5531,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2626,Z7032,Z2626,Z2626⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u18 (R Z909 u2 2) 18) u22 22),(R (R (R Z4845 u8 8) u72 72) u120 120),(R (R u18 (R Z909 u2 2) 18) u22 22),(R (R u18 (R Z909 u2 2) 18) u22 22)⟩,⟨(R u37 Z1971 37),(R (R Z6142 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2829,Z7337,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z437 65),Z3868,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1193,(R Z5053 u120 120),Z1193,Z1193⟩,⟨(R u101 Z2311 101),(R (R Z6647 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2982 121),(R (R Z7777 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z608,(R Z4300 u120 120),Z608,Z608⟩,⟨(R u27 Z1403 27),(R Z5321 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2458 u44 44),Z6886,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3234⟩,⟨⟨Z728,(R (R Z4765 u8 8) u72 72),Z728,Z728⟩,⟨Z1641,Z5744,Z1641,Z1641⟩,⟨Z2656,Z7065,Z2656,Z2656⟩,Z3376⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3718,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R u18 Z992 18),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R (R u104 Z2058 104) u120 120),(R (R Z6266 u44 44) u108 108),(R (R u104 Z2058 104) u120 120),(R (R u104 Z2058 104) u120 120)⟩,⟨Z2866,Z7387,Z2866,Z2866⟩⟩,⟨⟨Z486,(R (R (R Z3990 u8 8) u22 22) u72 72),Z486,Z486⟩,⟨(R (R Z1227 u8 8) u22 22),Z5106,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R Z2353 u38 38),Z6696,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3096,(R (R Z7823 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z650,Z4512,Z650,Z650⟩,⟨Z1463,Z5409,Z1463,Z1463⟩,⟨(R u121 Z2516 121),Z6926,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3268⟩,⟨⟨Z759,(R (R Z4786 u8 8) u72 72),Z759,Z759⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R Z5788 u36 36),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2694 u120 120),(R (R Z7152 u44 44) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3432⟩⟩,⟨⟨⟨Z247,Z3764,Z247,Z247⟩,⟨(R Z1039 u82 82),(R (R Z4892 u8 8) u72 72),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u34 Z2134 34),Z6339,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2931 121),(R (R Z7468 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z509,(R (R Z4022 u8 8) u72 72),Z509,Z509⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5165,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2378,Z6744,Z2378,Z2378⟩,⟨(R u121 Z3142 121),Z7846,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z680,Z4700,Z680,Z680⟩,⟨(R u30 Z1519 30),(R (R (R Z5469 u22 22) u36 36) u120 120),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u34 (R u18 Z2560 18) 34),(R (R Z7002 u44 44) u108 108),(R u34 (R u18 Z2560 18) 34),(R u34 (R u18 Z2560 18) 34)⟩,Z3291⟩,⟨⟨Z780,(R (R (R Z4806 u8 8) u22 22) u72 72),Z780,Z780⟩,⟨(R u104 Z1851 104),(R Z5869 u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u101 Z2734 101),Z7182,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z3519,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨Z790,(R (R (R Z4811 u8 8) u22 22) u72 72),Z790,Z790⟩,⟨(R u37 Z1880 37),Z5958,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2755,Z7196,Z2755,Z2755⟩⟩,⟨⟨(R Z294 u72 72),Z3799,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R (R Z4899 u8 8) u72 72) u120 120),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z2162,(R (R Z6466 u44 44) u108 108),Z2162,Z2162⟩,⟨(R u121 Z2936 121),(R (R Z7473 u44 44) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R (R Z4034 u8 8) u72 72) u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1355 u82 82) u94 94),Z5176,(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨Z2383,Z6759,Z2383,Z2383⟩,⟨Z3155,Z7852,Z3155,Z3155⟩⟩,⟨⟨(R u30 Z685 30),(R Z4720 u120 120),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨Z1553,(R Z5479 u22 22),Z1553,Z1553⟩,⟨(R Z2589 u82 82),(R (R Z7017 u44 44) u108 108),(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3602,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z824 u72 72),(R (R Z4832 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 Z1903 101),(R (R Z6076 u44 44) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2803 u120 120),Z7290,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R Z348 u72 72),Z3835,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u21 Z1160 21),Z4980,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z2278 37),(R (R Z6633 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2952 57),(R (R Z7671 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z570,Z4160,Z570,Z570⟩,⟨(R u91 Z1389 91),(R Z5215 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2429,(R (R Z6866 u44 44) u108 108),Z2429,Z2429⟩,Z3198⟩,⟨⟨Z715,(R (R Z4752 u8 8) u72 72),Z715,Z715⟩,⟨(R u91 Z1596 91),Z5637,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2641,Z7041,Z2641,Z2641⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z964 91),(R (R Z4850 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z6206 u44 44) u108 108),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2852,Z7369,Z2852,Z2852⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨(R Z1198 u85 85),Z5067,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2322 101),(R (R Z6652 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7784,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4348 u22 22),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1424 91),(R Z5377 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2465,Z6901,Z2465,Z2465⟩,Z3251⟩,⟨⟨Z734,(R (R Z4773 u8 8) u72 72),Z734,Z734⟩,⟨Z1652,(R (R Z5757 u36 36) u120 120),Z1652,Z1652⟩,⟨(R Z2670 u36 36),Z7076,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3385⟩⟩,⟨⟨⟨Z181,Z3746,Z181,Z181⟩,⟨Z1006,(R (R Z4876 u8 8) u72 72),Z1006,Z1006⟩,⟨(R (R u104 (R Z2063 u72 72) 104) u120 120),Z6274,(R (R u104 (R Z2063 u72 72) 104) u120 120),(R (R u104 (R Z2063 u72 72) 104) u120 120)⟩,⟨Z2877,Z7394,Z2877,Z2877⟩⟩,⟨⟨Z498,(R (R Z4000 u8 8) u72 72),Z498,Z498⟩,⟨(R (R Z1250 u72 72) u120 120),Z5131,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2359,Z6708,Z2359,Z2359⟩,⟨(R Z3103 u108 108),(R (R Z7828 u44 44) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z669,(R Z4572 u36 36),Z669,Z669⟩,⟨(R Z1496 u94 94),(R Z5434 u22 22),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2532 121),Z6934,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3273⟩,⟨⟨Z765,(R (R Z4793 u8 8) u72 72),Z765,Z765⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z5813 u120 120),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R Z2699 u120 120),(R (R Z7157 u44 44) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z801 u8 8),(R (R Z4815 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1890 101),(R (R Z6001 u44 44) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7258 u44 44) u108 108),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z298,Z3814,Z298,Z298⟩,⟨(R (R (R Z1142 u82 82) u85 85) u94 94),(R (R Z4903 u8 8) u72 72),(R (R (R Z1142 u82 82) u85 85) u94 94),(R (R (R Z1142 u82 82) u85 85) u94 94)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6573 u44 44) u108 108),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2940 121),Z7481,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4042 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1371 27),Z5181,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2394,Z6773,Z2394,Z2394⟩,Z3169⟩,⟨⟨Z689,(R (R Z4734 u8 8) u72 72),Z689,Z689⟩,⟨(R u27 Z1564 27),(R (R Z5490 u22 22) u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z7021 u44 44) u108 108),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3309⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3614,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R Z829 u72 72),(R (R Z4836 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z6084,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2811,(R (R Z7300 u44 44) u108 108),Z2811,Z2811⟩⟩,⟨⟨Z406,Z3859,Z406,Z406⟩,⟨(R u21 Z1164 21),(R Z5008 u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z2290 37),(R (R Z6640 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2975 121),Z7675,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4182,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1393 91),Z5252,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2433,Z6872,Z2433,Z2433⟩,(R Z3207 u94 94)⟩,⟨⟨(R Z721 u94 94),(R (R Z4757 u8 8) u72 72),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1606,(R Z5721 u120 120),Z1606,Z1606⟩,⟨Z2646,Z7051,Z2646,Z2646⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z973 91),(R (R Z4854 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1996 101),Z6212,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2856 u120 120),(R (R Z7380 u44 44) u108 108),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z472,(R (R Z3976 u8 8) u72 72),Z472,Z472⟩,⟨Z1208,(R Z5084 u120 120),Z1208,Z1208⟩,⟨Z2335,Z6663,Z2335,Z2335⟩,⟨Z3052,Z7789,Z3052,Z3052⟩⟩,⟨⟨(R Z639 u5 5),Z4448,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1428 91),Z5397,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u104 Z2475 104),Z6911,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3260⟩,⟨⟨Z751,(R (R Z4778 u8 8) u72 72),Z751,Z751⟩,⟨(R Z1656 u94 94),(R (R Z5779 u36 36) u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2681,(R (R Z7111 u44 44) u108 108),Z2681,Z2681⟩,Z3401⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3752,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1022,(R (R (R Z4885 u8 8) u72 72) u120 120),Z1022,Z1022⟩,⟨(R u121 Z2096 121),(R (R Z6321 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2885 u40 40),Z7428,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z502,(R (R Z4008 u8 8) u72 72),Z502,Z502⟩,⟨Z1254,Z5136,Z1254,Z1254⟩,⟨Z2369,Z6729,Z2369,Z2369⟩,⟨(R u57 Z3112 57),(R (R Z7832 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z673,(R Z4660 u120 120),Z673,Z673⟩,⟨(R u30 Z1504 30),(R Z5445 u22 22),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u34 Z2547 34),Z6942,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3277⟩,⟨⟨Z771,(R (R Z4798 u8 8) u72 72),Z771,Z771⟩,⟨Z1801,Z5850,Z1801,Z1801⟩,⟨(R u37 Z2708 37),Z7162,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3547,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z807,(R (R Z4821 u8 8) u72 72),Z807,Z807⟩,⟨(R u101 Z1894 101),Z6005,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2784,(R (R Z7274 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3823,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u94 94),Z4947,(R (R (R Z1146 u82 82) u85 85) u94 94),(R (R (R Z1146 u82 82) u85 85) u94 94)⟩,⟨Z2207,Z6579,Z2207,Z2207⟩,⟨(R u121 Z2944 121),Z7487,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4122,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1380 91),(R Z5187 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2406,Z6792,Z2406,Z2406⟩,(R u30 Z3177 30)⟩,⟨⟨Z699,(R (R Z4738 u8 8) u72 72),Z699,Z699⟩,⟨(R u27 Z1571 27),(R (R Z5503 u22 22) u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2613,Z7026,Z2613,Z2613⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R Z4842 u8 8) u72 72),(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R u18 (R Z905 u17 17) 18) u22 22)⟩,⟨Z1958,Z6105,Z1958,Z1958⟩,⟨Z2819,Z7305,Z2819,Z2819⟩⟩,⟨⟨(R u1 Z424 1),Z3863,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1182,(R Z5047 u120 120),Z1182,Z1182⟩,⟨(R u101 Z2304 101),(R (R Z6644 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2979 121),Z7682,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z602,(R Z4256 u22 22),Z602,Z602⟩,⟨(R u27 Z1400 27),(R Z5314 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2439,Z6880,Z2439,Z2439⟩,Z3211⟩,⟨⟨Z725,(R (R Z4762 u8 8) u72 72),Z725,Z725⟩,⟨Z1626,Z5735,Z1626,Z1626⟩,⟨Z2651,(R (R Z7061 u44 44) u108 108),Z2651,Z2651⟩,Z3372⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3708,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u91 Z982 91),(R (R Z4858 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z2000 101),Z6232,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2861,Z7384,Z2861,Z2861⟩⟩,⟨⟨(R Z481 u2 2),(R (R Z3984 u8 8) u72 72),(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R Z1223 u22 22),(R Z5091 u22 22),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2348,Z6690,Z2348,Z2348⟩,⟨(R Z3076 u44 44),(R (R Z7820 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z645,Z4470,Z645,Z645⟩,⟨Z1447,Z5406,Z1447,Z1447⟩,⟨(R Z2484 u108 108),Z6920,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3265⟩,⟨⟨Z755,(R (R Z4783 u8 8) u72 72),Z755,Z755⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5785 u36 36) u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2688,Z7116,Z2688,Z2688⟩,Z3417⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3760,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1036 u82 82),(R (R Z4889 u8 8) u72 72),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z2117,Z6328,Z2117,Z2117⟩,⟨(R u57 Z2923 57),Z7458,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z506,(R (R Z4016 u8 8) u72 72),Z506,Z506⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5155 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2375,(R (R Z6741 u44 44) u108 108),Z2375,Z2375⟩,⟨(R u121 Z3136 121),Z7840,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u30 Z677 30),Z4684,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u30 Z1512 30),(R Z5461 u22 22),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u34 Z2555 34),Z6976,(R u34 Z2555 34),(R u34 Z2555 34)⟩,Z3281⟩,⟨⟨Z775,(R (R (R Z4802 u8 8) u22 22) u72 72),Z775,Z775⟩,⟨Z1814,Z5854,Z1814,Z1814⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7171,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3575,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z815,(R (R Z4825 u8 8) u72 72),Z815,Z815⟩,⟨(R u101 Z1898 101),Z6038,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2797,Z7279,Z2797,Z2797⟩⟩,⟨⟨Z343,Z3828,Z343,Z343⟩,⟨(R u21 Z1151 21),(R Z4960 u22 22),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2220 u108 108),Z6593,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2948 57),(R (R Z7667 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4142,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1384 91),Z5191,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2415,Z6850,Z2415,Z2415⟩,Z3187⟩,⟨⟨Z706,(R (R (R Z4747 u8 8) u72 72) u120 120),Z706,Z706⟩,⟨(R u91 Z1586 91),(R Z5555 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2627,Z7033,Z2627,Z2627⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z936,(R (R Z4846 u8 8) u72 72),Z936,Z936⟩,⟨(R u37 Z1972 37),(R (R Z6143 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2830,Z7339,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z441 65),Z3874,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1194,Z5060,Z1194,Z1194⟩,⟨(R u101 Z2313 101),(R (R Z6648 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7778 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z613 u108 108),Z4304,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1404 27),(R (R Z5323 u22 22) u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2460 u40 40) u44 44),Z6892,(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,Z3236⟩,⟨⟨Z729,(R (R Z4766 u8 8) u72 72),Z729,Z729⟩,⟨Z1642,(R Z5747 u120 120),Z1642,Z1642⟩,⟨Z2658,Z7067,Z2658,Z2658⟩,Z3378⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3722,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z995,(R (R Z4869 u8 8) u72 72),Z995,Z995⟩,⟨(R u104 (R Z2059 u72 72) 104),(R (R Z6267 u44 44) u108 108),(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨Z2868,Z7388,Z2868,Z2868⟩⟩,⟨⟨Z488,(R (R (R Z3992 u8 8) u22 22) u72 72),Z488,Z488⟩,⟨Z1228,Z5113,Z1228,Z1228⟩,⟨(R Z2354 u38 38),Z6702,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3099 u108 108),(R (R Z7824 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z654,Z4532,Z654,Z654⟩,⟨(R u21 Z1467 21),(R Z5412 u120 120),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u121 Z2519 121),Z6927,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3269⟩,⟨⟨Z760,(R (R Z4787 u8 8) u72 72),Z760,Z760⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R Z5803 u120 120),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2695 u120 120),(R (R Z7153 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3433⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3784,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1040,(R (R (R Z4894 u8 8) u72 72) u120 120),Z1040,Z1040⟩,⟨(R u34 Z2135 34),Z6340,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2932 121),(R (R Z7469 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z510,(R (R Z4024 u8 8) u72 72),Z510,Z510⟩,⟨Z1307,Z5171,Z1307,Z1307⟩,⟨Z2379,Z6748,Z2379,Z2379⟩,⟨(R u121 Z3143 121),Z7847,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u30 Z681 30),(R Z4710 u120 120),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u30 (R Z1521 u22 22) 30),(R (R Z5470 u22 22) u36 36),(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨(R u34 (R u18 Z2561 18) 34),Z7003,(R u34 (R u18 Z2561 18) 34),(R u34 (R u18 Z2561 18) 34)⟩,Z3293⟩,⟨⟨Z783,(R (R (R Z4807 u8 8) u22 22) u72 72),Z783,Z783⟩,⟨Z1854,(R Z5870 u120 120),Z1854,Z1854⟩,⟨(R u101 Z2738 101),Z7183,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z796,(R (R (R Z4812 u8 8) u22 22) u72 72),Z796,Z796⟩,⟨(R u37 Z1885 37),Z5965,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2758,Z7197,Z2758,Z2758⟩⟩,⟨⟨(R Z295 u72 72),Z3810,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R (R Z4900 u8 8) u72 72) u120 120),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6468 u44 44) u108 108),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2937 121),Z7475,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u27 Z522 27),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1356 u94 94),Z5177,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2388,Z6761,Z2388,Z2388⟩,Z3158⟩,⟨⟨Z686,Z4726,Z686,Z686⟩,⟨(R u27 Z1554 27),(R Z5481 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2590 u82 82) u98 98),(R (R Z7018 u44 44) u108 108),(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3603,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z825 u72 72),(R (R Z4833 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 Z1904 101),Z6078,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2805 u120 120),Z7291,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z349 u72 72),Z3840,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u21 Z1161 21),(R Z4987 u120 120),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z2284 37),(R (R Z6634 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2954 57),(R (R Z7672 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z576,Z4162,Z576,Z576⟩,⟨(R u91 Z1390 91),(R Z5217 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2430,(R (R Z6867 u44 44) u108 108),Z2430,Z2430⟩,Z3201⟩,⟨⟨(R Z718 u94 94),(R (R (R Z4753 u8 8) u22 22) u72 72),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u91 Z1597 91),(R Z5649 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2642,(R (R Z7046 u44 44) u108 108),Z2642,Z2642⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z967 91),(R (R Z4851 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z6207 u44 44) u108 108),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R Z2853 u120 120),(R (R Z7377 u44 44) u108 108),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z462,Z3883,Z462,Z462⟩,⟨Z1199,Z5071,Z1199,Z1199⟩,⟨Z2325,Z6656,Z2325,Z2325⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7785,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z618,Z4400,Z618,Z618⟩,⟨(R u91 Z1425 91),(R (R Z5378 u36 36) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u104 Z2469 104),Z6902,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3252⟩,⟨⟨Z738,(R (R Z4775 u8 8) u72 72),Z738,Z738⟩,⟨(R Z1653 u94 94),(R Z5774 u36 36),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2671 u36 36),Z7077,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3386⟩⟩,⟨⟨⟨Z183,Z3747,Z183,Z183⟩,⟨Z1008,(R (R (R Z4879 u8 8) u72 72) u120 120),Z1008,Z1008⟩,⟨(R u57 Z2067 57),Z6277,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2881,Z7395,Z2881,Z2881⟩⟩,⟨⟨Z499,(R (R Z4002 u8 8) u72 72),Z499,Z499⟩,⟨(R (R Z1251 u72 72) u120 120),Z5132,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2361,Z6719,Z2361,Z2361⟩,⟨Z3105,(R (R Z7829 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z670,(R (R Z4576 u36 36) u120 120),Z670,Z670⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5437 u22 22),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2537,(R (R Z6939 u44 44) u108 108),Z2537,Z2537⟩,Z3274⟩,⟨⟨Z766,(R (R (R Z4795 u8 8) u72 72) u120 120),Z766,Z766⟩,⟨(R (R Z1788 u33 33) u36 36),Z5816,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2700,Z7159,Z2700,Z2700⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3539,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z803 u8 8),(R (R (R Z4816 u8 8) u36 36) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1891 101),(R (R Z6002 u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7259,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z300,Z3816,Z300,Z300⟩,⟨(R (R (R Z1143 u82 82) u85 85) u94 94),Z4910,(R (R (R Z1143 u82 82) u85 85) u94 94),(R (R (R Z1143 u82 82) u85 85) u94 94)⟩,⟨Z2170,(R (R Z6574 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u121 Z2941 121),Z7483,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4044 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1377 27),Z5182,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2395,Z6776,Z2395,Z2395⟩,Z3172⟩,⟨⟨(R u30 Z690 30),(R (R Z4735 u8 8) u72 72),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u27 Z1565 27),(R Z5491 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2594,Z7022,Z2594,Z2594⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨Z88,Z3619,Z88,Z88⟩,⟨(R (R Z878 u82 82) u85 85),(R (R Z4837 u8 8) u72 72),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u101 Z1939 101),Z6086,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2813,Z7301,Z2813,Z2813⟩⟩,⟨⟨(R u1 Z408 1),Z3860,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1173,Z5022,Z1173,Z1173⟩,⟨(R u37 Z2291 37),(R (R Z6641 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2976 121),Z7676,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z592,Z4184,Z592,Z592⟩,⟨Z1394,Z5262,Z1394,Z1394⟩,⟨Z2434,Z6874,Z2434,Z2434⟩,(R Z3208 u94 94)⟩,⟨⟨(R Z722 u94 94),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1620 30),Z5723,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2647,Z7052,Z2647,Z2647⟩,Z3355⟩⟩,⟨⟨⟨Z139,Z3666,Z139,Z139⟩,⟨(R u91 Z977 91),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1997 101),Z6214,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2857 u120 120),(R (R Z7381 u44 44) u108 108),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z475,(R (R Z3978 u8 8) u72 72),Z475,Z475⟩,⟨Z1210,Z5085,Z1210,Z1210⟩,⟨Z2341,Z6664,Z2341,Z2341⟩,⟨(R Z3073 u44 44),Z7795,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4456 u120 120),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1429 91),Z5403,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u104 Z2476 104),Z6912,(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3262⟩,⟨⟨Z752,(R (R (R Z4780 u8 8) u72 72) u120 120),Z752,Z752⟩,⟨Z1657,(R Z5780 u36 36),Z1657,Z1657⟩,⟨Z2682,Z7112,Z2682,Z2682⟩,Z3403⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3754,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1032,(R (R Z4886 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u121 Z2102 121),(R (R Z6322 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2915 57),Z7429,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z503,(R (R (R Z4010 u8 8) u36 36) u72 72),Z503,Z503⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5137,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2370,Z6732,Z2370,Z2370⟩,⟨(R u57 Z3118 57),Z7834,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u30 Z674 30),Z4668,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u30 Z1506 30),(R Z5448 u22 22),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u34 (R u18 Z2551 18) 34),Z6943,(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩,Z3278⟩,⟨⟨Z772,(R (R (R Z4799 u8 8) u22 22) u72 72),Z772,Z772⟩,⟨Z1811,Z5851,Z1811,Z1811⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7164,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3550,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z809,(R (R (R Z4822 u8 8) u72 72) u120 120),Z809,Z809⟩,⟨(R u101 Z1895 101),Z6009,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2786,(R (R Z7275 u44 44) u108 108),Z2786,Z2786⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3824,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1147 u82 82) u94 94),(R Z4948 u120 120),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨Z2214,Z6581,Z2214,Z2214⟩,⟨(R u121 Z2945 121),Z7488,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4124,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1381 91),(R Z5188 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2411,(R (R Z6822 u44 44) u108 108),Z2411,Z2411⟩,(R u30 Z3178 30)⟩,⟨⟨Z701,(R (R Z4740 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1580 91),(R (R Z5505 u22 22) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2616,Z7030,Z2616,Z2616⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3635,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22),(R (R Z4843 u8 8) u72 72),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22)⟩,⟨(R u37 Z1969 37),Z6109,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2824,Z7306,Z2824,Z2824⟩⟩,⟨⟨Z429,Z3864,Z429,Z429⟩,⟨Z1183,Z5048,Z1183,Z1183⟩,⟨(R u101 Z2307 101),(R (R Z6645 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2980 121),Z7683,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z603,Z4292,Z603,Z603⟩,⟨(R u27 Z1401 27),(R Z5315 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2445,Z6882,Z2445,Z2445⟩,Z3219⟩,⟨⟨Z726,(R (R Z4763 u8 8) u72 72),Z726,Z726⟩,⟨Z1631,Z5736,Z1631,Z1631⟩,⟨Z2652,Z7062,Z2652,Z2652⟩,Z3373⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3713,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z985,(R (R (R Z4863 u8 8) u36 36) u72 72),Z985,Z985⟩,⟨(R u104 Z2042 104),Z6236,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2863,Z7385,Z2863,Z2863⟩⟩,⟨⟨(R Z484 u2 2),(R (R Z3986 u8 8) u72 72),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z5093 u22 22),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R Z2350 u38 38),Z6692,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3089,(R (R Z7821 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z647,Z4472,Z647,Z647⟩,⟨(R u30 (R u21 Z1455 21) 30),Z5407,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R u57 Z2490 57),Z6923,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3266⟩,⟨⟨Z757,(R (R (R Z4784 u8 8) u22 22) u72 72),Z757,Z757⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5786 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2689,(R (R Z7138 u44 44) u108 108),Z2689,Z2689⟩,Z3418⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3762,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1037 u82 82),(R (R (R Z4890 u8 8) u72 72) u120 120),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u34 Z2122 34),Z6337,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u57 Z2929 57),Z7459,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z507,(R (R Z4018 u8 8) u72 72),Z507,Z507⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5159,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2376,Z6742,Z2376,Z2376⟩,⟨(R u121 Z3137 121),Z7842,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z678,Z4688,Z678,Z678⟩,⟨(R u30 Z1513 30),(R Z5462 u22 22),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u34 (R u18 Z2557 18) 34),Z6978,(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩,Z3282⟩,⟨⟨Z776,(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),Z776,Z776⟩,⟨Z1817,(R Z5857 u120 120),Z1817,Z1817⟩,⟨(R u101 Z2729 101),Z7173,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3578,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z816,(R (R Z4826 u8 8) u72 72),Z816,Z816⟩,⟨(R u101 Z1899 101),Z6040,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2800 u120 120),Z7280,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z345,Z3829,Z345,Z345⟩,⟨(R u21 Z1152 21),(R (R Z4962 u22 22) u120 120),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2221 u108 108),(R (R Z6629 u44 44) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2949 57),(R (R Z7668 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z560,Z4146,Z560,Z560⟩,⟨(R u91 Z1385 91),Z5192,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2418,(R (R Z6863 u44 44) u108 108),Z2418,Z2418⟩,Z3192⟩,⟨⟨Z708,(R (R Z4749 u8 8) u72 72),Z708,Z708⟩,⟨(R u91 Z1590 91),(R Z5588 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2630,Z7036,Z2630,Z2630⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z941 27),(R (R Z4847 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1973 37),(R (R Z6144 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2845,(R (R Z7363 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨(R u65 Z443 65),Z3875,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1195 u85 85),Z5061,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2316 101),(R (R Z6649 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7779 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z614 u108 108),Z4308,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1421 91),(R Z5325 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2461 u40 40) u44 44),(R (R Z6894 u44 44) u108 108),(R (R Z2461 u40 40) u44 44),(R (R Z2461 u40 40) u44 44)⟩,Z3245⟩,⟨⟨Z731,(R (R Z4767 u8 8) u72 72),Z731,Z731⟩,⟨Z1649,Z5750,Z1649,Z1649⟩,⟨Z2660,Z7070,Z2660,Z2660⟩,Z3380⟩⟩,⟨⟨⟨Z175,Z3742,Z175,Z175⟩,⟨(R u18 Z1001 18),(R (R (R Z4872 u8 8) u72 72) u120 120),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R (R u104 (R Z2060 u72 72) 104) u120 120),(R (R Z6268 u44 44) u108 108),(R (R u104 (R Z2060 u72 72) 104) u120 120),(R (R u104 (R Z2060 u72 72) 104) u120 120)⟩,⟨Z2870,Z7389,Z2870,Z2870⟩⟩,⟨⟨Z491,(R (R Z3994 u8 8) u72 72),Z491,Z491⟩,⟨Z1229,Z5116,Z1229,Z1229⟩,⟨(R Z2355 u38 38),Z6704,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3100,(R (R Z7825 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z665,(R Z4540 u120 120),Z665,Z665⟩,⟨Z1489,(R (R Z5427 u22 22) u120 120),Z1489,Z1489⟩,⟨(R u121 Z2523 121),Z6928,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3270⟩,⟨⟨Z761,(R (R Z4788 u8 8) u72 72),Z761,Z761⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),Z5805,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨(R Z2696 u120 120),(R (R Z7154 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3439⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),Z3786,(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1041 u82 82),(R (R Z4896 u8 8) u72 72),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u34 Z2137 34),Z6344,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R u121 Z2933 121),(R (R Z7470 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z511,(R (R Z4026 u8 8) u72 72),Z511,Z511⟩,⟨(R u30 (R u18 Z1324 18) 30),Z5172,(R u30 (R u18 Z1324 18) 30),(R u30 (R u18 Z1324 18) 30)⟩,⟨Z2380,Z6749,Z2380,Z2380⟩,⟨(R u121 Z3144 121),Z7849,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z682,(R Z4712 u120 120),Z682,Z682⟩,⟨(R u30 (R Z1524 u22 22) 30),(R (R Z5472 u22 22) u36 36),(R u30 (R Z1524 u22 22) 30),(R u30 (R Z1524 u22 22) 30)⟩,⟨Z2568,Z7005,Z2568,Z2568⟩,Z3294⟩,⟨⟨Z784,(R (R (R Z4808 u8 8) u22 22) u72 72),Z784,Z784⟩,⟨(R u104 Z1863 104),(R Z5871 u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u101 Z2740 101),Z7184,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3522,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z798 u8 8),(R (R Z4813 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z5969,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2764,Z7201,Z2764,Z2764⟩⟩,⟨⟨(R Z296 u72 72),Z3811,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R (R Z4901 u8 8) u72 72),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6469,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2938 121),Z7476,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4038 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1357 u82 82),(R Z5179 u120 120),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2389,Z6770,Z2389,Z2389⟩,Z3161⟩,⟨⟨(R u30 Z687 30),Z4732,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u27 Z1558 27),(R Z5487 u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2591 u82 82) u98 98),(R (R Z7019 u44 44) u108 108),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3604,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z827 u72 72),(R (R (R Z4834 u8 8) u72 72) u120 120),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z6080,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2806,Z7292,Z2806,Z2806⟩⟩,⟨⟨(R Z350 u72 72),Z3854,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u21 Z1162 21),(R Z4998 u120 120),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z2285 37),(R (R Z6636 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2973 121),Z7673,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z577,Z4164,Z577,Z577⟩,⟨(R u91 Z1391 91),(R Z5221 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2431,(R (R Z6868 u44 44) u108 108),Z2431,Z2431⟩,Z3205⟩,⟨⟨Z719,(R (R Z4754 u8 8) u72 72),Z719,Z719⟩,⟨(R u91 Z1598 91),Z5651,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2644,Z7047,Z2644,Z2644⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z970 91),(R (R Z4852 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z6208 u44 44) u108 108),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R Z2854 u120 120),(R (R Z7378 u44 44) u108 108),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z463,Z3884,Z463,Z463⟩,⟨(R Z1200 u85 85),Z5072,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2329,Z6657,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7786,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z621,Z4424,Z621,Z621⟩,⟨(R u91 Z1426 91),(R Z5379 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u104 Z2470 104),Z6908,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3258⟩,⟨⟨Z739,(R (R Z4776 u8 8) u72 72),Z739,Z739⟩,⟨(R Z1654 u94 94),(R (R Z5775 u36 36) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2676,Z7078,Z2676,Z2676⟩,Z3388⟩⟩,⟨⟨⟨Z187,Z3749,Z187,Z187⟩,⟨Z1014,(R (R Z4881 u8 8) u72 72),Z1014,Z1014⟩,⟨(R u57 Z2074 57),Z6280,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R Z2882 u40 40),Z7425,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z500,(R (R Z4004 u8 8) u72 72),Z500,Z500⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5134 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2367,(R (R Z6724 u44 44) u108 108),Z2367,Z2367⟩,⟨(R u57 Z3106 57),(R (R Z7830 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z671,(R Z4584 u36 36),Z671,Z671⟩,⟨(R u30 Z1501 30),(R Z5441 u22 22),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2541,Z6940,Z2541,Z2541⟩,Z3275⟩,⟨⟨Z768,(R (R Z4796 u8 8) u72 72),Z768,Z768⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z5848 u120 120),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u37 Z2703 37),Z7160,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z804,(R (R Z4817 u8 8) u72 72),Z804,Z804⟩,⟨(R u101 Z1892 101),(R (R Z6003 u44 44) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7272 u44 44) u108 108),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z317,Z3817,Z317,Z317⟩,⟨(R (R Z1144 u82 82) u85 85),Z4926,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2188,(R (R Z6575 u44 44) u108 108),Z2188,Z2188⟩,⟨(R u121 Z2942 121),Z7485,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4046 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1378 91),(R Z5183 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2401,Z6784,Z2401,Z2401⟩,(R u30 Z3173 30)⟩,⟨⟨(R u30 Z691 30),(R (R (R Z4736 u8 8) u22 22) u72 72),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u27 Z1566 27),(R Z5493 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2600,Z7023,Z2600,Z2600⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z898 18),(R (R Z4838 u8 8) u72 72),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u101 Z1940 101),Z6088,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2815,Z7303,Z2815,Z2815⟩⟩,⟨⟨(R u1 Z411 1),Z3861,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1180,Z5042,Z1180,Z1180⟩,⟨(R u37 Z2294 37),(R (R Z6642 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2977 121),Z7678,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z593,Z4206,Z593,Z593⟩,⟨(R u27 Z1396 27),(R Z5264 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2435,Z6878,Z2435,Z2435⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z723 u94 94),(R (R Z4759 u8 8) u72 72),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1621 30),Z5724,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2648,Z7053,Z2648,Z2648⟩,Z3357⟩⟩,⟨⟨⟨Z141,Z3668,Z141,Z141⟩,⟨(R u91 Z979 91),(R (R Z4856 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1998 101),Z6216,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2858,(R (R Z7382 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨Z478,(R (R Z3980 u8 8) u72 72),Z478,Z478⟩,⟨Z1219,(R Z5089 u22 22),Z1219,Z1219⟩,⟨Z2342,Z6678,Z2342,Z2342⟩,⟨Z3074,(R (R Z7818 u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨(R Z642 u5 5),Z4464,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1430 91),(R Z5404 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2477,Z6916,Z2477,Z2477⟩,Z3263⟩,⟨⟨Z753,(R (R Z4781 u8 8) u72 72),Z753,Z753⟩,⟨(R Z1658 u94 94),(R (R Z5783 u36 36) u120 120),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2683,Z7113,Z2683,Z2683⟩,Z3412⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3756,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1033,(R (R Z4887 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u121 Z2106 121),(R (R Z6324 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2916 57),(R (R Z7454 u44 44) u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z504,(R (R (R Z4012 u8 8) u36 36) u72 72),Z504,Z504⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5139,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2371,Z6733,Z2371,Z2371⟩,⟨(R u57 Z3123 57),Z7837,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z675,Z4676,Z675,Z675⟩,⟨(R u30 Z1507 30),(R Z5452 u22 22),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u34 Z2553 34),Z6944,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3279⟩,⟨⟨Z773,(R (R (R Z4800 u8 8) u22 22) u72 72),Z773,Z773⟩,⟨Z1812,Z5852,Z1812,Z1812⟩,⟨(R u37 Z2714 37),Z7165,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z810,(R (R Z4823 u8 8) u72 72),Z810,Z810⟩,⟨(R u101 Z1896 101),Z6021,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2788,(R (R Z7276 u44 44) u108 108),Z2788,Z2788⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3825,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1148,(R Z4953 u22 22),Z1148,Z1148⟩,⟨(R Z2217 u108 108),Z6585,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2946,(R (R Z7653 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z555 91),Z4128,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1382 91),(R Z5189 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2412,Z6823,Z2412,Z2412⟩,Z3179⟩,⟨⟨Z702,(R (R Z4742 u8 8) u72 72),Z702,Z702⟩,⟨(R u91 Z1584 91),(R Z5507 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2621,Z7031,Z2621,Z2621⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22),(R (R Z4844 u8 8) u72 72),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22)⟩,⟨(R u37 Z1970 37),(R (R Z6141 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2827,(R (R Z7336 u44 44) u108 108),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1184,Z5050,Z1184,Z1184⟩,⟨(R u101 Z2310 101),(R (R Z6646 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2981 121),(R (R Z7776 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z605,Z4296,Z605,Z605⟩,⟨(R u27 Z1402 27),(R Z5316 u22 22),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2451,Z6885,Z2451,Z2451⟩,Z3233⟩,⟨⟨Z727,(R (R (R Z4764 u8 8) u72 72) u120 120),Z727,Z727⟩,⟨Z1640,Z5737,Z1640,Z1640⟩,⟨Z2654,Z7063,Z2654,Z2654⟩,Z3375⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3716,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z989,(R (R (R Z4866 u8 8) u36 36) u72 72),Z989,Z989⟩,⟨(R u104 Z2048 104),(R (R Z6265 u44 44) u108 108),(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨Z2864,Z7386,Z2864,Z2864⟩⟩,⟨⟨(R Z485 u2 2),(R (R Z3988 u8 8) u72 72),(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z5100 u22 22),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R Z2351 u38 38),Z6694,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3093,(R (R Z7822 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z648,(R Z4500 u120 120),Z648,Z648⟩,⟨(R u21 Z1461 21),(R Z5408 u120 120),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u57 Z2493 57),(R (R Z6925 u44 44) u108 108),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3267⟩,⟨⟨Z758,(R (R Z4785 u8 8) u72 72),Z758,Z758⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R Z5787 u36 36),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2693,Z7139,Z2693,Z2693⟩,Z3425⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3763,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1038 u82 82),(R (R Z4891 u8 8) u72 72),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u34 Z2126 34),Z6338,(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u121 Z2930 121),Z7460,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z508,(R (R Z4020 u8 8) u72 72),Z508,Z508⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5162,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2377,Z6743,Z2377,Z2377⟩,⟨(R u121 Z3138 121),Z7843,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u30 Z679 30),Z4692,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u30 Z1516 30),(R (R Z5467 u22 22) u36 36),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u34 Z2558 34),Z6980,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3283⟩,⟨⟨Z777,(R (R (R Z4805 u8 8) u22 22) u72 72),Z777,Z777⟩,⟨(R u104 Z1850 104),(R Z5863 u120 120),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u101 Z2732 101),(R (R Z7181 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3579,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z819,(R (R Z4827 u8 8) u72 72),Z819,Z819⟩,⟨(R u101 Z1901 101),Z6044,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2801 u120 120),Z7286,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z346,Z3830,Z346,Z346⟩,⟨Z1154,(R Z4964 u22 22),Z1154,Z1154⟩,⟨Z2222,(R (R Z6630 u44 44) u108 108),Z2222,Z2222⟩,⟨(R u57 Z2950 57),(R (R Z7669 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z565,Z4154,Z565,Z565⟩,⟨(R u91 Z1387 91),(R (R Z5212 u22 22) u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2420,(R (R Z6864 u44 44) u108 108),Z2420,Z2420⟩,Z3195⟩,⟨⟨Z710,(R (R Z4750 u8 8) u72 72),Z710,Z710⟩,⟨(R u91 Z1591 91),Z5599,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2632,Z7037,Z2632,Z2632⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z945 27),(R (R Z4848 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1974 37),Z6154,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2847,Z7365,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z450 65),Z3879,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1196 u85 85),Z5065,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2317 101),(R (R Z6650 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7780 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z615 u108 108),Z4312,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1422 91),Z5352,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u104 Z2463 104),Z6897,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3246⟩,⟨⟨Z732,(R (R (R Z4769 u8 8) u22 22) u72 72),Z732,Z732⟩,⟨Z1650,(R Z5755 u36 36),Z1650,Z1650⟩,⟨Z2662,Z7073,Z2662,Z2662⟩,Z3382⟩⟩,⟨⟨⟨Z176,Z3743,Z176,Z176⟩,⟨(R u18 Z1002 18),(R (R Z4873 u8 8) u72 72),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R (R u104 (R Z2061 u72 72) 104) u120 120),Z6269,(R (R u104 (R Z2061 u72 72) 104) u120 120),(R (R u104 (R Z2061 u72 72) 104) u120 120)⟩,⟨Z2872,Z7390,Z2872,Z2872⟩⟩,⟨⟨Z496,(R (R Z3996 u8 8) u72 72),Z496,Z496⟩,⟨Z1232,(R Z5117 u36 36),Z1232,Z1232⟩,⟨Z2356,Z6706,Z2356,Z2356⟩,⟨(R Z3101 u108 108),(R (R Z7826 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z666,Z4548,Z666,Z666⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5431 u22 22),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u121 Z2525 121),Z6929,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3271⟩,⟨⟨Z763,(R (R Z4790 u8 8) u72 72),Z763,Z763⟩,⟨Z1765,(R Z5807 u120 120),Z1765,Z1765⟩,⟨Z2697,(R (R Z7155 u44 44) u108 108),Z2697,Z2697⟩,Z3441⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3787,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R Z4897 u8 8) u72 72),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R Z2140 u44 44),Z6348,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2934 121),(R (R Z7471 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z512,(R (R Z4028 u8 8) u72 72),Z512,Z512⟩,⟨Z1349,(R Z5174 u120 120),Z1349,Z1349⟩,⟨Z2381,(R (R Z6757 u44 44) u108 108),Z2381,Z2381⟩,⟨(R u121 Z3149 121),Z7850,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u30 Z683 30),(R Z4716 u120 120),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u30 (R Z1525 u22 22) 30),(R Z5475 u22 22),(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨Z2578,Z7008,Z2578,Z2578⟩,Z3296⟩,⟨⟨Z787,(R (R (R (R Z4809 u8 8) u22 22) u72 72) u120 120),Z787,Z787⟩,⟨(R (R Z1868 u98 98) u108 108),Z5882,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2748 u85 85),Z7187,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33974 ok33974)
