import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s14269 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 8117450176030667472910) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 9002839869819446395028) (lf 107598678058756990325784612) (lf 125356405981191)) (node (node (lf 1171471) (lf 13154648132) (lf 1171471) (lf 1171471)) (lf 1026932878448541828) (lf 8523751535) (lf 963882481986748492)) (node (lf 1812111373) (lf 14027448463) (lf 16712130791) (lf 112162668970060)) (node (lf 12550791339) (lf 66526963769429) (lf 3244369) (lf 1135043460841013348))) (node (node (node (lf 1155205) (lf 96766955749396) (lf 1155205) (lf 1155205)) (lf 16577257623) (lf 9076870068535266394278) (lf 1144026464598868044)) (node (node (lf 10805715085) (lf 107763951239216) (lf 10805715085) (lf 10805715085)) (lf 5973352521) (lf 17114718415) (lf 1117018063457157220)) (node (lf 1288063580033433614) (lf 114912858316945) (lf 136905641238745) (lf 139654889685118)) (node (lf 1433647) (lf 14832787611) (lf 3514795) (lf 15235317828))) (node (node (node (lf 1384583) (lf 10738647062) (lf 1384583) (lf 1384583)) (lf 105015911276715) (lf 8855486620552901755048) (lf 1035951068658057312)) (node (node (lf 14161240211) (lf 127556637229126) (lf 14161240211) (lf 14161240211)) (lf 13893198019) (lf 1085497268139327664) (lf 1135020367472607278)) (node (lf 125906229502117) (lf 14430134467) (lf 14093884496544902529086) (lf 138552290213966)) (node (lf 131403519221903) (lf 1843407) (lf 3506545) (lf 8117360102938608271372))) (node (node (node (lf 11476770955) (lf 8117450182627737239578) (lf 11476770955) (lf 11476770955)) (lf 139650796044462) (lf 1663147) (lf 138555109204088)) (node (lf 5972893719) (lf 121509793800333) (lf 8121131093) (lf 16912957620)) (node (lf 7046897705) (lf 14564384979) (lf 3326229) (lf 138553900974164)) (node (lf 1080961229026295952) (lf 15101304993) (lf 3506559) (lf 8117261024846317568014)))) (node (node (node (node (lf 1335431) (lf 8117504219226196017166) (lf 1335431) (lf 1335431)) (lf 12416606375) (lf 128108474179749) (lf 16912908421)) (node (node (lf 113811198697611) (lf 13959954512) (lf 113811198697611) (lf 113811198697611)) (lf 47834057990211) (lf 7449927759) (lf 123156845822036)) (node (lf 6241345549) (lf 16040714383) (lf 2089207) (lf 16912957524)) (node (lf 97318390292645) (lf 136904298930391) (lf 3473749) (lf 9372026979807314968678))) (node (node (node (lf 1105927) (lf 8117459186528457113620) (lf 1105927) (lf 1105927)) (lf 1107986675349635222) (lf 62129454243941) (lf 123154362794068)) (node (node (lf 14027071633) (lf 120958090969136) (lf 14027071633) (lf 14027071633)) (lf 15638012103) (lf 1974385) (lf 138553901547622)) (node (lf 15033704592) (lf 132506252353741) (lf 1121531563521933496) (lf 1080976068271833164)) (node (lf 34637904994319) (lf 120960373571738) (lf 3506533) (lf 15235514460))) (node (node (node (lf 1384581) (lf 114359276273686) (lf 1384581) (lf 1384581)) (lf 104466155454618) (lf 892971) (lf 1117018060839911524)) (node (node (lf 810731505810817156) (lf 120960775323736) (lf 810731505810817156) (lf 810731505810817156)) (lf 1663115) (lf 2023669) (lf 1135030263077404718)) (node (lf 8412526040113757855876) (lf 51133264076869) (lf 17114783935) (lf 1135033563759820878)) (node (lf 8781505959783715651750) (lf 1761487) (lf 3408249) (lf 107761535320076))) (node (node (node (lf 13624270987) (lf 120956614574106) (lf 13624270987) (lf 13624270987)) (lf 13356277955) (lf 7315693645) (lf 1008901985586118702)) (node (lf 12416393367) (lf 8707854109071898132620) (lf 16712114357) (lf 138552156782668)) (node (lf 11879653541) (lf 14564384919) (lf 3457327) (lf 139654889193556)) (node (lf 12148170899) (lf 123709890961569) (lf 123156846141536) (lf 855771899660582926)))) (node (node (node (node (lf 1597579) (lf 120955809267726) (lf 1597579) (lf 1597579)) (lf 16577454265) (lf 8707908163813707907236) (lf 139650460065918)) (node (node (lf 927837190347636870) (lf 8117360117232259432486) (lf 927837190347636870) (lf 927837190347636870)) (lf 127008023109831) (lf 7449731119) (lf 1026938374328189014)) (node (lf 761877) (lf 62127843434573) (lf 2039929) (lf 1080987068354396256)) (node (lf 130304007577741) (lf 1008925627905540248) (lf 3473751) (lf 1144052859924365424))) (node (node (node (lf 581639) (lf 118757188632596) (lf 581639) (lf 581639)) (lf 12416622761) (lf 62129454227497) (lf 16912539732)) (node (node (lf 10134659219) (lf 8117504245614475083838) (lf 10134659219) (lf 10134659219)) (lf 14564335817) (lf 13577312605488510795824) (lf 139654889570430)) (node (lf 11208532131) (lf 8855446076609906966728) (lf 1121530463204868280) (lf 9150548943038434689100)) (node (lf 91277957943850287122137102) (lf 6510321741) (lf 3457387) (lf 81373255860236))) (node (node (node (lf 1646737) (lf 828750302701617178) (lf 1646737) (lf 1646737)) (lf 516143) (lf 1941731) (lf 1144040758250029158)) (node (lf 98966248267908) (lf 51132727140365) (lf 2023651) (lf 1135032462100693038)) (node (lf 11745419427) (lf 102762974726248130400632900) (lf 3514795) (lf 138552827101268)) (node (lf 1450033) (lf 1843297) (lf 3506553) (lf 120955675049996))) (node (node (node (lf 1155085) (lf 972874287273410608) (lf 1155085) (lf 1155085)) (lf 14161600707) (lf 16175177901) (lf 123157383315552)) (node (lf 14563877013) (lf 12322920481182758551622) (lf 1135043461982748852) (lf 1008923976355545174)) (node (lf 1400875) (lf 14430036119) (lf 3260741) (lf 1135043459901489238)) (node (lf 12550824099) (lf 843875) (lf 1080959577141149742) (lf 8117315068041846112270)))) (node (node (node (node (lf 7158066364012550996100) (lf 990879888884596756) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12013854871) (lf 108203214782563297027211302) (lf 1008918475777507404)) (node (node (lf 9731956877) (lf 8117504232420335550502) (lf 9731956877) (lf 9731956877)) (lf 8486466157489772093574) (lf 16175194287) (lf 138553498894432)) (node (lf 4228079631) (lf 101553310987325458780586000) (lf 13872496543863466033208) (lf 138553901662310)) (node (lf 8707655931444491223180) (lf 1117015867454455960) (lf 3375457) (lf 15234940950))) (node (node (node (lf 1630343) (lf 84672461881366) (lf 1630343) (lf 1630343)) (lf 16711622809) (lf 136905372803273) (lf 138552827502678)) (node (node (lf 10403111059) (lf 118760409858116) (lf 10403111059) (lf 10403111059)) (lf 13893214411) (lf 1085498367919587536) (lf 918829987132964910)) (node (lf 1351717) (lf 8855446076609906933904) (lf 16980541660) (lf 9150666036628746534988)) (node (lf 97318524510351) (lf 16980353229) (lf 3375473) (lf 936836692819181580))) (node (node (node (lf 7379454317793767374980) (lf 8117360110635189665818) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 12819325103) (lf 1958091) (lf 1144046255808168048)) (node (lf 14429659287) (lf 112713566560397) (lf 1728691) (lf 1135039059170557998)) (node (lf 2751782949) (lf 48934106488855) (lf 3211529) (lf 1117018059967332436)) (node (lf 132503030833297) (lf 193520556802128) (lf 3359103) (lf 720658413281001486))) (node (node (node (lf 774698310208405636) (lf 990896382364319806) (lf 774698310208405636) (lf 774698310208405636)) (lf 97926090784102505085681668) (lf 16980484301) (lf 112162669690956)) (node (lf 1269787) (lf 12322920480632667160590) (lf 8523800679) (lf 1144037462735044704)) (node (lf 11611234467) (lf 53332287348821) (lf 3440975) (lf 1135039062526001248)) (node (lf 134702322458773) (lf 1859747) (lf 113261778346062) (lf 101164599672846))))) (node (node (node (node (node (lf 1138821) (lf 107761669537806) (lf 1138821) (lf 1138821)) (lf 1098977826827436180) (lf 107598678076771388835266596) (lf 131953476018288)) (node (node (lf 3154255887) (lf 990900780410830918) (lf 3154255887) (lf 3154255887)) (lf 1026932878649892996) (lf 7584211023) (lf 1008918478260535372)) (node (lf 221205) (lf 131405666967695) (lf 16712130775) (lf 138552156831820)) (node (lf 11745452171) (lf 103971162662587912732344344) (lf 3260753) (lf 1144052859119059044))) (node (node (node (lf 1220741) (lf 8117423157731438084116) (lf 1220741) (lf 1220741)) (lf 855785096216887446) (lf 9076843046387410583718) (lf 963883579015348302)) (node (node (lf 11879456909) (lf 108863462883376) (lf 11879456909) (lf 11879456909)) (lf 7047094345) (lf 17114718383) (lf 138553767329892)) (node (lf 10805772432) (lf 132505178595529) (lf 136905641238713) (lf 927853679062138956)) (node (lf 26941189349391) (lf 1728715) (lf 3375461) (lf 15235334214))) (node (node (node (lf 1646727) (lf 96767089967126) (lf 1646727) (lf 1646727)) (lf 105015911276699) (lf 9150634525732254580904) (lf 138553498591328)) (node (node (lf 7748434236364146507923) (lf 118761215164496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1695947) (lf 974965) (lf 138550142730286)) (node (lf 6641602578041397330052) (lf 14430134419) (lf 1720444884832141374) (lf 1135024767666667598)) (node (lf 105015105904783) (lf 2089185) (lf 3424627) (lf 96766418878476))) (node (node (node (lf 13624254603) (lf 8117459189826991996954) (lf 13624254603) (lf 13624254603)) (lf 516153) (lf 1071986468854513834) (lf 1144050653854679160)) (node (lf 5972893717) (lf 8707854109071898132676) (lf 7852564565) (lf 112162266316876)) (node (lf 11342766245) (lf 119311441748119) (lf 3359007) (lf 1117024657037197396)) (node (lf 1482931) (lf 15101272273) (lf 139647037456389) (lf 84671925010446)))) (node (node (node (node (lf 1597575) (lf 114358739402766) (lf 1597575) (lf 1597575)) (lf 12416606359) (lf 134705543946405) (lf 16912908423)) (node (node (lf 783705509597364358) (lf 14496825432) (lf 783705509597364358) (lf 783705509597364358)) (lf 56630687883331) (lf 7449927727) (lf 125355869110356)) (node (lf 761883) (lf 8781587041621250719886) (lf 16577781975) (lf 1008923976758198358)) (node (lf 97318390292621) (lf 136904298930377) (lf 3490133) (lf 1135043460975231078))) (node (node (node (lf 122887) (lf 108861583835156) (lf 122887) (lf 122887)) (lf 1107989974287171734) (lf 66527500755045) (lf 131950455947348)) (node (node (lf 14027202705) (lf 127555160834096) (lf 14027202705) (lf 14027202705)) (lf 14027399365) (lf 62129454063665) (lf 1117024660526923888)) (node (lf 123156108083344) (lf 123709085556881) (lf 1121531563521802424) (lf 1117004865827668044)) (node (lf 34637770711055) (lf 1810525) (lf 3359079) (lf 15571116136))) (node (node (node (lf 1646725) (lf 120956346138646) (lf 1646725) (lf 1646725)) (lf 102816283967642) (lf 614443) (lf 1117018059967332359)) (node (node (lf 83572884127876) (lf 127557845188696) (lf 83572884127876) (lf 83572884127876)) (lf 1679437) (lf 2007267) (lf 8486529190285791756334)) (node (lf 1368103) (lf 51133264076821) (lf 17114718399) (lf 1135039061318041678)) (node (lf 8781442908838841073806) (lf 2089175) (lf 3424633) (lf 8117459182130410602508))) (node (node (node (lf 11476885643) (lf 127553684439066) (lf 11476885643) (lf 11476885643)) (lf 13624713411) (lf 16175177957) (lf 1026916384095633454)) (node (lf 14563877015) (lf 8707854109071898083468) (lf 16980549861) (lf 963883582035247182)) (node (lf 12416524453) (lf 119311441649815) (lf 3506479) (lf 1135030265761759318)) (node (lf 1532083) (lf 123709622460577) (lf 16912842885) (lf 990879888481943566)))) (node (node (node (node (lf 1335443) (lf 127552879132686) (lf 1335443) (lf 1335443)) (lf 12416508055) (lf 9003074083391570215076) (lf 927853682484691020)) (node (node (lf 1187857) (lf 96768163708966) (lf 1187857) (lf 1187857)) (lf 7896134315035445444742) (lf 16175194343) (lf 138552827805782)) (node (lf 761869) (lf 62128917192783) (lf 66527500640313) (lf 138553499009120)) (node (lf 130303739076749) (lf 1117015867454570648) (lf 3227993) (lf 1144052860461236344))) (node (node (node (lf 1171591) (lf 120956211920916) (lf 1171591) (lf 1171591)) (lf 12416622745) (lf 136905372803303) (lf 1035945571099918422)) (node (node (lf 10403094675) (lf 8117459212916736180292) (lf 10403094675) (lf 10403094675)) (lf 15638077641) (lf 132507192074417) (lf 1008905284255219758)) (node (lf 11476967587) (lf 8265082710607389065360) (lf 1040507) (lf 1135024767532449868)) (node (lf 91277957943849737030778894) (lf 6241820749) (lf 3506539) (lf 7010456379322219577356))) (node (node (node (lf 1384601) (lf 855771900465889306) (lf 1384601) (lf 1384601)) (lf 8523341871) (lf 1941707) (lf 1117024658043895920)) (node (lf 1237015) (lf 51132458639373) (lf 2023635) (lf 8855473078959908634670)) (node (lf 15503515811) (lf 102762974726248130400632852) (lf 3547567) (lf 138553498271828)) (node (lf 7583703087) (lf 53332555800657) (lf 3187075) (lf 127552744914956))) (node (node (node (lf 9887797105876965343236) (lf 11812470832) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 8338874188302428700867) (lf 16980484325) (lf 125356406571108)) (node (lf 12416458905) (lf 100949364581849158054887438) (lf 8523817079) (lf 1026943872423198816)) (node (lf 3154468899) (lf 135804116066455) (lf 3375437) (lf 1144052858179534934)) (node (lf 12550824083) (lf 1876195) (lf 138550143148078) (lf 91268994875406)))) (node (node (node (node (lf 106501) (lf 10738630676) (lf 106501) (lf 106501)) (lf 12819161239) (lf 131407277777063) (lf 1035940073541779532)) (node (node (lf 10805715087) (lf 101166881374256) (lf 10805715087) (lf 10805715087)) (lf 8486466157489704943750) (lf 17114718439) (lf 1144037462198173792)) (node (lf 4228046863) (lf 101553901283135817486237712) (lf 136905775456473) (lf 1117024661466447984)) (node (lf 1062946280693907596) (lf 1810643) (lf 3440993) (lf 124805308432410))) (node (node (node (lf 79791760605869320014184452) (lf 792721505414152214) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 136901614280873) (lf 136905372803241) (lf 1144031962157006934)) (node (node (lf 12013723795) (lf 120959433146436) (lf 12013723795) (lf 12013723795)) (lf 13758980291) (lf 1085498367919587504) (lf 1135019267960963118)) (node (lf 1315073083908046852) (lf 8855446076609772716176) (lf 16980476124) (lf 1135039061183823948)) (node (lf 105015240155303) (lf 139103322218701) (lf 3408241) (lf 990879888347725836))) (node (node (node (lf 1006739467) (lf 96767358402586) (lf 1006739467) (lf 1006739467)) (lf 17114325179) (lf 1958059) (lf 138555109081093)) (node (lf 963853893275631750) (lf 121510062301381) (lf 1108019663920054450) (lf 1135043457217134638)) (node (lf 3288670247) (lf 12618104419557713788998) (lf 3260681) (lf 138553766740052)) (node (lf 797232803100295312) (lf 1585320401323098192) (lf 3383707) (lf 8117243010447808053262))) (node (node (node (lf 918813498284261508) (lf 12751994942) (lf 918813498284261508) (lf 918813498284261508)) (lf 918844288368394372) (lf 16980484269) (lf 123157785968736)) (node (lf 12550627475) (lf 114912858300559) (lf 8523800663) (lf 1080990366486626406)) (node (lf 12550774955) (lf 48934106603593) (lf 3457359) (lf 1135043460572577888)) (node (lf 828761849185206420) (lf 57731139018789) (lf 12080283655) (lf 7969849201842958352398))))) (node (node (node (node (node (lf 1138823) (lf 8117459183229922230286) (lf 1138823) (lf 1138823)) (lf 1098979476296204436) (lf 134705812644037) (lf 136351522529400)) (node (node (lf 3154239499) (lf 13288865862) (lf 3154239499) (lf 3154239499)) (lf 1630279) (lf 7584210991) (lf 1026932876770050124)) (node (lf 6241345557) (lf 13893198023) (lf 2040055) (lf 1008919578711687246)) (node (lf 12550758563) (lf 103972048137830297584074776) (lf 3375445) (lf 9150666050922397696102))) (node (node (node (lf 1351813) (lf 8117450179329202356244) (lf 1351813) (lf 1351813)) (lf 1107989974287270054) (lf 9076870067985174806694) (lf 1008919575289135182)) (node (node (lf 14026940557) (lf 114361021104176) (lf 14026940557) (lf 14026940557)) (lf 13490512069) (lf 16040714415) (lf 1144039661221429348)) (node (lf 123156108083344) (lf 132506252353743) (lf 136904835801273) (lf 963882476215369804)) (node (lf 34637904994343) (lf 1728667) (lf 3391845) (lf 15235416144))) (node (node (node (lf 1187973) (lf 104463671476246) (lf 1187973) (lf 1187973)) (lf 105015911211163) (lf 9150666052579047833768) (lf 1144037459715145824)) (node (node (lf 1220629) (lf 120960238452816) (lf 1220629) (lf 1220629)) (lf 13893197963) (lf 974931) (lf 1135024765519183918)) (node (lf 8412490009117514285188) (lf 1728707) (lf 1720444884832075838) (lf 1135030265224888398)) (node (lf 131404458746023) (lf 15101255887) (lf 3252619) (lf 8117423153333391573004))) (node (node (node (lf 10403045515) (lf 8117504225823265783834) (lf 10403045515) (lf 10403045515)) (lf 466993) (lf 7584194661) (lf 139654889267326)) (node (lf 10268893333) (lf 8117504253868195217548) (lf 16980582645) (lf 963882482523619404)) (node (lf 11879653543) (lf 14564384967) (lf 3490079) (lf 138554572144724)) (node (lf 12550840499) (lf 15101272225) (lf 12081004677) (lf 792721504877281294)))) (node (node (node (node (lf 1204363) (lf 8117540248023215046670) (lf 1204363) (lf 1204363)) (lf 12819308711) (lf 9003074085041039229124) (lf 12483338324)) (node (node (lf 927820697673220230) (lf 14765260892) (lf 927820697673220230) (lf 927820697673220230)) (lf 56630687948871) (lf 8523735119) (lf 16912842836)) (node (lf 172045) (lf 1712209) (lf 2023655) (lf 138552827920470)) (node (lf 95119232770189) (lf 136904298930329) (lf 3359063) (lf 1144052859253276774))) (node (node (node (lf 188423) (lf 8117504222524730900500) (lf 188423) (lf 188423)) (lf 1107989973884518550) (lf 66528037642343) (lf 136347495596039)) (node (node (lf 1543675923) (lf 8117450202418946539582) (lf 1543675923) (lf 1543675923)) (lf 14564270277) (lf 13577312605488510992464) (lf 138554572636272)) (node (lf 123156108083344) (lf 132506252353737) (lf 9187586568371679461560) (lf 138552155996236)) (node (lf 91277957943850287122169894) (lf 53332555767885) (lf 3424615) (lf 8117206980551277395980))) (node (node (node (lf 1253521) (lf 127553416003606) (lf 1253521) (lf 1253521)) (lf 855786745484361882) (lf 109412288176133264657432618) (lf 138553767010404)) (node (node (lf 810731505810817156) (lf 127558113624156) (lf 810731505810817156) (lf 810731505810817156)) (lf 51132727140421) (lf 2007251) (lf 8855464071760653877294)) (node (lf 56628003282983) (lf 48933972254741) (lf 140204243271870) (lf 1135043459364618318)) (node (lf 8781505959783715651726) (lf 2089167) (lf 3449251) (lf 8117504218126684389388))) (node (node (node (lf 13624369291) (lf 11007164452) (lf 13624369291) (lf 13624369291)) (lf 14161584323) (lf 16980517101) (lf 112162267037772)) (node (lf 10805780629) (lf 1695823) (lf 16980549813) (lf 123157382692948)) (node (lf 12416589993) (lf 14430134423) (lf 3522863) (lf 1135033564296691798)) (node (lf 1466531) (lf 1013430876934635680) (lf 1008901983103090734) (lf 10738581518)))) (node (node (node (node (lf 1597587) (lf 84672327663636) (lf 1597587) (lf 1597587)) (lf 16577405079) (lf 108203214782563847118798918) (lf 112159246417996)) (node (node (lf 5435957263) (lf 101166210285606) (lf 5435957263) (lf 5435957263)) (lf 8486430125394151096454) (lf 17114734831) (lf 1026943871886327904)) (node (lf 1812127759) (lf 62127843434513) (lf 13872496543863466164312) (lf 138553767444580)) (node (lf 792728653582860428) (lf 1117012018962432152) (lf 3277145) (lf 124805308317708))) (node (node (node (lf 1237127) (lf 127553281785876) (lf 1237127) (lf 1237127)) (lf 16711622837) (lf 136905372803301) (lf 1080981567373705302)) (node (node (lf 12013707411) (lf 8117504248913009967172) (lf 12013707411) (lf 12013707411)) (lf 15638143177) (lf 132507191877809) (lf 1144016571611463726)) (node (lf 11476983971) (lf 8855378520966094717072) (lf 139104597410012) (lf 1135030265090670668)) (node (lf 97318524510375) (lf 15101305037) (lf 3539307) (lf 84671790792716))) (node (node (node (lf 1646745) (lf 10738679834) (lf 1646745) (lf 1646745)) (lf 1040447) (lf 1941675) (lf 138554572316784)) (node (lf 5838675991) (lf 100344827939109294114947140) (lf 2023603) (lf 9150620984139798331438)) (node (lf 15503581351) (lf 102762974708232082422267924) (lf 3383707) (lf 1035953265466703956)) (node (lf 132503030849709) (lf 1585320401323098192) (lf 3219847) (lf 8117234003248553295886))) (node (node (node (lf 112711552835723) (lf 12349341752) (lf 112711552835723) (lf 112711552835723)) (lf 1613893) (lf 15906676941) (lf 131953476337776)) (node (lf 14563942553) (lf 12322920481182758551566) (lf 8121147495) (lf 1117015864970772576)) (node (lf 3154468875) (lf 9076770979996205891734) (lf 3490125) (lf 1135032465456136288)) (node (lf 101716973625493) (lf 1892579) (lf 1144009971924451374) (lf 8117360104038119899150)))) (node (node (node (node (lf 172037) (lf 8117315071340380995604) (lf 172037) (lf 172037)) (lf 16577454247) (lf 128108608413863) (lf 138552156397644)) (node (node (lf 11879456911) (lf 8117423173124600873008) (lf 11879456911) (lf 11879456911)) (lf 5973286983) (lf 16040911055) (lf 1035953270164340836)) (node (lf 157234323734550) (lf 101553901350691461164236816) (lf 136905775456441) (lf 138554572750960)) (node (lf 1062944631225090188) (lf 1810635) (lf 3473761) (lf 1859744))) (node (node (node (lf 1187975) (lf 828750302433181718) (lf 1187975) (lf 1187975)) (lf 136901614280857) (lf 9150666052579048063176) (lf 1026943869269082208)) (node (node (lf 14161207443) (lf 8117504250012521594950) (lf 14161207443) (lf 14161207443)) (lf 1679563) (lf 1085498367919390896) (lf 927837186387722286)) (node (lf 99517413499043) (lf 5839167571) (lf 139104597410012) (lf 1135043459230400588)) (node (lf 105015240155279) (lf 138553499295948) (lf 3457393) (lf 10738565132))) (node (node (node (lf 9597722763) (lf 8117423161029972967450) (lf 9597722763) (lf 9597722763)) (lf 140200551866543) (lf 1859787) (lf 138555109187704)) (node (lf 1253401) (lf 121510062301325) (lf 2007157) (lf 1144052855495180334)) (node (lf 3825541159) (lf 12618104419557713788950) (lf 3195149) (lf 1080990361923141716)) (node (lf 1080961229026328744) (lf 15101305049) (lf 3441023) (lf 82472901722126))) (node (node (node (lf 918828891447050372) (lf 936856485370658884) (lf 918828891447050372) (lf 918828891447050372)) (lf 8412634141899923931268) (lf 15906480301) (lf 125356809224292)) (node (lf 12550627467) (lf 14027448519) (lf 7986798679) (lf 138554572701808)) (node (lf 11611234443) (lf 66526426882133) (lf 3490127) (lf 1144052858850623584)) (node (lf 1098979476296319140) (lf 107598678076773038304280644) (lf 117659824873558) (lf 8117423154432903200782))))) (node (node (node (node (node (lf 1204359) (lf 108861181181966) (lf 1204359) (lf 1204359)) (lf 12819308723) (lf 134705812644005) (lf 136351522422791)) (node (node (lf 5301985295) (lf 990906277968969808) (lf 5301985295) (lf 5301985295)) (lf 56630687899719) (lf 8523735143) (lf 1026933976281677902)) (node (lf 221197) (lf 13893165199) (lf 17114783975) (lf 138552291049550)) (node (lf 12550758539) (lf 103972048137830297449857048) (lf 3424597) (lf 1135039062928654438))) (node (node (node (lf 1613957) (lf 107762072190996) (lf 1613957) (lf 1613957)) (lf 1107989974287270038) (lf 1908841) (lf 138552290631758)) (node (node (lf 11879587985) (lf 118759067680816) (lf 11879587985) (lf 11879587985)) (lf 14564270279) (lf 9372026984762097385646) (lf 1080990365949755494)) (node (lf 15033704600) (lf 132505178595473) (lf 1121531563521933528) (lf 1026932871938080844)) (node (lf 26941189316623) (lf 1663131) (lf 3457381) (lf 15235481688))) (node (node (node (lf 1253509) (lf 8117504223624242528278) (lf 1253509) (lf 1253509)) (lf 104466155454634) (lf 9150666052578913616040) (lf 1080989263955099748)) (node (node (lf 10182981044251920580612) (lf 8560280160873489334360) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1663171) (lf 111830139851395718072385586) (lf 8855446057362144362542)) (node (lf 8412526037914533249156) (lf 1728659) (lf 14093884496544902529086) (lf 1135032464248176718)) (node (lf 131404458745999) (lf 17114603727) (lf 3375481) (lf 8117450174931155845132))) (node (node (node (lf 11476787339) (lf 114359544709146) (lf 11476787339) (lf 11476787339)) (lf 4765294659) (lf 7584194637) (lf 918829993038544942)) (node (lf 10805780631) (lf 8707800064226900869260) (lf 16712114405) (lf 1008918478797406284)) (node (lf 15637749927) (lf 16577667287) (lf 3195173) (lf 138555109081172)) (node (lf 12148170915) (lf 15101206689) (lf 123156846125152) (lf 828750301896310798)))) (node (node (node (node (lf 1335435) (lf 118756785979406) (lf 1335435) (lf 1335435)) (lf 12819308695) (lf 9003074085041039229092) (lf 16912957575)) (node (node (lf 927837190414786694) (lf 15570567272) (lf 927837190414786694) (lf 927837190414786694)) (lf 127008023060679) (lf 8523735087) (lf 1008923975818674262)) (node (lf 6241296397) (lf 53331750412365) (lf 2023639) (lf 1035951072080609376)) (node (lf 97318390243469) (lf 1117015867454570696) (lf 3424599) (lf 1135043461646319728))) (node (node (node (lf 319495) (lf 114359142055956) (lf 319495) (lf 319495)) (lf 1515577) (lf 66528037642341) (lf 16912523348)) (node (node (lf 3422724115) (lf 8117459209618201296958) (lf 3422724115) (lf 3422724115)) (lf 15638012101) (lf 13577312605488510992432) (lf 138555109507192)) (node (lf 2617548835) (lf 132506252353681) (lf 1121531562716496056) (lf 1144026463994544204)) (node (lf 91277957880799342247591950) (lf 6510321749) (lf 3457383) (lf 720657313635139596))) (node (node (node (lf 1384593) (lf 792721505682587674) (lf 1384593) (lf 1384593)) (lf 1564735) (lf 1958125) (lf 138553901244518)) (node (lf 98966046916740) (lf 44535388872717) (lf 2007219) (lf 9150611976940543574062)) (node (lf 56628003266595) (lf 51132995510293) (lf 3162371) (lf 1144052857642664014)) (node (lf 8781505959233624260750) (lf 139653010866382) (lf 3473785) (lf 114358605185036))) (node (node (node (lf 7453250302387237781643) (lf 936845490254381104) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 13624729795) (lf 16175177933) (lf 12081004628)) (node (lf 12416393365) (lf 44535523106831) (lf 16443547829) (lf 16912908372)) (node (lf 15637881001) (lf 118211661586583) (lf 3350935) (lf 1135039061854912598)) (node (lf 1466515) (lf 827491) (lf 1035923580867362862) (lf 90169483231246)))) (node (node (node (node (lf 1597603) (lf 855771900063236116) (lf 1597603) (lf 1597603)) (lf 12819259543) (lf 108203214782563847118798886) (lf 963882479503720524)) (node (node (lf 5436219409) (lf 8117423167627042734118) (lf 5436219409) (lf 5436219409)) (lf 8486466154191170060422) (lf 16175194319) (lf 1117015864433901664)) (node (lf 4228079639) (lf 62128917192781) (lf 13872496543863466164280) (lf 1080990366889279590)) (node (lf 1062946280693907620) (lf 9150593986187843141784) (lf 3342681) (lf 15234875406))) (node (node (node (lf 1368199) (lf 720660612841160726) (lf 1368199) (lf 1368199)) (lf 16711622825) (lf 136904835899593) (lf 138552827486294)) (node (node (lf 14161191059) (lf 114362363281476) (lf 14161191059) (lf 14161191059)) (lf 5302231115) (lf 132507057660081) (lf 7600977388355065577518)) (node (lf 8338730055520019054755) (lf 8855446076609906966672) (lf 16980541676) (lf 1135033563625603148)) (node (lf 105015240155307) (lf 16980386013) (lf 3285391) (lf 855771899526365196))) (node (node (node (lf 1646761) (lf 8117315074638915878938) (lf 1646761) (lf 1646761)) (lf 8523341871) (lf 1958115) (lf 138554572333168)) (node (lf 5838659603) (lf 114912724082829) (lf 1859795) (lf 1135033561612337198)) (node (lf 8486285992611741450374) (lf 1761367) (lf 3178761) (lf 1080989262411497556)) (node (lf 132503030833321) (lf 193520556802136) (lf 3416479) (lf 81373390077966))) (node (node (node (lf 112711552868493) (lf 972881983854805054) (lf 112711552868493) (lf 112711552868493)) (lf 55531042086981) (lf 15906676909) (lf 16912908460)) (node (lf 14564139161) (lf 12322920481182758518798) (lf 8121147479) (lf 138553498959968)) (node (lf 11745468587) (lf 1777753) (lf 3359055) (lf 8855473106447699329120)) (node (lf 134702591025301) (lf 1859779) (lf 12483723397) (lf 96766553096206)))) (node (node (node (node (lf 565253) (lf 8117360107336654782484) (lf 565253) (lf 565253)) (lf 16577454231) (lf 9076870068535266394310) (lf 138552156414028)) (node (node (lf 14026940559) (lf 104465416306736) (lf 14026940559) (lf 14026940559)) (lf 5436416069) (lf 16040911023) (lf 1080989266438127716)) (node (lf 157234323734542) (lf 132505178595533) (lf 136905775325369) (lf 138555109621880)) (node (lf 1062946280693858444) (lf 1810587) (lf 3490145) (lf 15235268670))) (node (node (node (lf 1253511) (lf 855771900197453846) (lf 1253511) (lf 1253511)) (lf 1116994424494424216) (lf 9150666052579048063144) (lf 1026943869403299936)) (node (node (lf 12013756563) (lf 120959567364166) (lf 12013756563) (lf 12013756563)) (lf 13758980235) (lf 1085498367650955440) (lf 8412643134799017001006)) (node (lf 99517413531813) (lf 1761491) (lf 1720444884832141422) (lf 1144052857508446284)) (node (lf 131404458762415) (lf 1843415) (lf 3482023) (lf 8117315066942334484492))) (node (node (node (lf 10403029131) (lf 104463939911706) (lf 10403029131) (lf 10403029131)) (lf 17114325167) (lf 1859755) (lf 138555109081095)) (node (lf 1677910037) (lf 130306155323533) (lf 8121131109) (lf 123157786034272)) (node (lf 3825606697) (lf 12618104419007622332438) (lf 3277077) (lf 1117019159478976596)) (node (lf 1080961229026328720) (lf 15101305041) (lf 3473791) (lf 720660612304289806))) (node (node (node (lf 918828891648401540) (lf 990899680899203140) (lf 918828891648401540) (lf 918828891648401540)) (lf 1026930679425286276) (lf 1957999) (lf 16912957612)) (node (lf 102264984453258) (lf 16040730831) (lf 17114800375) (lf 139654889635966)) (node (lf 11745452195) (lf 66526963769431) (lf 3211601) (lf 1135033565236215908)) (node (lf 1098979476296319124) (lf 107598678076773038304280612) (lf 125356406251620) (lf 104463134605326))))))
set_option maxRecDepth 524288 in
private def p14269 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7fa2e9c4790a6916a6032808c8b1709e41a8858b0b51173604f808e8b9711e429b436586ca0e5a0a4c169029116fe27083810a2916f613b82788b6f0d644264297813a023a041c083000100ee13482968003000401d45b586fa14520d1c491034501a6019806888930fc422445ab8afe24fa03cc02100f1105e01088ec881b0fcc206441589fa24921a1c53306850ff61f88416847314cc11c427987de0ff2039c3f10829007e00f82788037006c03940c7803a031a2a1c5330a8516962eb85a48b43176c2d5458d8bb616322b1c5db0ac515c62db85708b0716dc2c1458b8b42162a2bac5a10ae915962d085648b6316fc2d845978b7e16f22c3c5cd0b9515be2e685868aaf15bc2cb40018ba60002226c5b5089900ee2ab803a872714cc1c943ff87de0ffa200c3ef0801100e1f78402926b00cc49a45c587ee1712494c033125117661fa85d884e300e4138494382ee250a14ac0390529241e246890684df00e413740c9804603220abc03702ad0a5e01c8296853700e414d429380720a4a14cc03905310516012814480fb008403e407b804201ea09bc3f9026d09ce1fb8272819f008c06740cb8046032a048c033012110961fa842491c7008c47140db806a036a047c033011d022e019808a811b00cc046407f804201fa066c0230199034601180d0881f0fcc207442387ea108a210c3f50841107e1fa841e828700940a14149804a052213ec02704f909ee013827a8503009c140427f804e09fa141c027050510461f9841088270fcc20948d380662582004c0250011175623585d4833311c40cc454f804e234a1a1c257047100062a7800080d3022c033806908c50d0622f8187030a136c1a083430031105e243841692c3027c17d893492bf132c2688526926b01a40464547806600dc0e5453189ce10d4293448b8a06125c1fa8433126908e624584f90a8d051e11c8146881b139c353840c8a5f14bc264853092bb08b41f6495b81ea04b22e2c2a7055a09ca116c38b0b890366282857f045a089449f80d9028f08dc02c4009808200240a34861904a218408087c692b3125c19384bc92af23442d1495387ea254a4aac4ff1259244e27f891292a710cc28085d892a3206c3de810110a9253e12d892c8af716fc2bd4199804200940ea81770331252e274894a929b116c25e494b804600944a5463d8c7a008c01286091297078c11a8200929312640c08259039d24b624a854c8c7b13a430445d9892610822eac3f30ba916b62d685cd0af1175627384350819169e2ec85db125915662df85a6827700ec2ac813a8b8b0e3402c45c3865e01622bfc035006e08b2263c5cd0b86131a224c4fd06b6112420a455d8afe17542ae459384ea0d422b3c63d0c7e01622acc5670ab116062c985c50b01251e11480d30239251607b8058928707544a0c499039909c619f8271052524fe1168225017203a406d493d924e0ea42318347068a05f40bc8018927702a409580550671244e25189128a0f141c24d854c8b1f17342c7457d8b4215f249cc0f702da24de05580588b5f16fc2d749358522107a499c90908c524c6093879c925f0ee429d492d8b320f622bbc5db0aed10661f88418925713e4243853e92530274046492788ba135c1d44925851a1052491c31f061524860bd81eb0495243618684270971233e21f824b119e07c40f9890c8ab7156c01d443f88c206140c3843e8a8b123c2998544923f1074221491d88de12e248dc4810a7d16c62d8844c92330604231454584aa151248bc5330a8924560c380fd0495167e0288055024915461488128872712342a2438f892e23e2162c5510b3d077e1c78055072507760ef804f03b90b0616282c10031150629984f9090e1502489c25d0a99244612f854c921b0b24486490f80da03ec486c2c70031242e2c885dc92130fdc1fc8018920f13ec29f49058776240e23c853a8b7323442dc490188fa23e22b6c5330a81154e2a9856c8b2317342d64419851a1062224c5af0b7e164217ac0a303c1068e224844b0962068c17a453f8a6614fa2b4c5bf0ad1156e2db855a844f07bc26d80bd044d0a561348294840b00940b18131028d07ee0fd84cf040923fe053812c816b02dc05a84da830707941234079893201fc03c846f00c6060c23148fd83c6089a1b3c02309d20342094c50d02510d861b0836709b523ee01180ef00b10c1601b817702f2055a137c30504de0a4a47cc17b08c5032605980c891ef0e9c23148f582ee11f4479c2bd08c523c6079812291df223c255888891db23a403d847d032d23ae050812291d3008403c45678baa159a473c0f30255239623984eb0a6d238e05880ce91c301341c845b38aea11342a885b2866f23741ea43318662014419b48df861e0f6246ac14103311e1e0f282028f0b143c26d4717857a0ea2353c2ad0a4d15562aa87850f0e139435388d50a791bee0f584da8d4f1c5c37d86a691bb23442cc46fb82f61bec0f288db873e092a3c4c1eb048d15563c487170aaa093c12b86d311b307ac0c082468aab1e1c3c484f30a66150c37d84ed0aaa235623d86a68aab17642aa85990f0e14f41d588d491af0abc22248d58eba0e041eb48d384d20a94273827e91a3176c2ec48cf87521364125443f87520d141a3801882530fd424f81550849049e093804d025110f621e8057087d) (q (ReplayFast.packedGroup 6 0x16860088015068a03fc1d44595814205f602f88e880eb13f41be85a080df01d40be806e889311f447482e486e30a34215844881b70dc406d43858ab616541c241ef88d6103a061c1ef0185030606089ce88eb11d4207418d831a118a183c307138d27fe1f08126833f0c0404f808c832b065422a819e93fb0034474436f86de0e0a4fdc2af04fd27e607b8525056a0e524fbc0a100f527d605088e8931f078c4c7426984d20a9413d421f886a11ac25d4217842e087c26d409980ba026403d40b18162036a4f9c211040e136a470c16f047d0da605988e08007000c002805886cf0d9c06540b5816a032a1b3c36701690186030806308c50c6e1b4831a93b30ac407583690721153e238854e863703ac4d042fb813223a202dc0210142016200dc29f012a0b3c02d801b0635070617d830308c506e60dc81c108c5247e0298055083a1112203c3e102490816203820486db03ac1b480da817b0db405e80da91c303c4065481380a223820fbc1f70809201e0cb819d014601ea3aac42d0ea9200e012802103391fe606581fe82e703940b947ef8496098209dc3f307ee1fba097c12f02751fce07782148fdf0b841404777800a00f403d475f8b16032a3acc9c70395192e027804d047d16e623285b88c5b24c4265847b13b1181e3ac84290ebd180605980ce8bf70aac289458b801a01ea2b8c46904ee162a2a7c1d90979144e1f983f704fd101607780d086d70fcc1fb8227855a09fa110c20d0a5108660ea84ba84270fcc1fa805500a611020fcc48109e615b2018c4ef0eed00be01687dd005e1fcc01888070432084c3fc822109d213bc113880f06d60aa4152881303f2200a1b5c4ef09d200bc3f98031100e0dcc4018601102607e628985710c5a1fbc1a681f90fad089e075836b054e0e52110c02f0fe608640188807044e203c075836b054e0e542a784e70a42200c10282211025089e47187d70062201c2fd834d10060a9410c8031100e153c1b98405044e204a300c167123d15c628983fb0c950dce134827e86df15c42ca4227805e1fcc10987f90a26181a110c7ef07f6180210cc7ed01ce00bc3f98031100e1e5c10d82210432084c11380db06de0dcc26d4247814623a20c2c1f1030a091a4f8c47d0339275626f89d491bb0e0427988dd07ad27be25b84b508c527b6272899c93d7124c21984b8932f09542a144c188da265a25fc4c1089e12fa20ac46f065212e21f8c3f1082910fe24a899e849b13641cd83a5087e09324f4c9090df5279e27285ca8b43120c1f8842d0b41279609e85ba93c70e9446749e18a0a1bea4efc42f0a2927760b481da8b93172428a49db83d202d410146a785060abc35349d9876e14d24ebc509139916e624084f3085e16e42b644af895e177a2ddc1e50f0e07f407780ca8b4b16942dd45178a2e17724eac42f04f117262d285c887ff15641ff49d3885209e2257c597095d261e282823511f9237646e853e8eef11dc4c345b98b7212b22aac5550eed0d8e05d80eb01b60d8c10b82ea817702ec05e82ea93a302a41f5812485d7148428d84da82eb017404c88e900f6271c04582b9094a05d2063c09b024502b605680c685cb0bac22982e4934703b4065498d88d6110a02bc05700a60e42151c053134506c61548298835b113c22c82e882eb11f44c641738162032a000c2a3095606b40d8817302ea025400044218a1a127c0aa842085bf13b429e422b85ae0b7c23142238456135411149cf817e136a4e6c1e309b5085605980ca8417085410584da9397017c03d49c984d209ea4e3c05d013202324e2c16b0289270e28282249383029c47345178b0e145a01dc2a5007526f62c385dc937709fc17149ad837a02740ed467593760e7c4d6867502f626f44ce478583d61e124dfc0f101a126f6267824a93770e7c35689610df9264e0f58992937309541c949b783e6092a4dac26510e926ce050807e9363026c04749af822a1fa24d6c4ed03ca14dc22a824a935713ec2b649a984b21b624d3c1eb04b609224d2c37907ad154e2348552934701340f0499384b20604126454389e6150a2aec5051325006e2ae801a934302e406d45d7846a175a250c4a1133f142412d854c933b11ec29b499389d2264a4cdc04d019503160f280c5045e07fa1ffc13907fd0a4624e850b0522107a4ccc2570a85175e0f185d6932f13b429b49958a1224462518910932708d4295499182ee066a0e6c1770399263e27784da931b05dc231455384ee100a0a0c14104050b061608462889b021c15b81b30aa611322edc4ef0bb5262e1a0824a93130df41a849878282103a4c2c4750289260e0278053024924ce07e80fb048a24ca4c0c0f507320144095497f858a17424bec04d067525ee0f281fe92cf0cf44b34979828211dc209497789f60de44bac54311ba0f5a4b9c1e509b525c6033809092df05ec0c1496d80c223a24b5c0f300b109b6136827a92d30dfc1eb4589824e21ea2c2c27708d2138c19e83510b1216142ac858d04f20d6c2e9c427050a107a149c26905250eee1dd85d292cf0df41ad496588e613ac29a4885861e09dc45b45a1882a14542d085c6886f222c44283591081103621b840c92c7137c215851692c307940bd824a927f03bc066492580ca0242476c88f1116144c43a484d885616f623485bc8bb705040fe45d789d2) (ReplayFast.packedGroup 6 0x172627985c8881b09544ba43378cd20c5c19b421f88d610d410f8531081a12e449c852882b313ec48d412f82b204ba29ac4e50a690d364538821069a2282388c88111160d3440d40c981da0322208c4270821061e03e84af030e092a374c31f092e24721eac37f07aa243428a45e988de1ba22dec3f30bd1154e1298a1889c7138c2a9448589c616f20a9c1ed02a5000624280008daf109c215841f0f191b060278446882b11bc25d42e58d8a1b5c14686c085770ac419941ad86520ba417281ad057627ec20a46e9865212f2239c3b30dd106ee0dd870a882711cc20946f98692209a16ac2b705a915f62418313095915ae2be856a843311c424c82188b73125c18542c1892e0b020fcc1f90bba161c2dc83d309bd1bce276853889bf137c4ef46e7891a2372363c48f0d8d1b7e0bb81ca8d93041c3de46c7891a1b02359c329097d1a6e0bd81da8b670ae42d9468f924a0e7c4084683849e0eac38b867b81f2273a2e4c4e10e210d4e249835289b313641d44013802603fa1f8c42f0b920fc2338c4e1109919a6279891a8bd30fd421e87aa8bcf017c4fb45b3892e0c7c2d982a505c50cfe19f878480d701ac07f45d3885616d222fc48d0a7d0bee21582fa833711c40cd435389ee0df419e858f0b0e0d6c2e985b4818b026c046407586a623942f483530bce03140bd807508f607ac12588070272236422f84e10dce1be435986f309e626644ab85528bd3117c36345e78dbe117e062899d06a701d409383bd06a61cd2031c07d095e018c1d4435387662232062c67b00ea138446c869908be1a0c2f385e90cd21a3c1d98671067a0df427b84ed0d921a6c24782530ada17742b7858706a603144e246c983d624544d3850913d1117e33881eb0d920fe422f8a3d04951b2619f850f0d911bc6012802304051b2627689cc8a2f20cc464834d117501d603a85170de20df4093851103be222a2d9c31f147e16ca28bc8f300ea049c28881df14861daa03ac7050dee1b2403a833f0a1e258c12a84e10ef2145c3ba4711885e0fc41a485148d931bdc03a82bd08de1c4c38882550f3e03e427983c90e8a273c364479f92c21a62388c71104b209543cf407580ea240c47986f8920701d43be471189322462387c49913a11c2e0b281da80eb01d436347058772240a363c5110796077c0938a430de101d6479807504b61c4a03ac92f0d8e0f2c1e6850713aa1c2c38280750e1d1b1e4ca87110d8e096c128858894870df444548f5894623d2497c46f125e14441e581df0ed629061be88fd824e222a479c4ed0b9516ce237831f11e51676069822f11f9151e0fe81f704050f6e2a383da855b0ab414142d58b660b522a3c5970b3912c60e984850961104e0138025082507260c0849903aa151c0cc82591326072407e80fb02a2242448789d08683143c1a04a3f80ba0c2a51ec4cb07e616ea51dc36f09b5261e0b989868a5b141427482350a5927a607d83a513d128e613b82d48a03140420f4a378262055a4c8c17b132128d618882d49467030407f4a31867e136a2dac4e10b69271627089c493130cf44c44a2f894a0b0c2314a2d84ee0fc2515c50d02aa08a250fc421143e04a22dac4f70b69278e02a8053088d084610881f68b4b120c217846504ee0c441f885a5095905e60f3817913c506560128021032928a6008801501fd23ce15c82e8828313bc0a0481788de23ca285c50b0bb11ede429881702021eda42cc9011395207e217878a8f83207c42c81010f810a8e15187f8944f018403d4807900e017c0ce4a25889e116417148d984b22362511c0511443015409149c589ee0df428c4929814a05f23fcc0a702451e1e0e48929039d01d62708074895f017c03e43ff885e137c23284af03f207442ef83ff032d16ee0f285bb01661e1c4e281fe8b7707942dd814500a605ac3fc4a1f82de0aa42234a1d88e212f209bc1e3027a04da50dc181030528660e984ae80cf24940488067049505fe15e846f126504de0bf8151026d285e2108129055209be138826f0751054e0a9813692030af448049e3827a04da28bc4af09e6099428b49d988e205ec0cb4517885e145c0fc44af890211940fc842f095d27564cf845b13211e260bd878893a305dc2388462871f11c4161838e939f123c04389cf0ad9170e19685c28eab10bc3aa444d892211324c7c39b13c5258e1f9898e8b430b1c2d042bf81da2742072c4f512c501be15f806e8163039405843fd87c627621f8c46513a90dce24483f085f713e41fe405d80ba0bea017c0ed042900ae015802e854b0a941b9497989de25e2149c2a505250a5615282949323096c3c4436f83d20dba376c1d513211a263768688942b096c4aa46ed8ea61bb44cec4ed1339112e284854c85f3021c24882570ada177c2b4857b0366112c17c494582da25120fbc0ef03ed007e1e9801e88eb09ec23a827e9427029403f41f783ee02d2207c4e7081d16a604f83010b512846252830a941f028c0be4a0d814a0b744e5426b801609fa036c26b04f501ae036806b08c50dbe0f38018853f125c15c846f08c5007e14f8349059a0dbc00f4a0b813a01a216ac2b705a9282627283ba940f1334269852a940b03b4091444988920b8a4e7c9cf023d274e23289d29407026c2d44a0181ce02f44d083a8939f15942f040b781da032c10a80b70751))) (q (ReplayFast.packedGroup 6 0x4841df8074827b0004057812100ea0b042ef8559092613242ee835303921b4409e8485084e0efc2648001024217741a982c109da04a40d941c989da132c1df89010d2504f616084ed0252236435d413986fa0cf41b841298392258407c896f049e17842b285dd0b0e177c2d780010da2133c264812901ca0bec117814b128d04a6265838f000204844b080f912de093c2ef855909e61b4427681291202124c4e78748825311c40bd880312c225bc094813909c6187c09e87368393177400080af024201d436884ed099207e421586a906a607220fcc5dd0b0e07e213cc4ed0da2000409080af00ea09e40bf84cd05f2094c14442f9800202bc09083c100e90a2613c85df0ab20a2417c8a2d0e96021c356868f12c10be62a9873a851313cc2a983150e9509e62ee85870db210bc2da827882ff0004057812100ea13cc36884ed099a0a2417c871d07660f0439d874b077e1c5412a845f0ede03e42ee817f139e26a217cc001015e048403a84f305820be429f84ed11b20f0436342f98bba161c2ef85af0ab2000409084f30da2137426784c905f210ac07282fb0a2a08bc0a58349045210040b9813903f50be62ee84cd000202bc090807507820ecc2c782c109e613b42648255077e0be40bf896704b20d4c39b874905ca0c5633d871485f3000427984ed099a1ccc3a1871511b203e44e786c4858313b400080af024201d427986d109920f041df87070e1a123422f837d067a0dc42ee83530e310a262e4866884f30efc36241f98b6a07261df869282ff00041be833d0a3105e623e82e28243048413c413d892604f2090c4ed015e1d4c00086d10346177c2ee85e10b5e161c2b288d90d86154c3b281210ec2124c34684ed0c6218bc266896f12c211c40bf813c824313b400086d111b21b0c2a9876504aa18c431784cf0996132417d80e5029608bc11480d30d1a25840bd847102f203e405c82c10242021c3a040af815e13b40e480010da213cc17c86c304ae07e43b2828907a21334265858907621a34396838f0d061d0217cc28907a216720e4c28907a2167414480af09da07244b0868c839313b400080af0d86095c2a285e1058a25a43a884f301f2273c0e442d589e619a44de84de851302bc13cc4ed0e1107261e487408367108436240af800213cc1c080ae8347265c000412f87c20ea2094c471100e2582000c4e909da1c7c00081290f2613244a7412989d213b409786db04a61b4427484ed039204bc094800103461dc436d81b30b4623442a241b38e7a11a436d848f0a661d9c1f78485084e0f243a682b7089a16c40a585df0a1608e43c541a389d213b436881c90e7a11a43b38277025e1b6c24781290a660fbc26e84fb1332177c2ee85b10ade0adc3a681a3075a06ca0e4c4e909da1c7c3b3800109de132c23781c9071e16cc1e083c907561dec4bb8770839313a4276874d09d213b438f80010996072427c878b0926240435741c989da13a409786db0e3e273c07c89610d5d06ce19e837906a1068e1e0877a825f13b4274871f09da13a400081c90d5d04a60b884ed09d21974330800109961c7c12a86af08e20e3c4b7896103921d3407c86db139e13e43c58493102e04f2000c4e909da1d9c27684e900021dec3c1875b02521d3418983af0b4e26e2094c4ed09d200043bd875b07921dc427d8379015f0ebc20640018eb61e0c3cf84810da2119427484ed09ba133432d865f05aa0eac2e0878b077e1dc427d8907067a177c2ee85590af6163c1d9873d057a1c5c000835f06b603541bd834904f2100c21384210db60be4043812f062a0bda000c0f909d213b41d582ed050a000413a834902521b6c49280870d5e11f417183e3101d00061448285120e17842b285dd0b1e15bc2ef85970af615a42ac84dd0da20fbc27d8533067a131c27484ed0cbe196c2408465099209e42138431083e108c2ba849f02960d541ae86db015e037c12b80870002068c0d945c1885224ac2ef85af06e60efc3b842d58eb61e0c3cf86d109d213b41df8771120e177c2d782d50eea1e2a16ac75b0f061e7c27484ed0da20b5439e83bf0ee20cf426683b50e2e1eac14282ed025217023d5c75b120e17742c784fb09d213bc267835f01a61eac50f8a2a8f5713a427682ed0b831b6c043868e8aeb13ec20f8423093e052c36d82f904ae021c1ac812085ab1204232853307de09dc18882b7146a0b542b9857511a215dc2e0892b05e2068c3c5828502521b6a3cfc3c109d213b43a6478389d213b43c747818902245a3bac42906e51d6e27684e90ece1e3c3ad83c3079a1dec3a6831307961dc40ef8379118624ec445475b89d213b43c9475781f21c5a09ec2451266201c09e890e8e8f0f84467417f876a05fc38b4715876a1c5a368c4ef09da1c543c184e90f021d6c3ab80750702132448886d1079a1d1c04383cb03be203c3b1c9b111151d760bf83bc8e2b13bc27484ed0f021d6c3ab80750e2a1b4424783af11b91c5627784ed0eae1c542cec25904aa162228cc4dd0992163c2c3835d0b3a14623abc4ed09de1c5427784ed07861e0c27487810eae2364368475784aa13cc1e08747139e03e44b086a28b93177c2ee85590b0e17223aac7570ec610ac3ae46078eaa181a3b5c42d08521e023a2c05500a61104297421f89ce087a39ac435097d087e24a84ff043d) (q (ReplayFast.packedGroup 6 0x1ff2025c46b086a103a010c3190041012623082e6808f254c219850504422552022c00113ad008601080450092011c0f081950bc9011e023846d0632012c401817b0bed012e18c85e4808f0c64304402788da139429b4023892608ba010c021129617941798022804b11b429a40238c7a0086010831905e61792010c0230042009430e85eb02ee27c2011c2d500462364306402380460ecc0cc4023808e012c1db839900461814072833d004e17fc13b88b88047011c02583b707320114011802703c604a4473871083330cf40118021004e06643248277104a04343e3419983321ea40f1800106e1066619e85e502ee0664316847b145e17fc30185a50bf10b5619b865d0c5e0df4317865d09c217ac1af84f3004a009c0cc86550cd20b542ee864d0b0e11dc2088514866f0d7c32e862f053e03941d683370caa06642f5437d86fa0efc31b4385932607ac2a881550a1a16aa1c1c7ed1082045442a437b90a626bc41f4375872221c21b8c0470046009c025851706c20e521afc99511b218421aec50f0002078c518433d89d6104a18cc00103c61bc2179c17708f6200a14ac2550d6904f64df80010169031e15083190b020e0a01dc03b018e1e7209dc16f11f5031e3d0879705e6031a096c03d025900ee3d0845d09ae00ec09e829502760ea214ac79b020e1e5209ec2950f4204f4289805100aa101a14ac2950f410bce02a8512852b02845108512827b0bcc289408181ce268201dc7a10bf61e841fa879d01020a5401d83c5024d0206040812707c2144c02182f3027a02e43cc408188ba115c040830b09a2135c069851306d6167c1ba833d0f461e9417787a706b21d0a1adc05501950d5600689a2827b0fe41fb802102790d4e215842903a1014e029812286a3026c502433d87e60fdc26583bb05010cce1ac83848007000c474431581e61fe217dc3f307ea0144027844085f3028450242f782d20512179c45d07e611441fb82ab05d20a02176c52b056a1102172c2b106710b0622a845b09750ae642a81090f790a9615885c307310a7e03a81708523074c44f428f887210ec02c4289808600fc1c84285892e00e401982b9124509e644182ef110d08be219850083db07b426d42259212000426d834513ca006210cc257139d07e603d807f08e201820e8c1d10e721c143c741d18e3607441e88127076219d444641d182e207441db878e83a31e3c35581c988f614ea0d9c4fd036506d6000845d059228ea0b8c1710d2d06ce24484188347033c30089b682e305c437a414192c207940a087f30bb505c64ce877a827b017c00c4129800200940118200824300042a3408788ce12c2000c129010e000409e84e906ae077c52040af875e2692043c0af000204f4090813d015e000427484ed07a20e040d181b503be05c436283cd04a21d0c43b8087136206ca0dac3cb015d06ce3fd89810fd106be24a891c834702bc12f81a305da000409e838107a202bc27484ed0796077c36280870ec6203c4c087ec834702bc27683cd07961d0a09ec129027905c64ca80ae827b00042768753015e13a41e683cb0e82077c3a8837f1116265409e86c282530f0c057c129015e13b43b4413988e21bb2094c00102e2039403a813909da1b44057879108ca04a41d781a30ee60f243a7857d06260f6a0d1c3af0b6a25fc4d2417183461b442768139015e1e442328129000213741df83c10ee61d3c1be84f70b6a120c1f885cf04ea165c256830d02e211f435841a38da213b409c80af0f2204a400084dd0e7e068c2d2807507821d3a09cc4ed015e000426e86d1025204e439f81a300ea12142ac85cf0b6a0efc3b941a3890a15642e78381075a16fc2628570827304e405784ed0d6205ec390413989960a7c09480af000213b426e84cd102e11fc2498499027201d4072874f0f1a1b7427a80870a2a171c2e88563058a09441eb811f07561d5a09cc0af00021b4427683bf0e9e1e3409c877282ff11bc1948171857a0ed41714129800202bc2768769036601d41d78001015e13b43b481b301ca1b44217879108561e342498427099204a43a782910dd21dcc0fc873e8253000405784ed0ed206cc072807509de1324368817f054a0a142178791084e10ac3c685d9092604a41478171097211bc442873e82e302bc27684cb02e2068c25d4171861a0bb40a581d101560ccc40b8171036a1b74248808705ee15ac0d74129850a132424980af09da1da400086d109ba1dcc27b833d06b608642c7858d0252166c2e3846f07a906ce0e481b284330df40fcc4f70b09072605784ed00021b44217879106521cfc192874f0ed211a418684270d6208640e483b31471072627680af0dba124415b84c900021b440bf82850ae615dc04382f283671b44000842b085e109c05784ed0f221e3424984b9034711c4358417f885610bc3c8878d09261b5a09ec0871362203a094c4ed0e0602bc276873f0936267a090c3c300e903961c08074815f0004057812100ea1b4427680e50252068c46c827882531c7416a837d077e1c32072c1a3058205fc00080af024201d427986d109da137426784c90bbe17742ac85af0ade161c09e81b3039207e4215848701ca01cc17d822f02960894094825907820b920fcc7370eda11bc19483b5057a0df419e859305c5072613b867113121db20d9c001015e) (ReplayFast.packedGroup 6 0x3dc00c85c507210c0605d830107ef049c05d836d873e0a62180c813139502ee1e180bb0952204c172830107fa0ac40e1838283c32154081881a817726540ef80570952204c0f0895b079a023c1c180bb06d9073e0e7885487e3202c4338115109102160428868837b06f414b43ef936a21ca1edc1130f710f6642a8841022e21ea1ebc7c30fa612ac3e743d5904220d4255882e811b02341c143c9918a22a425588cc81770eb43ce80ba835711641d44129909e1f9408a883a81cb04a407281ab11390eee41687cd020221921d6c8ef10e5012622a804886d70dac1ca439983ca061a1cac45108ba0b8a0f3c1cd03ce07ea0d5c1ab11210e4e0f181cc870f0264167438580a201341ca4129825203920c5c18b0322118a153c44900f50116022864a85330a643d7811310310a66088810d0f75064e1538298831b064c0c6437b8ed6207c3bf42438486136a1b2c2a706c90b3e1bd82cf0fbe046c41b406587f601920b2c03702ca01621bec7f710b60454421425784ae21ea148c50505210c2e44a815b11350b4e0f5830a859f0dec08c81170fb10b3616982cf0fa20b343e442cf859e0b4445d42d3916e1f3c16988c486eb1fdc17788a2846f1f5c177882a8403223408987bc839f2234082881a838703d41c841a185420e1a0b3c03702ce01620c2c85b10ce12ac435414f8386234c23140658d4619cc000853900ca0edc34a40658d161a8c1d781850d0a0ee40a7824f03421a944bb869107920194343869f0dce00943504185875a053c12781a10d4a25dc34882010bc20b1446f81ce829f19f40f581850492053c33942018342080435241e783ce05120d0c23703410a4600082350a5108de12d867c83432654335850903422654128866a84030e4c2a085430f021a1c34e86a109161a7a0dac2c7036906860d0892d0d3e0774148406584020ebc1ec859911a2019433e42018626073e1e4868680cb1514495866b00ca1a720aac1e3046a0802032c49f030209640aa8993046e1e1c03281ce85db13fc496850705da14a21b9c05512f90dc61f984e709b50dbe0f181fc82c705a40fe407f82c628da03ec07d00fe00344cd435f886a12e21a1c4ff0a550d0602f80fe867b0f8c25f43378a0a14c218cc3731216241a152c4e50a71008601082a4851f00841474225804208920dac0210369087e010821e862f00843a3430f80421d72185c02106810c2601085c285e700841b742e780422512126c02104990b56010898e858700844c5429f804224ca145c02112b9051e0108146845b008411640d980420362143c021127909f601088ce8033008400c40598042016213cc02f0bad097e01082b1126d095e3f6811b108108e6070835905de031a11bc25907090816000897a840700044b941fd800207f20ffc0010405073600081fe835b0004278415981de03c4297414f800216ea0a6c46f035904ae00089da81af000410240d5831e283a043c6fb1465020e12f84a3039900a60198039046e09e4014808305860c2c5088497093a021c2f886350aaa095c11c85dd0b0e195c29a89650c56194c2e98646810f08dc014803900660b0c185849d142209e406b80870bda190432183430bbe156406a89650c7d035621489d304ea0b8c30c84850c51021e11b8029010600e401982c304f2002c021808712561784162814d05c604ac06a8638829b00a4041808712561784162814d0c2e02bc30a4087846e00e401982c3061612743278029046e00e4019808305860c2c24e863302b2177c2cb8a110bde09e40058043010e186c171812b8b9613ac13f40d7846e00e4019827901ae190c26e853c81af130c01480831236178416280d70256053430b412b89ba020c2e5863881af130c01c8033046e00a448d85e1058a09e406b812b029b0c5c1d883d88257137429e861e81af130c014891b0bc20b1426e85cb01ab02bc3184087862e021a042c84b022a2042041c3c9046d00a611b83c90cca00e4019823704fa116413c80290c420b8c24e84970106279c31d86510cb2191401f80410086198c46b8397085a0dfc46340838c8a020c1e9823704fa125c32c84a50bea00fc01e8041008604ac0f081d306e9020e13e8237092e196425285f5007e00f4020812b03c2074c4374029846e09f424e8651092e196425285f50bc6191418b83c90c760ec401c8037005200cc01a8847113222f440480d501ae053c0a6828705160214041427d806600e411b82c3061509e62278453061508de14f8237057a0b5211bc27d046e0b9c01f803d0066049430a83af04f21faa16ac03d000a002c021827f089109f611b82e7053e002c02182cb04fa0c3c16a82cb007e00f43bb82f305a604ac43e42f3807e00f409587b885ab00cc16a42e7853e08dc00580430c4e0b9c13e8613007e00f4092877707621eec44382cf10fd0b9e0058043057a11e44dd42d5901209e601f803d007204ac13c429f853e0fcc1ae83ce853f259430542378c4a18a414f803f007a002c02080430c86279c30c827b12ca159c13b83b3007200cc45a880105de22ca096c03f02590806000820081d303a405e820a845f0a5c1848a0a844308dc4e141a980a2013c222407380e616b417841a58042134c2938a0702de25aa0ccc8af0ffa0bbc458413d81e204f20cac0a9140904a60d481a7112d03963fa87f1034a)))) (q (q (ReplayFast.packedGroup 6 0xa0c00a835a836f033c0688015036d070e00681d103861c720e8c00d0cea070e13483bf078222240c4828502e610da0dbc05504f5027601d81c2801b0f0c006839f073a00ec04e867f0e1e098414a887a813b248404e86768337078c1144099813225c414b819a813b085c20e408d852e00ec04e81b6801b0624006821b011a0e7c01d81d102e60f6410888ec811b00340c48173073e0f0404683ac84370624006852d02b203420dec21b0dbe0982046c383037a0f6203ec3870f6d00360c4808d07820e7c006841d00fa25e413e89e304550aa603e841c811b06241e0855d073e00360b980d1019e0134006808c850f00ec28e81f6850b1ccc1888742842f25841cc41198076254408c8099042e0e0a08cc95110f6026408c427580760cfa138c4cf07f508e6154827083130e7c0f040e98076148c0744119849e0462099c189026508960f28224834b13340d24095812a08e20f4c2ed039d00ee49882850f3a0b5c01d8275072a0fac19481e8850b0b5c3ce845d124e02dc2f3810c83d300ec16e828503d20a1a16ec7a905af1e7416b8126850f16f40f483f307ea181c14342d787c21e72143c1e907e60fd43aa428586921e9a115c3b50ebd07a63ce812703d21e720fcc7f30a5507a61f2895f0996134429580f307ce115c22888f10ff212f417d40d5812206b40008173014b03a41c940918862024424a80a5014607e42378061083e091a052c091086203540d68001092a02940f4846f097907a622183bd039e110403e40a5812210c406a8495014a0a1419181f9039e11c416b82dd050d03560d6843f00be125407f8421074e07a40ff80d5064e08aa1b2c18f13b90b76003803f01950246218809108590a1605282dd03f102462188407035a000419f842b074e0e7c0ba81ad03ca00041e78497050a02441b28062872f0f6c1cb44078862017c0d6839f01fe001c1ae8406888711b429b4431883a0e7c100436586c20d942dc83ce88531254214405d82e60172035c45b08aa01aa16dc2db077910b60ba83828617098410e86de835b10b422481ad086210b4490415d82ba0c2a117c20f070508ae25e8a1d08de12ba048c92905fa05ec115408b812208bc4ac808a822b21443f38115107910c62188449085a06b609381ad03c110c6218862d0dc110c622188e3085a11240ba8430889310b4093841c888710b409381e0888311c424a8a27014a153a218c127070510b6300812708570e7c1094429897e263425e4423897a12fc2498442884302cc1a0441f8322028c51382bd031504c60988156883b1b2442a410d821a044c08887b08827104c08581111029106650683f6882720cc0818868881711544a641ad81a2033c02689fc82bf11740af4167881606b209ac167083a06a2098c13102691046216842f0d95103617786ea880f077c031435f88d60d7a173c38b05cd0ba6194846f05d1100e0ea84990bd10fde1fb881a88030004200410d8fa204344194401847a14aa1fec5050aba04f42eb43fb89aa14aa039c28d00e50c66213831887f3060434d436581e20d921fbc10d0f790f4e24c81d514390a1614287768007028c0c780028763114c22c84b8875f00040e6838189aa14a21b9c4cd09a614a20afc45308b20af4513415d82ba057c44941678552247c0b342f786e61c941c08730826704cc17b438f8152239a1bfc50504c5090e28282430a550de6291851d09b50dce1bf83790e55046642a87ed023221ea1a7c34f10610c9e0c68323814a284c4b6822a864323244258359117d0c7e191832711f5084e109888c85fb02944e5427d80a21b02131c0011399018e3ce82630a7611e423d8539099a018c100426384c609f417e877d04aa1a6437b82d50b120504000820313c227cc2868171087a23b217ec71304fb098c13583af04fa0f3c17e82ff063e2404190817d04010c7e13583731342223421b83b10e6509ae1e9888c84c7098c34c838f0e26098e131888c847b08f4135429f851e149a131c3d307ee0fe413e83cf092e0e9c07d831f06460c9c2578263053224fc11888fa84c70fbc43a84b704c60a7c43d43f98cfe0fde1d7838f871e0f3a1d7c88d075e1c22035c0b300d50f4e44583d3111106e621c81b887b70ad415884be83b3075c0ec805886db114c22c84bc84d708ec02c405d80ba0e0a009c00f002506fe4d987d0837310d4135828e836f24d40dc411b836e06fc231411786da046c08b81190fb9046e3f1811b10710db63ff8845022a217a056c0df01590a9e05082a686d7134c09e4073891201ca14ac25105290c6e414886302021f2a180c3db110d0bb6507829885cb1f543d681010fc104d60078135082d0ae615c888c854f162c4d1418587920f5c08481848487133c11442138222206a04bc095012e1fda0f6c3d5079204140c2419790d220cc08087d08177065c1b480ba832f0f0c0cb81de838715241214197878612a40cb8813079a0b920cbc0bb0386204c0be81c3017613fc0f6852109520ad41c882130182204c02b81970a9621641a04197873e017c290852509fe153417683a7089e116c25182f5032e102415341c3817607b415a81c306d90a260f8801883db02ec1cf881306020af405d83f700be049c27f831b06d60e941e689c703da139c12b854b0512017c1538a29044d0a26480817c83db0a2429480c103da) (q (ReplayFast.packedGroup 6 0x230a07fc8d90e01027e371872909821cb203ac0750ea501a622d8455013e01a200dc7c5116206643fe801b115902fe4c385d6800b001405f40dd800a0372071c00508010386002831e81b3001414f40cd800a08f2031c00500c5032e00281d8812b00140d24091800a097a03dc00502750086002802080b700141474059800a0892021c00503690106002821e807f001418b403d800a0c3a01cc00505a500de0028308806b001402d4033800a0932014c00505a9009e00282c2803300140a3400b800a0062004c00500b1001e1758212800b009c098800b007a010c004814d073e00a419c82ff012a00fc0038125000a009c10d88e90081009e01f803d001604940038005006600d4070400b804e0f740058033006a0e0c1b48212804f009c0058039006a10da013c00b006600d41c18009007a010c1cf83bf078218e401380368083032c14c40378016002401e8005077e0f043118635006e01ec30b8311060100de1df847905be17f2013c9050669002607f812d006a024407183a5073e001c1d38027007e00f401b80050082010c50a81eb0232141401480d906e2033400481d1048a105c1fb40e381fe04b40714027804e183a07fc0270c1e00fc01e8123004e00dc01980e301f20f0431383bf078618e433284fb043225242f94027800e009c00280ff029b00f401f812301c5009e2608027007e11b401b8035008208fc0f58229099214da098c50904b604c209ac499064504c60f5857e823300dc01a8505046a066a071c033006a0e0a070c0ff070502fe05f828901fd037600082f30131036e24a827c81a7123c4d540c782ee075409c89c71281031610b852a81730f8417d40ad83ba007a04bc00109fe255411a81e30522157421c81c3023208a40aa8390812b00f4021833b005100ae0ba841c803f21cc093801f012a229c071802b104102561f28872803f21cc00f83e5114d007e00f8843012a05cc4104095812a22a41a5801f1086041442d887301020f9c1e280ad114a280c04b40ad803e210c040835701ce02e404a88a907a20f9c06d83c5114a280c1ba80c705960b440624095812a229c1f48872812b0ddc1f082dc8057025400fc87307c20f9c06e88a907ca229c01588210262007c45088a510b602b4069833f026a0b6405b40d385960b4415387c2803f2294070885b01a6007c133837d11460c1c09a413190b604c409ac1090f8504c61ac88a301a60c1c1be40dd81ba00bc41040dd87c200ae454802b013605d43e18a051042043c1f088a88057043c3e1802b11d503162f387c2815b0254439802f01a60df41e28355018902560b9884281170abc470402b80560f9c452402b80aa0f44073884301ea229c076882101e6037405087f70056228c1be83e10bce22a4165808a8057229c410802b06960d3445482e1139100ae04b801d108600ac05680950596272c1be40958542226c2af85610b06156c2ab831d02ba05840d084a91156144409a408b8696025203cc7f9097d00463b485410ec1002e01f803d0245000e0058003086a0ed40a6400b80220ca400583b507d9002e03c800b000610d4113817e80f3000c5048329002210ec03c800d0712028c4fc83ee801b00341f6407994120a2c116800c8023000c21c843b0652022c05080790022062c1168059028e039c098824283170ed4001803f00f200442f480a1065206e451240798142100c03c4011800612cc050843b03b60af40c54003865211bc35983b1076a0ba417180110086002c13f800309ce11d2008c32907620ed417486b300221414051846f0972126422d81af048e133c0eb81db0b2a1c2c3f7822083af1acc19483b1076a0ba4051801103ae08b4478852e85cf028c1b242478a4e0b9c2944003807e0104021800280231acc19483b1076a0ba423782e307da0e341c580110082002c1138003009500463598329076a0fb41c6838b03b20ec4174846f05c6028c1168169081e09fc008824686b705c403a868886a704f40e6415581e201fc0aa43498cf2074c46c8666867f1ccc372899d0d010a961db82a4864f0c9c1a986d3085e1b52193c6cf08221b32191c40b03950bee1ee82dc814b11c405242ed87a608ac469894285bb0edc16e42eb8832078216ec3df001901ce27e807283a30fe40e841c78b9a071c0a7403b807623da035c03b00d5024601d809081ab00ec06a42d780760ff2157c03b06f1062e01d818a84c700ec131411b8076046a022c03b0089063601d818c829f00ec0a7420b8076082a043c03b010d0a5e01d836a850b00ec1ae413d807604f2090c03b02410a0601d88f484fb00ec40b422b80761c3a10dc03b120107de01d81f6840700ec1014061807601820e0c03b0381030601d80c0816b00ec05a4217807627ca108c03b06cd074601d89ee825700ec0954175807605d20e1c03b06c506de01d82ea830f00ec3c24069807601a203cc03b00f1046601d8360814b00ec47c40998076136a006c3b50019022e23789ea80fb115422d84b8801b0f0c006401580760dfa006c1c3001a0e7c1e080150cfe0f4c130829500fa1b8401d8001014900560b9867f07a6098404c82ce801b070c006839f002a25840db81e0802b00542678001036e061c1fb401587360e7c0f5899302320054235808b0972116c125408b807605cc157827b0022022c1c140158502) (ReplayFast.packedGroup 6 0x1a403280f904322364039403380d21424019807a80cb01a4032896100f5021627984fb0109032e0658412819b23fc25f40558002015429482b10199036617c83928067096c01940b58a1a000405a40d1918216dc46540cb8b2a043201dc49908e208ac0bb81d507a60bb416382c911a6072c01d8151015500960128396818b05cc00ec01d032d030615a80f7001102c60c6812b02420d0426c40ab81b20372021c3a3008500e601c86e0815300e438f40a780721bfa04fc03902cd024e01c8676812300e41bd408d80721c82045c0390e85021601c877080ff00e43bc407d80721c3203dc0390df901e601c876e80eb00e43a5407380721b62038c0390f2101a601c871c80cb00e4356406180721d92027c1f30015012e0e780c1053100ee01d830a807f083c0588392802f03b40254005800a005a00ec01d102a043c3da403d807219fa01dc069038d00e601d839f007e00e401d803d024e0ee44ce82a8807f00e40d6403d807200ec0938188807700e437981ac800b001428b834f117100e601c8905076e1bcc038866c80730edc0e440378a0a0312013ca2300a61112010c9f51366003c4c280608023004442e81070f890046089810b0f6500360108027001a102c0f2824b0022049401d4027801a0794010840b049612fc1b481cd050a27e2008c021001a079425f855d0a3614941a9400d806e00440f28021001a092c22d807d06be04cc14381fc801b00dc008802703ca01cc260802100020da400682150fe601340ac834307f212cc031803d0305009e0f280010a060264013829703f1004601b81e500e60004008836904960fe401c83848023008401f826b024a1304008403f83ca000401f839f04920e6c10b4049873e258201fc1e511b6008426081e503fa060403e813305ce10240248125077900de0f281ff039a00dc1248961007e08ba01bc1e503fe00dc50d82e707ed00ee1cf826b06b500de0f281cd00020e9410b402183ca008425a84b700ea00ec125402180fe130421f804f0042079400083ef00f60b04125807903ea27640f78037111e21b40328880806f0aac01b82db00c501e61f780790832018a03dc07f07de01ec0fa8006806f0cbc01b407b80fe0fbc0b782b3087e013c0f281ff00f6038419783ce80ff02a44788195040901e6197832d006d01d60f280ab00e60fe2027c00104e9008602785d703ca013c0e680f703fe05ac010404f81e201d401081e5057e013c0788079056200dc1f7407980e6024203ac505027901ce0b68162809703c4031403f82d226b201bc23104660022015c02b0705009602d84be804705cc0e7401981e6006200ec109020a1ec200dc0d1024e02e45118053006a043200cc019024e014c11f82a5024e00fc370401980a6288c01a80c901bd004603a8170800b04fc28b400387c20014282801100060efc00c80e714021fe41b64019804a14bc219843b0a56000412180190bce19dc23883d300fd006650383a908a60db40468084802f0b3404f4005878202e400c80170022000c1df83d100460cbc053809b097e03a40028209055e0e940424005814e1cd425f85230a3a1a9c21981b106da026c05084a9026a007402583a5006e0abc1398955000a006c07e829480970eec07f831b10c20bbc35e86b704ee1afa00ec0e90136028405380930a22039401b87c1003a038c42b403781e609e41d2808a803b056c0d3880d100a1f5400e87da804723c400cc0190249005e00b8125065e0cb40668404802f03bc2028287047600dc03c4011802e0eac001809f0022254c011843304d2050c297838d07160cf40b2832f0095004600b83ab004a00441e1876880230f041d58025002e1d841df87510e820c641d58025002e00440a184bf0a5e0e341c580cb0d1900460a183ab004a0efc00b87510ec2000c04f830d064a1d0415b828d09120f0c03982f1084e15e42bd812d0b22177c0d980110296093c4e141438756009400b82350ddd0066197832d0031012e05182cc802f012c0a1838b071a032c3fc80030756009400b81470292148428d843b016a079c2394149871a1fe40a383e306e6000c1d5802507620ea410a83af08e5051e1c6838b01960eac28f81f703d1050e0a1804b07de0e2c29284bf065e00620a1c3e5009504fe1a586f88097000c2ae83ab004a11ca00bc3370006012c21a838d07160f8c39a80cb02d20a4400b40338066080a09dc2b902ea0e0a038c1c900e20ecc379866e80e3223409d82cb00e225940938a2305060f9c166413b859606fc446408b840e022a098c34504e504b62678380802f050c0a4801704f61752080c0f302010156000805481ff03fc172411983ce10d41d7410181ea1d1207fc17501fe0ae2034c303029e01a40e040ff86a2065a071c7bf02022072029c04f00a5037e4ff810c805b05cc0f0401d81be0074016829d0665011e0008047012d03661a3800a80ab038c02a80d8818303041a040bd859e02f410540bb8952074c193407f860a01fc0ce40ad846204fc1b7409f813e03fc35c81d3095202b4380872d02f611ec05d872f01fe1ae4129809f02321c9c1ff89ed0e55046638081410dc502ee04f812d079602ec08c868905ee23f208cc3c7025a0f2c08c412d813e1cb438084a9122627b41a480ac824b0bec1f64119813e02ec254872307861a24198831305ee))) (q (ReplayFast.packedGroup 6 0x43a006c0b900120f9c003800b01da1fe417c812d026a0102005c00500120f9c02980b90006002c00e89b313ea028400788f103f600840a28a25081207b4039400b83c60c540e64009800a008a003c0030125001600280b90006032c00b4005800e00bc0194003804a00440048003001a0f0401c82851452002c286829b073e0e9c50083e50026009c018807d01220342001c02500120044282800b03d60efc1f280810aba006c00c8229140e14bc1e080050006106c10d40258012004400bc007005100460048011007205ec09381a30855004600b80110029005e0938009001a00d2008c01105ae0032008c1270022002402582850742005c10a4011801214244c8800b80c200e2004c02b0786248401c800904c202fc14a808d01520a1403e800b0206042c2a185e1058a25a41ad80b90022208c17c887880170024130829510bd002600483c1005500264c98039001626541428025079e02e415c8a1707ce0b5c013810d00120612012c9c7132600e400080250146063c0c8815f06de046c4788233017900964c98039050a271c04183cf017200942098173022d009605c80831326009426981ab061500964c98039050a00fc05c85a1026e078c02180ab00de02c400281c5039e07dc114400b932600e40bb80af020e037400580c70eb2087402180f68017002c06e8107015e264c01c8177004a04ac36f820d01b2045413281288017041c4c9800b004a271a005c0af0106002a012c089033e04e2009c00d004a00e401d8261050a004c09380531446017c00380610a1a055c11188f1062a028402240238172008a022c0c10262235402c4037830a01ca01ac39f003d00b61cf802b824e00b4015401f81ea0802003c3e3003e00d42ae83e7006e001c02281a2806b00dc00f83e3006a00e2022c24500d5007e1f3800707ce02e4100801f05f900de1f3800707ce16a40b98256806b0e940008036805300a4019c0b906d20fb2014c0b90425007e05c832b04021084006817c8017037405781bd01c1002607687f8800b0f840198a23008a0f041df83e104de019400280f301da00241c98028801303b407980e7009a0f941e080950a0a090c138852f025e026406180d700061184164800a800b0f94002855d003500160298a230012026c1f383e1008a01043fc8035003e0f041df826f07ca00a400282cd00be02d419f83f1004e12ac068404584da01b4097404180820f9c1f0841301da02dc3fc812c80830f84019c5e7005e0432014c0670071008e011813a804b0f0c0778029004a049c01c80d500020d0a014c0ef004a0124069844b041a142406a83cd01a603cc1c789c111ce260c0198051008a04cc11c8424804b034c1e581df00ae204c27f802501b600a407f810907f2015401c4029804a036c1e581df09fe03942908041048200a404c40418796077c02b8813004a01a402d80f1008e0394140825d023200e2012c3cb03be0f340728813057601044ca80248083037c07180e900e603040dd40258796204c0ef83cd011e0aec02082ad12b603940c98065009e009403980eb0a4201c403a8047808e00e203ac09d070501c61d28382809f034c1e581df1026015c0ed80c100ea025c01c80a505920e8c02781b680cf0034049405f81ce048c050808107c20312024c55d007100360f5800d02f6092c07d805f00f202e4024405f80920f84006801b01ce012406681eb02f6092c06489d5014e03e43c4825900e2019c03b824f00be0efc10d810500fe021423f82930ada17842b2811d023e01ec088882b105e20c411b8359011501ee4628321081a22fa03bc00d035a07ac0bd80770495002e0a9800a80ef003403d80c907ce1e2412c813f074e0e9407e80b900e227540bd805f021a086c03b8179082e02ec04f808680f703ec05c800d00f3033c10940718782012202fc01b01da013420989cb021901260d6800d801a012418a87f901da0812024c00d00a6049c511814101720f9c0248059818204f2024c053144601ec1e481110226050c17c83d6801b012405688d9001a05044b08101003e080402f80fb00b2143403c80708203236400681210401021e286808680070f9c00183710201050e1ea807281eb1084109404b899a134c1d0804a819b03d400d4033819a00ca023c0470065015602a8032818f031c0194025804a00ca01dc03b006504fe25482a2804f12a4013413d884600ca06dc0db0065000e0018032801b003401941018952040208cc119006502960528032812f025c019413987a600ca09ac2e9006504ce214803281ab03540194131881600ca096c36d006504ae4a08032824312a417a410f895206a202dc05b006504260d78032820f04e4019410582fe00ca07fc41500650106020803281ef08ac01940ef887e00ca074c9eb006503964aa803281c7254c01940e1928600ca06fc4330065037624c803281a7125401940c188e200ca05dc4a9094d02be0ea803280ff0ca4019407b8952111a03cc4a9087901d625c803280e712fc019404f83e2013a038c0bb111d000e001812480d305bc0604065858e04c2019c033050a01ea019c03300d101861d28262806700cc03083c100ea01cc128807900ca096c03880d30bc20b14057807e80cb01d4039825100ca00ca03ac03304b21284038825500cb0f042c4403380f201d4019807109f6) (q (ReplayFast.packedGroup 2 0xa140494007800a049c4ea801e8003001c14b8005000606b4000803d030e077a003c009005600160028006801302cc1d28015019d001e003800300160f8c004400b801602e40038125071a141410881ce8017001c00183e5001315740494007800a02e400483e7000e002c07682f902461fe401b800d016a) (ReplayFast.packedGroup 1 0x40028127005a084a000c005024e000c000805d08390006000839f000a049c001800700c6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14269 : (runProg 6 (evenMask 217) (s14269,get4 s14269 0) p14269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h30 h32 h64 h78 h79 h91 h96 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u14 Z1503 14) 30) 32)
  have u26 := (R u32 (R u30 (R u14 Z1512 14) 30) 32)
  have u22 := (R u32 (R u30 (R u14 Z1514 14) 30) 32)
  have u62 := (R u32 (R u30 (R u14 Z1516 14) 30) 32)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s14269 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z7012,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1338,Z2584,(R Z4291 u26 26)⟩,⟨⟨Z281,(R (R (R Z7467 u16 16) u64 64) u128 128),Z281,Z281⟩,(R Z1763 u106 106),(R u53 Z2808 53),(R Z5129 u22 22)⟩,⟨(R u14 Z657 14),(R u111 Z2012 111),(R u121 Z3027 121),(R (R Z5522 u29 29) u106 106)⟩,⟨(R u117 Z1064 117),Z2254,Z3691,(R Z5860 u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z7117 u64 64) u128 128),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u91 Z1387 91),Z2661,Z4512⟩,⟨⟨(R u68 Z371 68),(R (R Z7666 u64 64) u128 128),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u4 Z1836 4),(R u117 Z2846 117),(R Z5180 u22 22)⟩,⟨(R (R u15 Z731 15) u47 47),Z2060,Z3092,(R (R Z5586 u29 29) u62 62)⟩,⟨Z1129,(R u109 Z2328 109),Z3763,(R (R Z6626 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z7201 u16 16) u64 64) u128 128),(R u68 Z162 68),(R u68 Z162 68)⟩,Z1484,Z2715,Z4656⟩,⟨⟨(R u65 Z431 65),(R (R Z7832 u64 64) u128 128),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u117 Z1909 117),(R Z2911 u128 128),(R Z5266 u62 62)⟩,⟨Z908,(R u121 Z2123 121),(R Z3233 u64 64),(R (R Z5715 u62 62) u106 106)⟩,⟨Z1165,(R u111 (R u109 Z2429 109) 111),Z3831,Z6825⟩⟩,⟨⟨⟨(R u65 Z207 65),Z7373,(R u65 Z207 65),(R u65 Z207 65)⟩,(R (R Z1603 u79 79) u96 96),(R u117 Z2751 117),(R Z4724 u62 62)⟩,⟨(R u4 Z555 4),Z1968,(R u57 Z2949 57),(R (R (R Z5338 u26 26) u29 29) u62 62)⟩,⟨(R u4 Z990 4),(R u111 Z2216 111),Z3420,(R (R Z5781 u62 62) u106 106)⟩,⟨(R Z1233 u96 96),(R u111 Z2484 111),Z3885,Z6928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7023,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z1369 91),Z2602,(R (R Z4306 u26 26) u62 62)⟩,⟨⟨Z323,(R (R (R Z7478 u16 16) u64 64) u128 128),Z323,Z323⟩,Z1776,(R u53 Z2818 53),(R (R Z5150 u22 22) u106 106)⟩,⟨(R u14 Z661 14),(R u111 Z2023 111),(R u121 (R u91 Z3038 91) 121),(R (R (R Z5549 u29 29) u62 62) u106 106)⟩,⟨Z1103,Z2274,Z3712,Z5865⟩⟩,⟨⟨⟨Z88,Z7154,Z88,Z88⟩,(R u91 Z1391 91),Z2667,(R Z4564 u106 106)⟩,⟨⟨(R u68 Z378 68),(R (R Z7684 u64 64) u128 128),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u68 Z1854 68),Z2859,(R (R Z5185 u22 22) u62 62)⟩,⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z2070,(R Z3100 u128 128),(R Z5668 u106 106)⟩,⟨Z1137,(R (R u109 Z2346 109) u125 125),Z3782,(R (R Z6698 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z7282 u64 64) u128 128),(R u68 Z166 68),(R u68 Z166 68)⟩,(R (R Z1496 u94 94) u125 125),(R u53 Z2725 53),Z4682⟩,⟨⟨(R Z487 u78 78),(R (R Z7845 u64 64) u128 128),(R Z487 u78 78),(R Z487 u78 78)⟩,(R u117 (R u109 Z1917 109) 117),(R u121 Z2930 121),(R Z5296 u62 62)⟩,⟨Z916,Z2147,(R u111 Z3256 111),(R Z5745 u62 62)⟩,⟨Z1177,(R u111 (R u109 Z2438 109) 111),Z3859,(R (R Z6862 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z7394 u64 64) u128 128),(R u65 Z214 65),(R u65 Z214 65)⟩,(R u65 Z1689 65),(R u53 Z2759 53),(R Z5066 u22 22)⟩,⟨(R u68 Z580 68),Z1974,(R u121 Z2976 121),(R (R Z5361 u26 26) u62 62)⟩,⟨(R u68 Z1008 68),(R u111 Z2222 111),Z3540,(R (R Z5788 u62 62) u106 106)⟩,⟨(R u121 Z1271 121),Z2493,(R Z4164 u22 22),(R Z6937 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7033 u64 64) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u91 Z1374 91),Z2609,(R Z4418 u29 29)⟩,⟨⟨(R Z333 u79 79),Z7574,(R Z333 u79 79),(R Z333 u79 79)⟩,Z1808,(R u53 Z2822 53),(R Z5159 u22 22)⟩,⟨(R u30 (R u14 Z671 14) 30),Z2033,Z3052,(R Z5568 u29 29)⟩,⟨Z1118,(R Z2290 u106 106),Z3721,(R Z5871 u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z7166 u64 64) u128 128),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u91 Z1422 91),Z2679,(R (R Z4584 u62 62) u106 106)⟩,⟨⟨(R u65 Z415 65),Z7783,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u68 Z1862 68),(R Z2883 u64 64),(R (R Z5192 u22 22) u62 62)⟩,⟨(R u65 Z840 65),Z2077,(R Z3104 u128 128),Z5677⟩,⟨Z1154,(R u14 Z2363 14),Z3806,(R (R Z6747 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z7296 u16 16),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u32 (R u15 Z1561 15) 32),(R u117 Z2738 117),Z4708⟩,⟨(R (R Z492 u78 78) u106 106),Z1939,(R u121 Z2936 121),(R Z5301 u62 62)⟩,⟨(R u91 Z954 91),Z2157,Z3337,(R (R Z5759 u62 62) u106 106)⟩,⟨Z1182,Z2454,Z3863,(R (R Z6880 u64 64) u128 128)⟩⟩,⟨⟨⟨Z228,(R Z7429 u16 16),Z228,Z228⟩,(R u65 Z1700 65),(R u117 Z2783 117),(R (R Z5081 u22 22) u26 26)⟩,⟨(R u68 Z587 68),(R Z1998 u47 47),(R Z2998 u106 106),(R Z5383 u26 26)⟩,⟨Z1023,(R u111 Z2233 111),Z3637,(R Z5814 u62 62)⟩,⟨(R u121 Z1279 121),(R u57 (R u53 Z2518 53) 57),Z4240,Z6967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7078 u16 16),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u91 Z1381 91),Z2639,Z4488⟩,⟨⟨(R u68 Z361 68),Z7619,(R u68 Z361 68),(R u68 Z361 68)⟩,Z1816,(R u117 Z2836 117),(R (R Z5176 u22 22) u62 62)⟩,⟨(R u15 Z719 15),Z2052,(R Z3075 u64 64),(R (R Z5579 u29 29) u62 62)⟩,⟨Z1125,(R Z2294 u106 106),Z3758,(R (R Z6230 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z7187 u64 64) u128 128),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u91 Z1430 91),Z2709,(R Z4616 u62 62)⟩,⟨⟨(R u65 Z424 65),(R (R Z7811 u64 64) u128 128),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u117 Z1900 117),(R Z2906 u128 128),(R Z5248 u106 106)⟩,⟨Z864,Z2081,(R (R (R Z3207 u94 94) u125 125) u128 128),Z5702⟩,⟨Z1158,(R u109 Z2382 109),Z3826,(R Z6787 u16 16)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z7339,(R u68 Z174 68),(R u68 Z174 68)⟩,(R u91 Z1590 91),(R u117 Z2744 117),Z4720⟩,⟨(R u91 Z529 91),Z1957,(R u121 Z2944 121),(R Z5308 u62 62)⟩,⟨(R u4 Z973 4),Z2198,Z3352,(R Z5776 u106 106)⟩,⟨Z1224,(R (R (R Z2478 u16 16) u47 47) u64 64),Z3880,(R Z6902 u16 16)⟩⟩,⟨⟨⟨(R Z275 u78 78),(R Z7457 u16 16),(R Z275 u78 78),(R Z275 u78 78)⟩,Z1734,(R u117 Z2787 117),(R (R Z5103 u22 22) u29 29)⟩,⟨Z599,(R Z2003 u47 47),(R u57 Z3010 57),(R Z5402 u26 26)⟩,⟨(R u117 Z1056 117),Z2243,Z3683,(R Z5848 u62 62)⟩,⟨Z1334,(R u121 (R u117 Z2551 117) 121),(R Z4270 u26 26),(R (R Z6991 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7015 u64 64) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1339 u94 94),Z2585,(R Z4298 u26 26)⟩,⟨⟨(R u15 Z289 15),(R Z7470 u16 16),(R u15 Z289 15),(R u15 Z289 15)⟩,(R Z1764 u106 106),(R u53 Z2809 53),(R Z5131 u22 22)⟩,⟨(R u30 (R u14 Z658 14) 30),Z2013,(R u121 Z3028 121),(R (R Z5530 u29 29) u62 62)⟩,⟨(R u117 Z1065 117),Z2264,Z3692,(R Z5862 u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z7141,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u91 Z1388 91),Z2663,Z4520⟩,⟨⟨(R u68 Z372 68),(R (R Z7672 u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u4 Z1837 4),(R u117 Z2847 117),(R (R Z5181 u22 22) u62 62)⟩,⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z2062,Z3093,(R Z5653 u106 106)⟩,⟨Z1132,(R u111 (R u109 Z2332 109) 111),Z3775,(R (R Z6650 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z7237 u64 64) u128 128),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1485,Z2716,(R Z4668 u62 62)⟩,⟨⟨Z436,(R (R Z7836 u64 64) u128 128),Z436,Z436⟩,(R u117 (R u109 Z1911 109) 117),(R u57 Z2914 57),(R (R Z5275 u62 62) u106 106)⟩,⟨Z911,(R u121 Z2125 121),(R (R Z3234 u47 47) u64 64),(R Z5723 u62 62)⟩,⟨Z1169,(R u111 (R u109 Z2430 109) 111),Z3837,(R (R Z6828 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z7379,(R u65 Z208 65),(R u65 Z208 65)⟩,(R u32 (R u30 Z1607 30) 32),(R (R u117 Z2752 117) u125 125),Z4728⟩,⟨(R u4 Z561 4),Z1971,(R u57 Z2954 57),(R (R Z5353 u26 26) u106 106)⟩,⟨(R u68 Z999 68),Z2219,Z3460,(R Z5783 u106 106)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u111 Z2485 111),Z3970,(R (R Z6931 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7026 u64 64) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z1370 91),Z2606,(R (R Z4308 u26 26) u62 62)⟩,⟨⟨(R Z328 u79 79),(R (R (R Z7482 u16 16) u64 64) u128 128),(R Z328 u79 79),(R Z328 u79 79)⟩,Z1779,(R u53 Z2819 53),(R (R Z5151 u22 22) u106 106)⟩,⟨(R u30 (R u14 Z662 14) 30),Z2026,(R u121 Z3039 121),(R Z5552 u29 29)⟩,⟨Z1105,Z2285,Z3713,(R Z5866 u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z7157 u64 64) u128 128),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u91 Z1392 91),Z2668,(R Z4576 u106 106)⟩,⟨⟨(R u68 Z379 68),(R (R Z7687 u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u68 Z1857 68),Z2878,(R Z5187 u22 22)⟩,⟨(R (R Z809 u79 79) u96 96),Z2071,(R Z3101 u128 128),(R Z5669 u106 106)⟩,⟨Z1146,Z2348,Z3784,(R (R Z6710 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z7289 u64 64) u128 128),(R u68 Z167 68),(R u68 Z167 68)⟩,(R (R Z1498 u94 94) u125 125),(R u53 Z2735 53),Z4683⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z7848 u64 64) u128 128),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,Z1924,(R u121 Z2932 121),Z5298⟩,⟨Z917,Z2149,(R u111 Z3257 111),(R Z5748 u62 62)⟩,⟨Z1178,(R u111 (R u109 Z2439 109) 111),Z3860,Z6865⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z7397 u64 64) u128 128),(R u65 Z218 65),(R u65 Z218 65)⟩,(R u65 Z1692 65),(R u117 Z2780 117),(R Z5067 u22 22)⟩,⟨(R u68 Z581 68),Z1976,(R u121 Z2977 121),(R Z5364 u26 26)⟩,⟨(R u68 Z1010 68),Z2224,Z3542,(R Z5800 u62 62)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2498,(R (R Z4182 u22 22) u62 62),(R Z6942 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7036 u64 64) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1375 91),Z2611,Z4472⟩,⟨⟨Z334,(R (R Z7577 u64 64) u128 128),Z334,Z334⟩,Z1813,(R u117 Z2833 117),(R (R Z5163 u22 22) u62 62)⟩,⟨(R u30 (R u14 Z672 14) 30),Z2038,Z3072,(R (R Z5570 u29 29) u62 62)⟩,⟨Z1121,(R Z2291 u106 106),Z3727,(R Z5872 u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z7169 u64 64) u128 128),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u91 Z1423 91),Z2697,Z4604⟩,⟨⟨(R u65 Z418 65),Z7799,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u68 Z1863 68),Z2892,(R Z5201 u26 26)⟩,⟨(R u65 Z843 65),Z2078,(R u57 (R u53 Z3116 53) 57),(R Z5678 u62 62)⟩,⟨Z1155,(R u14 Z2366 14),Z3808,Z6770⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z7298 u16 16),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u32 Z1562 32),(R u117 Z2740 117),Z4712⟩,⟨Z493,Z1942,(R u121 Z2937 121),Z5303⟩,⟨(R u91 Z958 91),Z2159,Z3339,(R (R Z5772 u62 62) u106 106)⟩,⟨(R u32 Z1191 32),Z2465,Z3866,(R (R Z6883 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z251 u22 22),(R (R (R Z7433 u16 16) u64 64) u128 128),(R Z251 u22 22),(R Z251 u22 22)⟩,Z1706,(R u117 Z2784 117),(R (R Z5082 u22 22) u26 26)⟩,⟨(R u68 Z589 68),Z2000,(R u57 Z3000 57),(R Z5397 u26 26)⟩,⟨(R u53 Z1036 53),Z2235,Z3671,(R Z5816 u62 62)⟩,⟨(R u121 Z1280 121),(R u121 (R u117 Z2538 117) 121),(R Z4248 u62 62),(R (R Z6970 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z7081 u16 16) u64 64) u128 128),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u91 Z1384 91),Z2646,Z4496⟩,⟨⟨(R u68 Z365 68),(R (R Z7642 u64 64) u128 128),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1817,(R u117 Z2843 117),(R Z5177 u22 22)⟩,⟨(R u15 Z722 15),Z2053,Z3086,(R Z5581 u29 29)⟩,⟨(R Z1126 u94 94),(R u111 (R u109 Z2322 109) 111),Z3760,(R Z6234 u16 16)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z7190 u16 16),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1435,Z2710,Z4620⟩,⟨⟨(R u65 Z427 65),(R (R Z7814 u64 64) u128 128),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u117 Z1903 117),(R Z2907 u128 128),(R Z5256 u62 62)⟩,⟨(R (R Z885 u22 22) u26 26),Z2082,(R (R (R Z3208 u94 94) u125 125) u128 128),(R Z5703 u62 62)⟩,⟨Z1160,Z2388,Z3827,(R Z6789 u16 16)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z7342 u64 64) u128 128),(R u1 Z176 1),(R u1 Z176 1)⟩,(R u91 Z1592 91),(R u117 Z2745 117),(R Z4721 u62 62)⟩,⟨(R Z541 u79 79),Z1961,(R (R u121 Z2945 121) u125 125),(R Z5310 u62 62)⟩,⟨(R u4 Z976 4),(R Z2210 u47 47),Z3355,(R (R Z5777 u62 62) u106 106)⟩,⟨(R Z1229 u96 96),(R (R Z2480 u16 16) u64 64),Z3881,Z6913⟩⟩,⟨⟨⟨(R Z276 u78 78),(R (R (R Z7460 u16 16) u64 64) u128 128),(R Z276 u78 78),(R Z276 u78 78)⟩,(R Z1760 u106 106),(R u117 Z2788 117),(R (R Z5108 u22 22) u29 29)⟩,⟨(R u109 Z644 109),Z2007,(R u57 Z3011 57),(R Z5408 u26 26)⟩,⟨(R u117 Z1058 117),Z2244,Z3684,(R Z5850 u62 62)⟩,⟨(R Z1335 u94 94),Z2576,(R (R Z4275 u26 26) u106 106),Z7004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z7018,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1340 u94 94),Z2600,(R Z4302 u26 26)⟩,⟨⟨(R u15 Z295 15),(R (R (R Z7473 u16 16) u64 64) u128 128),(R u15 Z295 15),(R u15 Z295 15)⟩,Z1765,(R u53 Z2810 53),(R Z5132 u22 22)⟩,⟨(R u14 Z659 14),(R u111 Z2014 111),(R u121 (R u91 Z3029 91) 121),(R Z5535 u29 29)⟩,⟨(R u117 Z1067 117),Z2267,Z3707,Z5863⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z7148,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u91 Z1389 91),Z2665,Z4528⟩,⟨⟨(R u68 Z373 68),(R (R Z7677 u64 64) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u68 Z1848 68),(R u117 Z2848 117),(R Z5182 u22 22)⟩,⟨(R (R Z806 u78 78) u79 79),Z2064,Z3098,(R Z5663 u106 106)⟩,⟨Z1134,(R u111 (R u109 Z2334 109) 111),Z3776,(R (R Z6670 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z7264 u64 64) u128 128),(R u68 Z164 68),(R u68 Z164 68)⟩,Z1487,Z2717,Z4672⟩,⟨⟨Z440,(R (R Z7839 u64 64) u128 128),Z440,Z440⟩,(R u117 Z1913 117),(R u57 Z2921 57),(R Z5283 u62 62)⟩,⟨Z913,(R u121 (R u109 Z2126 109) 121),(R (R Z3235 u47 47) u64 64),(R Z5736 u62 62)⟩,⟨Z1173,(R u111 Z2432 111),Z3854,Z6852⟩⟩,⟨⟨⟨(R u65 Z212 65),Z7384,(R u65 Z212 65),(R u65 Z212 65)⟩,(R u32 (R u30 Z1617 30) 32),(R u53 Z2754 53),(R Z4732 u62 62)⟩,⟨(R u68 Z574 68),Z1972,(R u121 Z2973 121),(R Z5354 u26 26)⟩,⟨(R u68 Z1002 68),(R u111 Z2220 111),Z3465,(R (R Z5784 u62 62) u106 106)⟩,⟨(R u121 Z1268 121),(R u111 Z2487 111),(R (R Z4126 u22 22) u26 26),(R Z6934 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7027,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u91 Z1372 91),Z2607,(R (R Z4382 u29 29) u106 106)⟩,⟨⟨(R Z329 u79 79),(R (R (R Z7485 u16 16) u64 64) u128 128),(R Z329 u79 79),(R Z329 u79 79)⟩,Z1782,(R u53 Z2820 53),(R (R (R Z5155 u22 22) u62 62) u106 106)⟩,⟨(R u30 (R u14 Z669 14) 30),Z2030,(R u121 (R u91 Z3040 91) 121),(R (R Z5557 u29 29) u62 62)⟩,⟨Z1108,Z2287,Z3716,(R Z5868 u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z7159,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u91 Z1393 91),Z2671,(R Z4579 u106 106)⟩,⟨⟨(R u1 Z389 1),Z7772,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u68 Z1859 68),(R Z2880 u64 64),(R (R Z5188 u22 22) u62 62)⟩,⟨(R (R Z810 u78 78) u96 96),Z2073,Z3102,(R (R Z5670 u62 62) u106 106)⟩,⟨Z1151,Z2359,Z3787,Z6727⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z7292 u64 64) u128 128),(R u68 Z168 68),(R u68 Z168 68)⟩,(R Z1499 u125 125),(R u53 Z2736 53),(R Z4686 u62 62)⟩,⟨⟨(R Z490 u106 106),(R (R Z7851 u64 64) u128 128),(R Z490 u106 106),(R Z490 u106 106)⟩,Z1935,(R u121 Z2933 121),Z5299⟩,⟨Z924,Z2151,(R (R Z3259 u125 125) u128 128),(R Z5750 u62 62)⟩,⟨Z1179,(R u111 (R u109 Z2441 109) 111),Z3861,Z6870⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R Z7410 u16 16) u64 64) u128 128),(R u65 Z219 65),(R u65 Z219 65)⟩,(R u65 Z1694 65),(R u117 Z2781 117),(R (R Z5076 u22 22) u26 26)⟩,⟨(R u68 Z583 68),Z1977,(R u121 Z2979 121),(R (R Z5375 u26 26) u106 106)⟩,⟨(R u68 Z1013 68),(R u111 Z2228 111),Z3543,(R Z5809 u62 62)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z2506 u128 128),Z4228,(R (R (R Z6945 u16 16) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7067 u64 64) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z1377 91),Z2634,(R Z4476 u106 106)⟩,⟨⟨(R u4 Z341 4),(R (R Z7587 u64 64) u128 128),(R u4 Z341 4),(R u4 Z341 4)⟩,Z1814,(R u117 Z2834 117),(R Z5172 u22 22)⟩,⟨(R u15 Z716 15),Z2040,(R Z3073 u64 64),(R (R Z5575 u29 29) u62 62)⟩,⟨(R Z1123 u94 94),(R Z2292 u106 106),Z3729,(R Z5970 u16 16)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z7172 u64 64) u128 128),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u91 Z1424 91),Z2703,Z4608⟩,⟨⟨(R u65 Z421 65),Z7804,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u68 Z1864 68),Z2895,(R Z5234 u29 29)⟩,⟨(R u65 Z849 65),Z2079,(R (R Z3205 u125 125) u128 128),(R Z5691 u62 62)⟩,⟨Z1156,(R u109 Z2376 109),Z3809,(R (R Z6778 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u32 (R u15 Z1563 15) 32),(R u117 Z2741 117),(R Z4714 u62 62)⟩,⟨(R u15 Z500 15),Z1945,(R u121 Z2938 121),Z5304⟩,⟨(R u91 Z961 91),Z2160,Z3341,(R Z5774 u106 106)⟩,⟨Z1212,(R (R Z2475 u47 47) u64 64),Z3868,Z6897⟩⟩,⟨⟨⟨Z264,(R (R (R Z7443 u16 16) u64 64) u128 128),Z264,Z264⟩,Z1712,(R u117 Z2785 117),(R (R Z5084 u22 22) u26 26)⟩,⟨(R u68 Z590 68),(R Z2001 u47 47),(R u57 Z3001 57),(R Z5400 u26 26)⟩,⟨(R u53 Z1039 53),Z2239,Z3677,(R Z5841 u62 62)⟩,⟨Z1328,(R u121 (R u117 Z2544 117) 121),Z4252,Z6978⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z7103,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u91 Z1385 91),Z2649,(R Z4506 u62 62)⟩,⟨⟨(R u68 Z366 68),Z7656,(R u68 Z366 68),(R u68 Z366 68)⟩,(R u4 Z1827 4),(R u117 Z2844 117),(R Z5178 u22 22)⟩,⟨(R (R (R u15 Z728 15) u16 16) u47 47),Z2056,Z3087,(R (R Z5582 u29 29) u62 62)⟩,⟨(R Z1127 u94 94),(R u111 (R u109 Z2323 109) 111),Z3761,(R (R (R Z6346 u16 16) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z7191 u16 16),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1436,Z2713,Z4650⟩,⟨⟨(R u65 Z428 65),Z7819,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u117 (R u109 Z1905 109) 117),(R Z2909 u128 128),(R Z5258 u106 106)⟩,⟨Z895,(R u57 Z2086 57),(R (R Z3209 u94 94) u125 125),(R Z5705 u62 62)⟩,⟨Z1163,(R (R Z2400 u78 78) u106 106),Z3829,(R (R (R Z6792 u16 16) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z7366,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1594,(R u117 Z2747 117),(R Z4722 u62 62)⟩,⟨Z546,Z1965,Z2946,(R Z5312 u62 62)⟩,⟨(R u4 Z978 4),(R Z2212 u47 47),Z3373,(R Z5779 u106 106)⟩,⟨(R Z1230 u96 96),(R u111 Z2481 111),Z3883,(R (R Z6916 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z279 u78 78),(R Z7462 u16 16),(R Z279 u78 78),(R Z279 u78 78)⟩,Z1761,(R u117 Z2789 117),(R (R Z5109 u22 22) u29 29)⟩,⟨(R u109 Z645 109),(R u111 Z2008 111),(R u57 Z3013 57),(R (R Z5413 u26 26) u62 62)⟩,⟨(R u117 Z1059 117),Z2245,Z3686,(R Z5852 u62 62)⟩,⟨(R Z1336 u94 94),Z2581,(R Z4280 u26 26),Z7005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7021 u64 64) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z1368 91),Z2601,(R Z4303 u26 26)⟩,⟨⟨(R u15 Z301 15),(R Z7475 u16 16),(R u15 Z301 15),(R u15 Z301 15)⟩,Z1773,(R u53 Z2817 53),(R Z5142 u22 22)⟩,⟨(R u30 (R u14 Z660 14) 30),(R u111 Z2021 111),(R u121 Z3036 121),(R (R Z5540 u29 29) u62 62)⟩,⟨(R u117 Z1069 117),Z2268,Z3710,(R Z5864 u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z7151 u64 64) u128 128),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u91 Z1390 91),Z2666,(R Z4548 u62 62)⟩,⟨⟨(R u68 Z377 68),(R (R Z7681 u64 64) u128 128),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u68 Z1853 68),Z2857,(R Z5183 u22 22)⟩,⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z2066,(R Z3099 u128 128),(R Z5666 u106 106)⟩,⟨Z1135,(R u111 (R u109 Z2336 109) 111),Z3780,(R (R Z6686 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z7279,(R u68 Z165 68),(R u68 Z165 68)⟩,(R (R Z1495 u94 94) u125 125),Z2718,Z4680⟩,⟨⟨(R Z464 u26 26),Z7844,(R Z464 u26 26),(R Z464 u26 26)⟩,(R u117 (R u109 Z1914 109) 117),(R u57 Z2929 57),Z5294⟩,⟨Z914,(R u121 (R u109 Z2128 109) 121),(R Z3237 u47 47),(R Z5741 u62 62)⟩,⟨Z1175,(R u111 Z2435 111),Z3858,Z6859⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z7387 u64 64) u128 128),(R u65 Z213 65),(R u65 Z213 65)⟩,(R u1 Z1663 1),(R u53 Z2756 53),(R Z5061 u22 22)⟩,⟨(R u68 Z577 68),Z1973,(R u121 Z2974 121),(R Z5356 u26 26)⟩,⟨(R u68 Z1006 68),(R u111 Z2221 111),Z3489,(R (R Z5786 u62 62) u106 106)⟩,⟨(R u121 Z1270 121),(R u111 Z2489 111),(R Z4162 u22 22),(R Z6935 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7030 u64 64) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u91 Z1373 91),Z2608,(R (R Z4416 u29 29) u62 62)⟩,⟨⟨(R Z332 u79 79),(R (R (R Z7488 u16 16) u64 64) u128 128),(R Z332 u79 79),(R Z332 u79 79)⟩,Z1799,(R u53 Z2821 53),(R Z5158 u22 22)⟩,⟨(R u14 Z670 14),Z2032,(R u121 (R u91 Z3041 91) 121),(R Z5567 u29 29)⟩,⟨Z1114,(R Z2289 u106 106),Z3719,(R Z5869 u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z7162 u64 64) u128 128),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1394,Z2677,(R (R Z4582 u62 62) u106 106)⟩,⟨⟨(R u1 Z395 1),Z7778,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u68 Z1860 68),(R Z2881 u64 64),(R (R Z5190 u22 22) u62 62)⟩,⟨(R u1 Z814 1),Z2076,(R Z3103 u128 128),(R Z5671 u106 106)⟩,⟨Z1152,(R u14 Z2361 14),Z3789,(R Z6733 u16 16)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z7295 u16 16),(R u68 Z169 68),(R u68 Z169 68)⟩,Z1553,(R u117 Z2737 117),(R Z4704 u62 62)⟩,⟨(R (R Z491 u78 78) u106 106),Z1937,(R u121 Z2934 121),Z5300⟩,⟨Z930,Z2154,Z3317,(R Z5752 u62 62)⟩,⟨Z1181,(R u111 (R Z2452 u79 79) 111),Z3862,(R (R Z6873 u64 64) u128 128)⟩⟩,⟨⟨⟨Z225,(R Z7428 u16 16),Z225,Z225⟩,(R u65 Z1698 65),(R u117 Z2782 117),(R (R (R Z5078 u22 22) u26 26) u106 106)⟩,⟨(R u68 Z586 68),Z1984,(R u121 Z2981 121),(R (R (R Z5380 u26 26) u62 62) u106 106)⟩,⟨(R u68 Z1016 68),Z2230,Z3613,(R Z5812 u62 62)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u57 (R u53 Z2512 53) 57),Z4236,(R (R Z6958 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7073 u16 16),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 Z1379 91),Z2635,Z4480⟩,⟨⟨(R u4 Z353 4),Z7601,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1815,(R u117 Z2835 117),(R Z5175 u22 22)⟩,⟨(R u15 Z717 15),Z2044,(R Z3074 u64 64),(R Z5577 u29 29)⟩,⟨(R Z1124 u94 94),Z2293,Z3732,(R (R Z6098 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z7173 u16 16),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u91 Z1429 91),Z2706,(R Z4614 u62 62)⟩,⟨⟨(R u65 Z422 65),(R (R Z7807 u64 64) u128 128),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u53 Z1874 53),Z2901,Z5247⟩,⟨Z859,Z2080,(R (R (R Z3206 u94 94) u125 125) u128 128),(R Z5700 u62 62)⟩,⟨Z1157,(R u109 Z2377 109),Z3823,(R Z6784 u16 16)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z7328,(R u68 Z173 68),(R u68 Z173 68)⟩,(R u15 Z1573 15),(R u117 Z2742 117),(R Z4716 u62 62)⟩,⟨(R u15 Z506 15),Z1954,(R u121 Z2942 121),(R Z5305 u62 62)⟩,⟨Z966,Z2189,Z3351,(R Z5775 u106 106)⟩,⟨Z1221,(R (R (R Z2477 u16 16) u47 47) u64 64),Z3875,(R (R Z6900 u64 64) u128 128)⟩⟩,⟨⟨⟨Z270,(R Z7456 u16 16),Z270,Z270⟩,Z1729,(R u117 Z2786 117),(R (R (R Z5086 u22 22) u26 26) u62 62)⟩,⟨(R u68 Z592 68),(R Z2002 u47 47),(R u57 Z3002 57),(R (R Z5401 u26 26) u62 62)⟩,⟨(R u117 Z1053 117),Z2242,Z3680,Z5843⟩,⟨Z1330,(R u121 (R u117 Z2550 117) 121),(R (R Z4258 u26 26) u29 29),(R (R Z6981 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z7114,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u91 Z1386 91),Z2660,(R Z4508 u62 62)⟩,⟨⟨(R u68 Z367 68),(R (R Z7659 u64 64) u128 128),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u4 Z1831 4),(R u117 Z2845 117),(R Z5179 u22 22)⟩,⟨(R (R (R u15 Z729 15) u16 16) u47 47),Z2059,Z3088,(R (R Z5584 u29 29) u62 62)⟩,⟨(R Z1128 u94 94),(R u111 (R u109 Z2325 109) 111),Z3762,(R (R Z6598 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z7193 u16 16),(R u68 Z161 68),(R u68 Z161 68)⟩,(R Z1446 u96 96),Z2714,Z4652⟩,⟨⟨(R u65 Z430 65),(R (R Z7829 u64 64) u128 128),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u117 Z1907 117),(R Z2910 u128 128),Z5262⟩,⟨Z901,(R u121 (R u109 Z2121 109) 121),(R (R Z3232 u47 47) u64 64),(R Z5707 u62 62)⟩,⟨Z1164,(R u111 (R u109 Z2428 109) 111),Z3830,Z6814⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z7369 u64 64) u128 128),(R u65 Z206 65),(R u65 Z206 65)⟩,(R u91 Z1597 91),(R u117 Z2748 117),(R Z4723 u62 62)⟩,⟨(R u4 Z548 4),Z1966,(R u57 Z2948 57),(R (R Z5333 u26 26) u29 29)⟩,⟨(R u4 Z987 4),(R Z2215 u47 47),Z3417,(R Z5780 u106 106)⟩,⟨(R Z1232 u96 96),(R u111 Z2482 111),Z3884,(R Z6917 u16 16)⟩⟩,⟨⟨⟨(R Z280 u78 78),(R Z7464 u16 16),(R Z280 u78 78),(R Z280 u78 78)⟩,(R Z1762 u106 106),Z2806,(R (R (R Z5113 u22 22) u29 29) u62 62)⟩,⟨(R (R Z646 u78 78) u79 79),(R u111 Z2011 111),(R u121 Z3026 121),(R (R Z5417 u26 26) u62 62)⟩,⟨(R u117 Z1062 117),Z2248,Z3690,(R Z5855 u62 62)⟩,⟨(R Z1337 u94 94),Z2582,(R Z4290 u26 26),(R (R Z7008 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14269 ok14269)
