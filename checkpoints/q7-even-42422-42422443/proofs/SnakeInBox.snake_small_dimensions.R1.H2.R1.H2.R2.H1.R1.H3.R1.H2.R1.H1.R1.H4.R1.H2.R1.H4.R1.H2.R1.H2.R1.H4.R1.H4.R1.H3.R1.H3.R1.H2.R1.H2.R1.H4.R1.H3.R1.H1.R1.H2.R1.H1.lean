import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s33062 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473751) (lf 7305793455477668479024) (lf 90119)) (node (lf 10805829785) (lf 8043618172535514284062) (lf 10805829785) (lf 10805829785)) (node (lf 98530627489893313900199942) (lf 1035953266137808996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958091) (lf 7969714093854136991758) (lf 1958091) (lf 1958091))) (node (node (lf 7379454317793767374980) (lf 3506559) (lf 1153040265150922822) (lf 7379454317793767374980)) (node (lf 10994520702000933650442) (lf 95665028595758) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1712209) (lf 1022431474555158548) (lf 1712209) (lf 1712209)) (node (lf 8389599349) (lf 7674701299961603538964) (lf 8389599349) (lf 8389599349))) (node (node (lf 1812127763) (lf 963872583899070522) (lf 1812127763) (lf 1812127763)) (node (lf 1482931) (lf 9372062981116543303732) (lf 1482931) (lf 1482931)) (node (lf 122609976533143) (lf 140754334122032) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089211) (lf 999917874599100438) (lf 2089211) (lf 2089211))) (node (node (lf 12550660251) (lf 125353386082400) (lf 12550660251) (lf 12550660251)) (node (lf 9224227823600260169882) (lf 1135019264605683788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 7305631306099873546252) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 882793494069411872) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204363) (lf 3375457) (lf 140752387964976) (lf 1204363)) (node (lf 15369281699) (lf 1134993975838097438) (lf 15369281699) (lf 15369281699)) (node (lf 7047028805) (lf 1144052852273938544) (lf 7047028805) (lf 7047028805)) (node (lf 1941733) (lf 999900281875922958) (lf 1941733) (lf 1941733))) (node (node (lf 9887797105876965343236) (lf 86870344859678) (lf 140752388292696) (lf 9887797105876965343236)) (node (lf 15906152589) (lf 8486340042399976734772) (lf 15906152589) (lf 15906152589)) (node (lf 14027423944) (lf 124804636835862) (lf 14027423944) (lf 14027423944)) (node (lf 8523817079) (lf 7010456384819777716246) (lf 8523817079) (lf 8523817079))) (node (node (lf 1243022086067363844) (lf 112159246368844) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 99517816152213) (lf 8043744288718243676218) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711885015) (lf 124807723843652) (lf 16711885015) (lf 16711885015)) (node (lf 141304358953151) (lf 7674638252865355120666) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 87971266199692) (lf 1035953267681312868) (lf 87971266199692) (lf 87971266199692)) (node (lf 12819325103) (lf 1135026961187029070) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 7231952416195958210572) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277089) (lf 1044923081460252704) (lf 3277089) (lf 3277089)))) (node (node (node (lf 122887) (lf 3359083) (lf 1044936275599786040) (lf 122887)) (node (lf 127005338443943) (lf 9371972897029367824414) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107537483) (lf 124803965747212) (lf 6107537483) (lf 6107537483)) (node (lf 16040911023) (lf 1153035863346249742) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938927759) (lf 918829990555516974) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122169894) (lf 981883680853704756) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 1022424878290599968) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 1153009475603660822) (lf 2039929) (lf 2039929))) (node (node (lf 10671546515) (lf 117656804573262) (lf 10671546515) (lf 10671546515)) (node (lf 16577405079) (lf 1116994970223116346) (lf 16577405079) (lf 16577405079)) (node (lf 53332555817037) (lf 140752723771472) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249059064) (lf 7674584212968361459744) (lf 17249059064) (lf 17249059064))) (node (node (lf 10551816850933027127310) (lf 136348502524016) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4228259873) (lf 9298140915524447191126) (lf 4228259873) (lf 4228259873)) (node (lf 66527500738633) (lf 8560262104693537964044) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457327) (lf 1153035864822644772) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598057) (lf 3424633) (lf 8560181070686570725444) (lf 598057)) (node (lf 7046897705) (lf 9371783754641110941742) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082885) (lf 1022431474152505358) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 7674566191972782178324) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 981883683739484212) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959233624260750) (lf 1035926877187604532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 1022413883576811558) (lf 1761367) (lf 1761367)) (node (lf 136905641107641) (lf 8560117995003019984918) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10805780631) (lf 1035945571099918422) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 1026932871938031692) (lf 12416622761) (lf 12416622761)) (node (lf 139652943757470) (lf 6493893502061884063756) (lf 139652943757470) (lf 139652943757470)) (node (lf 3178765) (lf 999895885037305888) (lf 3178765) (lf 3178765))) (node (node (lf 122608365592731) (lf 783713203023888414) (lf 122608365592731) (lf 122608365592731)) (node (lf 11953940559313576148996) (lf 9298194960918998990938) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117020816129196200) (lf 675618015605342222) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3260743) (lf 8560226090190170095654) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3227993) (lf 1153029268558086192) (lf 286731)) (node (lf 2617548835) (lf 9297996769550045495326) (lf 2617548835) (lf 2617548835)) (node (lf 963880284776317062) (lf 1117018059967430756) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056395) (lf 1153009475066789902) (lf 2056395) (lf 2056395))) (node (node (lf 1812062219) (lf 126452897726469) (lf 1153049061244076102) (lf 1812062219)) (node (lf 1400971) (lf 1035923579323858990) (lf 1400971) (lf 1400971)) (node (lf 62128917192783) (lf 1130531059751780372) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566517) (lf 1153030366190682132) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161191059) (lf 102263641866298) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 918836585008037946) (lf 1532083) (lf 1532083)) (node (lf 9076798002144061571222) (lf 1022431476971077688) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020088513050675347548) (lf 1044917583902113814) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12550627467) (lf 7516979205) (lf 12550627467) (lf 12550627467)) (node (lf 1024053) (lf 1035940071998275660) (lf 1024053) (lf 1024053)) (node (lf 134705812644005) (lf 8560009903114404757516) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277079) (lf 999907979665391648) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1153025970560024632) (lf 1597587)) (node (lf 125906229469349) (lf 9298122870339612098590) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490512069) (lf 1022399588180606988) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 855762000700489742) (lf 1957999) (lf 1957999))) (node (node (lf 13758472331) (lf 1035914784774340638) (lf 140753059430504) (lf 13758472331)) (node (lf 129754184630412) (lf 9371783757939645825076) (lf 129754184630412) (lf 129754184630412)) (node (lf 14027391120) (lf 1022413882771505178) (lf 14027391120) (lf 14027391120)) (node (lf 8523800663) (lf 6051252714582900473878) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147925139) (lf 112159246516300) (lf 12147925139) (lf 12147925139)) (node (lf 1098979476296319140) (lf 963872582355566650) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1794139) (lf 1022431477910601798) (lf 1794139) (lf 1794139)) (node (lf 140204310257855) (lf 999903581216161818) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10738630796) (lf 1135032459349426276) (lf 10738630796) (lf 10738630796)) (node (lf 140200551866543) (lf 139646433230926) (lf 140200551866543) (lf 140200551866543)) (node (lf 8781695141208057757862) (lf 8560117989505461846028) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227941) (lf 6789194542823244169252) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1171591) (lf 3285391) (lf 1153030369009254462) (lf 1171591)) (node (lf 15503581351) (lf 1134993975838375966) (lf 15503581351) (lf 15503581351)) (node (lf 13758980235) (lf 1022398488803180558) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510992432) (lf 122055320895502) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 783705509597364358) (lf 95666572099630) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524510351) (lf 98963563331636) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564352149) (lf 124805307924512) (lf 14564352149) (lf 14564352149)) (node (lf 13872496543863466033208) (lf 747680007689912342) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1253401) (lf 125353251864654) (lf 1253401) (lf 1253401)) (node (lf 12819161239) (lf 9150611983537613340730) (lf 12819161239) (lf 12819161239)) (node (lf 1567305453124927564) (lf 140752723837016) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 3260675) (lf 6789149504627947126816) (lf 3260675) (lf 3260675))) (node (node (lf 122606352326811) (lf 139647037456496) (lf 122606352326811) (lf 122606352326811)) (node (lf 3825606689) (lf 1035945569556414550) (lf 3825606689) (lf 3825606689)) (node (lf 108807751488355205487591464) (lf 1153049057351761932) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277113) (lf 6789194543922755797030) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384583) (lf 3219847) (lf 1153035866970128452) (lf 1384583)) (node (lf 15637749927) (lf 9298077843139431333934) (lf 15637749927) (lf 15637749927)) (node (lf 936861435992506508) (lf 1044959917650018318) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007251) (lf 7674584206371291693076) (lf 2007251) (lf 2007251))) (node (node (lf 11879456911) (lf 98965106982964) (lf 11879456911) (lf 11879456911)) (node (lf 7583703087) (lf 1144013269855109172) (lf 7583703087) (lf 7583703087)) (node (lf 12618104419557713788950) (lf 1022431475763118118) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 136904835801273) (lf 999903580947726358) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416393365) (lf 1144031962022789206) (lf 12416393365) (lf 12416393365)) (node (lf 16711622809) (lf 1144026463994495052) (lf 16711622809) (lf 16711622809)) (node (lf 53332555735073) (lf 7231790286609372577804) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326221) (lf 7231952427191074488352) (lf 3326221) (lf 3326221))) (node (node (lf 122608365592719) (lf 6862999530218191224862) (lf 122608365592719) (lf 122608365592719)) (node (lf 13758931139) (lf 9372081016405773746266) (lf 13758931139) (lf 13758931139)) (node (lf 892971) (lf 7010456380421731205134) (lf 892971) (lf 892971)) (node (lf 3457357) (lf 140748629180454) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 1153030368069730352) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 918821191845249054) (lf 12013838499) (lf 12013838499)) (node (lf 1035945575395639430) (lf 9372081021903331885156) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584194661) (lf 7305658328797149446158) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403045515) (lf 837756401169678366) (lf 122059750080592) (lf 10403045515)) (node (lf 12550758563) (lf 9372062977818008420398) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192781) (lf 1022405086409916438) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040053) (lf 8560262109091584475156) (lf 2040053) (lf 2040053))) (node (node (lf 12013756563) (lf 1035930177937129530) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 9298077849736501100602) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 1022424880303865918) (lf 1777753) (lf 1777753)) (node (lf 139105000128748) (lf 6051252716781923729434) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 102815008776331) (lf 136348502524000) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341883) (lf 9298276018015710412876) (lf 8523341883) (lf 8523341883)) (node (lf 9003056068993060733092) (lf 8560027917512914272268) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195163) (lf 936836689597956128) (lf 3195163) (lf 3195163)))) (node (node (node (lf 172037) (lf 3457381) (lf 8560172056890246201400) (lf 172037)) (node (lf 56628003282983) (lf 9298140884738121613342) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027399365) (lf 1022408384273760268) (lf 14027399365) (lf 14027399365)) (node (lf 7584210991) (lf 1153029266276384782) (lf 7584210991) (lf 7584210991))) (node (node (lf 1679501) (lf 1116979578067157022) (lf 1679501) (lf 1679501)) (node (lf 26941189349391) (lf 918833286473154612) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107586627) (lf 1022431474957811738) (lf 6107586627) (lf 6107586627)) (node (lf 16712130775) (lf 7010483406417541988374) (lf 16712130775) (lf 16712130775))) (node (node (lf 1482901) (lf 1035940073541779532) (lf 1482901) (lf 1482901)) (node (lf 1098979476296204436) (lf 8412697184591615311930) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12765696388194831515674) (lf 140752723689542) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445881521099733975230) (lf 140747823874074) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 34636831121435) (lf 1144039658738401380) (lf 34636831121435) (lf 34636831121435)) (node (lf 17114325151) (lf 1117019159478976590) (lf 17114325151) (lf 17114325151)) (node (lf 62129454243941) (lf 1153029266142167052) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211559) (lf 7674674287159932289060) (lf 3211559) (lf 3211559)))) (node (node (node (lf 139271) (lf 3457393) (lf 8560226103384309628990) (lf 139271)) (node (lf 3288670247) (lf 810743595673223214) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140421) (lf 1022407284896333838) (lf 51132727140421) (lf 51132727140421)) (node (lf 974965) (lf 5903633724897170210836) (lf 974965) (lf 974965))) (node (node (lf 1140973581) (lf 1116988374160179246) (lf 1140973581) (lf 1140973581)) (node (lf 131404458762415) (lf 9150548929844295155764) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443449493) (lf 1022408385884373028) (lf 16443449493) (lf 16443449493)) (node (lf 136905775456473) (lf 7674638250666331865110) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972893719) (lf 8926396494) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974287270038) (lf 9298194943326812946490) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 140202699612375) (lf 17181925468) (lf 140202699612375) (lf 140202699612375)) (node (lf 3547567) (lf 8560036935707285307424) (lf 3547567) (lf 3547567))) (node (node (lf 105014166282383) (lf 1144052852273938437) (lf 105014166282383) (lf 105014166282383)) (node (lf 13356277955) (lf 9372062999808240975958) (lf 13356277955) (lf 13356277955)) (node (lf 136904835915977) (lf 1153002877996924942) (lf 136904835915977) (lf 136904835915977)) (node (lf 3350935) (lf 7674674288259443916838) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384581) (lf 3441021) (lf 140752388128836) (lf 1384581)) (node (lf 12416589993) (lf 1135002771931119662) (lf 12416589993) (lf 12416589993)) (node (lf 1062963875027648652) (lf 1022405086275698708) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023603) (lf 7674638249566820237332) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 1116991671687872519) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795094032) (lf 1035926877858742324) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110881991) (lf 140752723427366) (lf 122610110881991) (lf 122610110881991)) (node (lf 9187586568371679461560) (lf 7674737329858134196246) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14564139161) (lf 1035947770123173978) (lf 14564139161) (lf 14564139161)) (node (lf 4228341787) (lf 8486484170782192386124) (lf 4228341787) (lf 4228341787)) (node (lf 1585320401323032608) (lf 6493929530858903093260) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3260687) (lf 1153022670414479392) (lf 3260687) (lf 3260687))) (node (node (lf 8191210140077751713934) (lf 810734800788160542) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15369576645) (lf 1144039658134208608) (lf 15369576645) (lf 15369576645)) (node (lf 109412288176133264657432618) (lf 6051252710184853962766) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457359) (lf 7231952435987167510576) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3195229) (lf 1153035865627951152) (lf 1138823)) (node (lf 10773132748219717271556) (lf 86867861684254) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5973286983) (lf 9298276032309361573990) (lf 5973286983) (lf 5973286983)) (node (lf 7315693645) (lf 999895883829346318) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624369291) (lf 963857190602063902) (lf 140752388227152) (lf 13624369291)) (node (lf 11476967565) (lf 7896044232040197341236) (lf 11476967565) (lf 11476967565)) (node (lf 101553310987325458780586000) (lf 1022418280549646358) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980549813) (lf 140752387735572) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182836929063844724740) (lf 1135009369000722437) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825639445) (lf 1035930175722340410) (lf 3825639445) (lf 3825639445)) (node (lf 12691792317210438467608) (lf 140754334236734) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1720444884832141374) (lf 999887088541499418) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10805797005) (lf 138547525812320) (lf 10805797005) (lf 10805797005)) (node (lf 34638576082975) (lf 1117010363385823310) (lf 34638576082975) (lf 34638576082975)) (node (lf 108203214782563847118798918) (lf 7674638245168773726220) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490079) (lf 999917875270189088) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1220741) (lf 3457383) (lf 999913478834225208) (lf 1220741)) (node (lf 10847144904496058220550) (lf 1134993975838244894) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638077641) (lf 1022424876948422668) (lf 15638077641) (lf 15638077641)) (node (lf 8523735119) (lf 7969930266636251168782) (lf 8523735119) (lf 8523735119))) (node (node (lf 81604190059559036492267526) (lf 1134993976576671774) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 25841409253391) (lf 9150503893848021368884) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728707) (lf 1022408385615937568) (lf 1728707) (lf 1728707)) (node (lf 2089207) (lf 7969714098252183502870) (lf 2089207) (lf 2089207))) (node (node (lf 10256524826167014998022) (lf 1135019265209892940) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819308711) (lf 9298140900131284402234) (lf 12819308711) (lf 12819308711)) (node (lf 1126021967331868826) (lf 124809469624400) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304291885304) (lf 6493992592248802672672) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 17044242358287) (lf 1135033558995271782) (lf 17044242358287) (lf 17044242358287)) (node (lf 516145) (lf 138546787516494) (lf 516145) (lf 516145)) (node (lf 66527500755017) (lf 999913475881435148) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326247) (lf 1153025969217847332) (lf 3326247) (lf 3326247)))) (node (node (node (lf 335889) (lf 3391859) (lf 122058542121022) (lf 335889)) (node (lf 3825541157) (lf 9297969756748374245422) (lf 3825541157) (lf 3825541157)) (node (lf 51132458639373) (lf 1022421578547707918) (lf 51132458639373) (lf 51132458639373)) (node (lf 974947) (lf 6051252713483388846100) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 837768495797583924) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 9150566944242804670516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134154915823764) (lf 1022431475628900388) (lf 134154915823764) (lf 134154915823764)) (node (lf 141303956283609) (lf 7231952421693516349462) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3825475609) (lf 138547525812302) (lf 3825475609) (lf 3825475609)) (node (lf 1515577) (lf 1144016568390123578) (lf 1515577) (lf 1515577)) (node (lf 139652943790294) (lf 17181925598) (lf 139652943790294) (lf 139652943790294)) (node (lf 3227913) (lf 7231916398394055458848) (lf 3227913) (lf 3227913))) (node (node (lf 105014032031895) (lf 6862972508620426952734) (lf 105014032031895) (lf 105014032031895)) (node (lf 8338874188302428700867) (lf 1144034160576036954) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1117020816129425608) (lf 7010438366023221690382) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3260741) (lf 7674701309857208188966) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1646737) (lf 3383707) (lf 999913479773749318) (lf 1646737)) (node (lf 1400875) (lf 981880383795314734) (lf 1400875) (lf 1400875)) (node (lf 12322785372643846045710) (lf 1022418280415428628) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1859763) (lf 7674674278363839266836) (lf 1859763) (lf 1859763))) (node (node (lf 7674638256168252850316) (lf 918836587625283642) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1466419) (lf 1116991671688364084) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 1022431476434206768) (lf 122609976631495) (lf 122609976631495)) (node (lf 1040507) (lf 936831192039817238) (lf 1040507) (lf 1040507))) (node (node (lf 10404224882845061103626) (lf 1144034161046044762) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1126004372998078634) (lf 9371927886321861476428) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876195) (lf 6051252709085342334988) (lf 1876195) (lf 1876195)) (node (lf 3195157) (lf 855771896305139744) (lf 3195157) (lf 3195157))) (node (node (lf 6509830175) (lf 9371756724247253647390) (lf 6509830175) (lf 6509830175)) (node (lf 47834058006599) (lf 138546787516512) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941707) (lf 7010483402019495477262) (lf 1941707) (lf 1941707)) (node (lf 3211601) (lf 8560118009296671146032) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155655) (lf 3490135) (lf 7674728336952530599984) (lf 155655)) (node (lf 10805829777) (lf 837756398552432670) (lf 10805829777) (lf 10805829777)) (node (lf 98531217785703672605851654) (lf 9150621013826612281444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958059) (lf 720654011879129102) (lf 1958059) (lf 1958059))) (node (node (lf 1138699) (lf 3539327) (lf 122059078991942) (lf 1138699)) (node (lf 1433771) (lf 1135002771931267118) (lf 1433771) (lf 1433771)) (node (lf 44535523156041) (lf 124804502618132) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121131109) (lf 8560145015501272629268) (lf 8121131109) (lf 8121131109))) (node (node (lf 10134659219) (lf 981886982408585274) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 9372080995515052818484) (lf 12550840499) (lf 12550840499)) (node (lf 135804116066455) (lf 1022421581366280248) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056411) (lf 8560262110191096102934) (lf 2056411) (lf 2056411))) (node (node (lf 14698143899) (lf 126452763508832) (lf 14698143899) (lf 14698143899)) (node (lf 483381) (lf 1144026463994642508) (lf 483381) (lf 483381)) (node (lf 57731139018789) (lf 7674566187574735667212) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162391) (lf 8560172043696106668064) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3408225) (lf 1153049059767681072) (lf 1335435)) (node (lf 125906229436579) (lf 8043744273325080887326) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352521) (lf 9372081032898448162936) (lf 5973352521) (lf 5973352521)) (node (lf 16980484301) (lf 8560117990604973473806) (lf 16980484301) (lf 16980484301))) (node (node (lf 1207006482449645572) (lf 86870479077406) (lf 1153049062452035672) (lf 1207006482449645572)) (node (lf 96768433094796) (lf 837768494254080052) (lf 96768433094796) (lf 96768433094796)) (node (lf 114912656949392) (lf 1044959918186889238) (lf 114912656949392) (lf 114912656949392)) (node (lf 8121147495) (lf 7674539171474529533974) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268876947) (lf 963882479503720524) (lf 10268876947) (lf 10268876947)) (node (lf 101716973625493) (lf 963872581281824826) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711885001) (lf 124809469526084) (lf 16711885001) (lf 16711885001)) (node (lf 141304358887647) (lf 1153018271965249562) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10738679956) (lf 125351842578439) (lf 10738679956) (lf 10738679956)) (node (lf 12819325087) (lf 125351037239374) (lf 12819325087) (lf 12819325087)) (node (lf 135805189808295) (lf 7305739392490930634764) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326241) (lf 140748226527264) (lf 3326241) (lf 3326241)))) (node (node (node (lf 188423) (lf 3391851) (lf 1044957171689521208) (lf 188423)) (node (lf 15503532199) (lf 1035914783230836766) (lf 15503532199) (lf 15503532199)) (node (lf 6107553867) (lf 124809469067276) (lf 6107553867) (lf 6107553867)) (node (lf 17114718383) (lf 972855591012335630) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938911371) (lf 95666571952174) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122169870) (lf 98962489589812) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698569923) (lf 1022425977802244128) (lf 14698569923) (lf 14698569923)) (node (lf 66527500640313) (lf 6789140491931134230550) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642899) (lf 119855827861582) (lf 14429642899) (lf 14429642899)) (node (lf 12819259559) (lf 1135009369001033786) (lf 12819259559) (lf 12819259559)) (node (lf 68725987057755) (lf 140751448006736) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249042680) (lf 738678305993293856) (lf 17249042680) (lf 17249042680))) (node (node (lf 88521357615255) (lf 138547391594608) (lf 88521357615255) (lf 88521357615255)) (node (lf 466993) (lf 1035945568885276758) (lf 466993) (lf 466993)) (node (lf 66528037642313) (lf 122055186677772) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506479) (lf 1044925280483508260) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79791760605869320014184452) (lf 3449251) (lf 1153030369411907652) (lf 79791760605869320014184452)) (node (lf 11342766245) (lf 918829986730311726) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323589) (lf 1022435872199081998) (lf 130306155323589) (lf 130306155323589)) (node (lf 111830139851395718072385586) (lf 8560009907512451268628) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436219409) (lf 981883683873701940) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 98963563479092) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1022421580158320678) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956185305) (lf 1153022669743390742) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416393367) (lf 117656804786262) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 112157702864972) (lf 12416622745) (lf 12416622745)) (node (lf 1144036915530088606) (lf 7674485122781442850828) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3195149) (lf 8560081971703559094304) (lf 3195149) (lf 3195149))) (node (node (lf 105014031999119) (lf 8486285987109820284958) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953940561512800755716) (lf 1117012562409291866) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1117020815994978472) (lf 999881590177972238) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3342663) (lf 1153035864956862502) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548875) (lf 3277145) (lf 7674737344151785357360) (lf 548875)) (node (lf 2886000675) (lf 9371783745845017919518) (lf 2886000675) (lf 2886000675)) (node (lf 1035937878814244998) (lf 1135032458745348196) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056363) (lf 6789140487533087719438) (lf 2056363) (lf 2056363))) (node (node (lf 2885804043) (lf 9060614149) (lf 972891874896052304) (lf 2885804043)) (node (lf 11745452195) (lf 9298194936729743179822) (lf 11745452195) (lf 11745452195)) (node (lf 53331750412305) (lf 140752723279892) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852564533) (lf 7969930269934786052116) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403111059) (lf 1026922978548154426) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 8486421110491804434490) (lf 1466531) (lf 1466531)) (node (lf 9076770979996205891734) (lf 124806918537272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609606975724) (lf 140747555438614) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698111115) (lf 7516979207) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 9298194953222417596492) (lf 1564735) (lf 1564735)) (node (lf 128108474179749) (lf 1153009474932572172) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293463) (lf 8560181050895361425440) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597603) (lf 3514795) (lf 7305793459875714990136) (lf 1597603)) (node (lf 15369412773) (lf 9371909846634584522782) (lf 15369412773) (lf 15369412773)) (node (lf 14027399367) (lf 1022401787203895308) (lf 14027399367) (lf 14027399367)) (node (lf 7584211047) (lf 999903580410855438) (lf 7584211047) (lf 7584211047))) (node (node (lf 13758472331) (lf 86870344990750) (lf 13758472331) (lf 13758472331)) (node (lf 129753781928076) (lf 918833285265195060) (lf 129753781928076) (lf 129753781928076)) (node (lf 114912656949392) (lf 1022418280818081818) (lf 114912656949392) (lf 114912656949392)) (node (lf 7986798679) (lf 6125039690877872898070) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147957909) (lf 1026932874152804428) (lf 12147957909) (lf 12147957909)) (node (lf 1098979476296319124) (lf 9150548933142830039098) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12765696388745191374922) (lf 124807858061382) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 140203773386943) (lf 1153025968546758682) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1302559) (lf 1135032459483644004) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 1117018059967332430) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076843046387410583718) (lf 1153022669072302092) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260709) (lf 8560081973902582349860) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1237127) (lf 3375473) (lf 7969930293024530235454) (lf 1237127)) (node (lf 8486285992611741450374) (lf 9298275992726942973982) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698504387) (lf 1022399588314824718) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510795824) (lf 140747018567694) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 783713206245908614) (lf 1035923580867362862) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 105015240155303) (lf 1116991671688085556) (lf 105015240155303) (lf 105015240155303)) (node (lf 14161584277) (lf 124809469231136) (lf 14161584277) (lf 14161584277)) (node (lf 141303956300009) (lf 1153012774138593302) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1677910037) (lf 125353386082382) (lf 1677910037) (lf 1677910037)) (node (lf 16577257623) (lf 9298185936127558189114) (lf 16577257623) (lf 16577257623)) (node (lf 12839492374438441861196) (lf 15235530844) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3293443) (lf 7305658338692754096160) (lf 3293443) (lf 3293443))) (node (node (lf 88521357582479) (lf 1135043454599921784) (lf 88521357582479) (lf 88521357582479)) (node (lf 1441185969377509408) (lf 9298194958719975735382) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 108807751488355205353373736) (lf 5903624714399380570126) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309881) (lf 8560081975002093977638) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646727) (lf 3375485) (lf 1153040265016705092) (lf 1646727)) (node (lf 11879653541) (lf 95663954706478) (lf 11879653541) (lf 11879653541)) (node (lf 8707800064226900869260) (lf 140752723230734) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007219) (lf 8560027921910960783380) (lf 2007219) (lf 2007219))) (node (node (lf 14026940559) (lf 1026919677798285319) (lf 14026940559) (lf 14026940559)) (node (lf 62125695688721) (lf 8486529193584326639668) (lf 62125695688721) (lf 62125695688721)) (node (lf 12618104419007622332438) (lf 124805710577702) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9445854497302812360920) (lf 1153025968278323222) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14563877013) (lf 1144031962157006934) (lf 14563877013) (lf 14563877013)) (node (lf 1116994424494424216) (lf 963882476886474828) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332287299617) (lf 7674512144379207122956) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162383) (lf 7674674284960909033504) (lf 3162383) (lf 3162383))) (node (node (lf 7010483411371519295630) (lf 7527082316872943042590) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 125907840311491) (lf 1035953265466703968) (lf 125907840311491) (lf 125907840311491)) (node (lf 909387) (lf 7674539167076483022862) (lf 909387) (lf 909387)) (node (lf 3359055) (lf 140752387883046) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 936845485690978352) (lf 1138821)) (node (lf 8338730055520019054755) (lf 8412634118803669221406) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1117019159479058534) (lf 1646665) (lf 1646665)) (node (lf 8389533805) (lf 7674593210272011567118) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476787339) (lf 918821194462494750) (lf 1044949469739319376) (lf 11476787339)) (node (lf 12550758539) (lf 9372080992216517935150) (lf 12550758539) (lf 12550758539)) (node (lf 62127843418129) (lf 1022407285433204758) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712114357) (lf 1044916484390486036) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161240211) (lf 102263507779642) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 963872580610670650) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 936853182742134846) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089087) (lf 6789122479731647971354) (lf 2089087) (lf 2089087))) (node (node (lf 120409073901723) (lf 138546787385349) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228243487) (lf 9372081008709192351820) (lf 4228243487) (lf 4228243487)) (node (lf 9003074083391570215076) (lf 6789194529629104635916) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244315) (lf 999913477223612448) (lf 3244315) (lf 3244315)))) (node (node (node (lf 303109) (lf 3359079) (lf 7674737348549831868472) (lf 303109)) (node (lf 56628003266595) (lf 9371927861033094037534) (lf 56628003266595) (lf 56628003266595)) (node (lf 14564270277) (lf 1022413881831981068) (lf 14564270277) (lf 14564270277)) (node (lf 8523735143) (lf 7674737325460087685134) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171471) (lf 1134993975837704197) (lf 1171471) (lf 1171471)) (node (lf 34637904994343) (lf 8412634130898297126964) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107586579) (lf 124804905271322) (lf 6107586579) (lf 6107586579)) (node (lf 2040055) (lf 7231844335302459260950) (lf 2040055) (lf 2040055))) (node (node (lf 1237015) (lf 112159246647372) (lf 1237015) (lf 1237015)) (node (lf 12819308723) (lf 8486484160886587736122) (lf 12819308723) (lf 12819308723)) (node (lf 122610245066907) (lf 1022435876628267088) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445881521099197104318) (lf 140752387784730) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 18144022421519) (lf 126451354222599) (lf 18144022421519) (lf 18144022421519)) (node (lf 140200551768223) (lf 1135033558256894030) (lf 140200551768223) (lf 140200551768223)) (node (lf 66527500755045) (lf 1153030365653811212) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227943) (lf 828752497564123172) (lf 3227943) (lf 3227943)))) (node (node (node (lf 204807) (lf 3482023) (lf 1153035866567475262) (lf 204807)) (node (lf 3825541159) (lf 8043591159733843034158) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 1022408384407977998) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007733) (lf 6789077440436839301140) (lf 1007733) (lf 1007733))) (node (node (lf 2214731791) (lf 1135002772669693998) (lf 2214731791) (lf 2214731791)) (node (lf 131403519221903) (lf 9298122882434240004148) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443285653) (lf 1022418281489170468) (lf 16443285653) (lf 16443285653)) (node (lf 136905775456441) (lf 999895884366217238) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214797333) (lf 9060614222) (lf 2214797333) (lf 2214797333)) (node (lf 1107986675349635222) (lf 9371981919621785370682) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610245099679) (lf 127558584352872) (lf 122610245099679) (lf 122610245099679)) (node (lf 3383707) (lf 1153012774809681952) (lf 3383707) (lf 3383707))) (node (node (lf 122606352326799) (lf 1144052852743716988) (lf 122606352326799) (lf 122606352326799)) (node (lf 13624713411) (lf 1026940568519573594) (lf 13624713411) (lf 13624713411)) (node (lf 136904835915945) (lf 5682272792713718054926) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522881) (lf 828753597075750950) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1646725) (lf 3473789) (lf 1153049061109858372) (lf 1646725)) (node (lf 15637815465) (lf 963865984212058158) (lf 15637815465) (lf 15637815465)) (node (lf 44535523106831) (lf 1022407285298987028) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056419) (lf 999895884231999508) (lf 2056419) (lf 2056419))) (node (node (lf 11879587985) (lf 1116991672695062580) (lf 11879587985) (lf 11879587985)) (node (lf 11879702697) (lf 9150620987438333214772) (lf 11879702697) (lf 11879702697)) (node (lf 135804653084887) (lf 1022418282294476848) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445854497302006923448) (lf 999907978994302998) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1269787) (lf 119855828041818) (lf 1269787) (lf 1269787)) (node (lf 3959775259) (lf 981896876469731404) (lf 3959775259) (lf 3959775259)) (node (lf 1585320401054597152) (lf 6789077436038792790028) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293455) (lf 7305766425083811184672) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 8412526032412612132894) (lf 1318945) (lf 1318945)) (node (lf 15369609413) (lf 126451354222688) (lf 15369609413) (lf 15369609413)) (node (lf 1958125) (lf 6125039686479826386958) (lf 1958125) (lf 1958125)) (node (lf 3490127) (lf 7674674293757002055728) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204359) (lf 3244381) (lf 1153040263674527792) (lf 1204359)) (node (lf 10773348921001831055364) (lf 1035914782559551518) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047028807) (lf 9372063008604333998182) (lf 7047028807) (lf 7047028807)) (node (lf 8389501005) (lf 1153018271159943182) (lf 8389501005) (lf 8389501005))) (node (node (lf 7453250302387237781643) (lf 963857190736281630) (lf 1153049061915164752) (lf 7453250302387237781643)) (node (lf 11879620749) (lf 8043618184630142189620) (lf 11879620749) (lf 11879620749)) (node (lf 101553901283135817486237712) (lf 1022424877619511318) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007269) (lf 1153049057888632852) (lf 2007269) (lf 2007269))) (node (node (lf 1243006692703223812) (lf 1135009369000722439) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 31339638464533) (lf 102262098214970) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900403601495359512) (lf 1022425980218163268) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1720444884832075838) (lf 1153009475872096282) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10403094669) (lf 139646903238752) (lf 10403094669) (lf 10403094669)) (node (lf 69823216705583) (lf 1135024762163740750) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798886) (lf 792710506405560332) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178785) (lf 8560262115688654241824) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1351813) (lf 3506535) (lf 8560226100085774745656) (lf 1351813)) (node (lf 10847144907794660253702) (lf 8486529181489698734110) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15638143177) (lf 1022425976460066828) (lf 15638143177) (lf 15638143177)) (node (lf 8523735087) (lf 936826793993306126) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370651179753903570950) (lf 1144001175697211422) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34637770743823) (lf 9298077846437966217268) (lf 34637770743823) (lf 34637770743823)) (node (lf 1728659) (lf 1022413883174158368) (lf 1728659) (lf 1728659)) (node (lf 16577781975) (lf 720658409925640214) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517438318590189256710) (lf 1135019265344110668) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819308695) (lf 9371927876426256826426) (lf 12819308695) (lf 12819308695)) (node (lf 1126021967331803290) (lf 1044959922079203408) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304291885304) (lf 6789140497428692369440) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 34636696870935) (lf 1144040758115811430) (lf 34636696870935) (lf 34636696870935)) (node (lf 516129) (lf 139646433361998) (lf 516129) (lf 516129)) (node (lf 66528037642341) (lf 8560226075896518934540) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244331) (lf 8560172045895129923620) (lf 3244331) (lf 3244331)))) (node (node (node (lf 598033) (lf 3424627) (lf 140750239793214) (lf 598033)) (node (lf 7046766629) (lf 8486340039101441851438) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947140) (lf 1022424877082640398) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974931) (lf 6493974571253223391252) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 918833289090400308) (lf 3288473613) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 9298140896832749518900) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098997070428668052) (lf 124805576359972) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 141303956283577) (lf 7674674279463350894614) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5972959257) (lf 139647037456462) (lf 5972959257) (lf 5972959257)) (node (lf 3825639449) (lf 9298276008120105762874) (lf 3825639449) (lf 3825639449)) (node (lf 122610177982622) (lf 140753059471464) (lf 122610177982622) (lf 122610177982622)) (node (lf 3260681) (lf 7305703374689027883040) (lf 3260681) (lf 3260681))) (node (node (lf 122606218076311) (lf 7527055295275178770462) (lf 122606218076311) (lf 122606218076311)) (node (lf 1613893) (lf 8486529214475047567450) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425576) (lf 7231799294908138962958) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3293509) (lf 1153025969352065062) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384601) (lf 3408255) (lf 8560226107782356140102) (lf 1384601)) (node (lf 3154468899) (lf 9298140893534214635566) (lf 3154468899) (lf 3154468899)) (node (lf 100949364581849158054887438) (lf 1022421578950361108) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1728691) (lf 828743701471100948) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 102263507501114) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 1135006070466281524) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631447) (lf 124806381666352) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007707) (lf 999913476552523798) (lf 1007707) (lf 1007707))) (node (node (lf 10404368998033136959498) (lf 1144034161180262490) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1126004372998078618) (lf 1026932871938179148) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892579) (lf 6493974566855176880140) (lf 1892579) (lf 1892579)) (node (lf 3227925) (lf 1153025968949411872) (lf 3227925) (lf 3227925))) (node (node (lf 6509830169) (lf 7527109338470707314718) (lf 6509830169) (lf 6509830169)) (node (lf 47834057990211) (lf 139646433362016) (lf 47834057990211) (lf 47834057990211)) (node (lf 1941675) (lf 7231844330904412749838) (lf 1941675) (lf 1941675)) (node (lf 3244369) (lf 1153022671488221232) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548871) (lf 3178841) (lf 882802290162434096) (lf 548871)) (node (lf 88521290481808) (lf 8486340030305348829214) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217821732469624815622) (lf 9298194966416557129828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859787) (lf 999887087736193038) (lf 1859787) (lf 1859787))) (node (node (lf 1006739467) (lf 98965106622469) (lf 140750776664134) (lf 1006739467)) (node (lf 1400995) (lf 1026916380069101614) (lf 1400995) (lf 1400995)) (node (lf 53331750412365) (lf 124809469132820) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121131061) (lf 1153025968144105492) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403094675) (lf 102261024309253) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 918836583800078394) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571270) (lf 1022424879901212728) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056379) (lf 1153040261929697302) (lf 2056379) (lf 2056379))) (node (node (lf 12550627475) (lf 126450683084807) (lf 12550627475) (lf 12550627475)) (node (lf 1024059) (lf 8486529206778466173004) (lf 1024059) (lf 1024059)) (node (lf 107598678076773038304280644) (lf 7969714092754625363980) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211543) (lf 7674737335355692335136) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3440993) (lf 7674701319752812838968) (lf 1597579)) (node (lf 12148088997) (lf 8412679154799943008286) (lf 12148088997) (lf 12148088997)) (node (lf 7047094345) (lf 1022395190134030348) (lf 7047094345) (lf 7047094345)) (node (lf 2072813) (lf 1153022669206519822) (lf 2072813) (lf 2072813))) (node (node (lf 1207006482650996740) (lf 1026907585385365534) (lf 17181687900) (lf 1207006482650996740)) (node (lf 129754184630436) (lf 9150422829054728552500) (lf 129754184630436) (lf 129754184630436)) (node (lf 114912656949392) (lf 140754333909014) (lf 114912656949392) (lf 114912656949392)) (node (lf 8121147479) (lf 999883789738131478) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147925139) (lf 981896878013235276) (lf 12147925139) (lf 12147925139)) (node (lf 134702591025317) (lf 8412679170193105797178) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711884953) (lf 1044959921273897028) (lf 16711884953) (lf 16711884953)) (node (lf 141304358887615) (lf 7674674281662374150170) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10738679948) (lf 1117018060839911524) (lf 10738679948) (lf 10738679948)) (node (lf 17114325179) (lf 7516979278) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394310) (lf 7674674273965792755724) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178789) (lf 140752387833888) (lf 3178789) (lf 3178789)))) (node (node (node (lf 319495) (lf 3457387) (lf 140752388030520) (lf 319495)) (node (lf 11745419427) (lf 9150620975343705309214) (lf 11745419427) (lf 11745419427)) (node (lf 13758980291) (lf 1044959917515800588) (lf 13758980291) (lf 13758980291)) (node (lf 62129454063665) (lf 999917874062229518) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6420178585566483398790) (lf 963865986829303854) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943850287122137102) (lf 1026919677798498356) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698569875) (lf 1022431475360464928) (lf 14698569875) (lf 14698569875)) (node (lf 13872496543863466164312) (lf 8560027923010472411158) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14429708439) (lf 8926265422) (lf 14429708439) (lf 14429708439)) (node (lf 12819259543) (lf 8486529196882861523002) (lf 12819259543) (lf 12819259543)) (node (lf 68725718605901) (lf 140754334384208) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162371) (lf 8560027928508030550048) (lf 3162371) (lf 3162371))) (node (node (lf 88521357615247) (lf 138547525812336) (lf 88521357615247) (lf 88521357615247)) (node (lf 466977) (lf 1135024762163822678) (lf 466977) (lf 466977)) (node (lf 66528037642281) (lf 140746884349964) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522863) (lf 140752387866660) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1187975) (lf 3506553) (lf 999913479639531588) (lf 1187975)) (node (lf 11879653543) (lf 8043699246124900122670) (lf 11879653543) (lf 11879653543)) (node (lf 114912724033677) (lf 124804099964942) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 1153009475469443092) (lf 2023669) (lf 2023669))) (node (node (lf 9731956877) (lf 98962489376773) (lf 9731956877) (lf 9731956877)) (node (lf 3288719401) (lf 1116991671688233012) (lf 3288719401) (lf 3288719401)) (node (lf 47834326425623) (lf 1022424878693253158) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956185273) (lf 7674701301061115166742) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14563877015) (lf 1135024762768031830) (lf 14563877015) (lf 14563877015)) (node (lf 16711622837) (lf 1117004865827618892) (lf 16711622837) (lf 16711622837)) (node (lf 53332555800657) (lf 1152999579327774732) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244301) (lf 1153018272367902752) (lf 3244301) (lf 3244301))) (node (node (lf 122606218043535) (lf 9297942726354516951070) (lf 122606218043535) (lf 122606218043535)) (node (lf 13490495683) (lf 1135026961187209306) (lf 13490495683) (lf 13490495683)) (node (lf 909421) (lf 1153003977508569102) (lf 909421) (lf 909421)) (node (lf 3375437) (lf 1153040263003439142) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 286739) (lf 3342681) (lf 999907980739133488) (lf 286739)) (node (lf 11208532131) (lf 918821190637289502) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 9298276031209849946212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 8560027918612425900046) (lf 1663147) (lf 1663147))) (node (node (lf 9597722763) (lf 783713205641134110) (lf 999917878491414608) (lf 9597722763)) (node (lf 12550791339) (lf 1135002771931398190) (lf 12550791339) (lf 12550791339)) (node (lf 62127843434513) (lf 140754333892628) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980582645) (lf 8560226080294565445652) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013723795) (lf 1026922978682372154) (lf 12013723795) (lf 12013723795)) (node (lf 1466515) (lf 918836586081779770) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061472918) (lf 1044959920468590648) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609606975724) (lf 140752387751958) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698373275) (lf 9060614240) (lf 14698373275) (lf 14698373275)) (node (lf 4228341807) (lf 1135019264605814860) (lf 4228341807) (lf 4228341807)) (node (lf 9003074085041039229124) (lf 6789140486433576091660) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326231) (lf 1153030366995988512) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 7674728341350577111096) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 981871586628550686) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270279) (lf 1022405085738827788) (lf 14564270279) (lf 14564270279)) (node (lf 8523751535) (lf 1153025967741452302) (lf 8523751535) (lf 8523751535))) (node (node (lf 1187981) (lf 86870479208478) (lf 1187981) (lf 1187981)) (node (lf 129754184581260) (lf 7896125296833490157620) (lf 129754184581260) (lf 129754184581260)) (node (lf 1728595) (lf 1022424877887946778) (lf 1728595) (lf 1728595)) (node (lf 17114800375) (lf 6493974572352735019030) (lf 17114800375) (lf 17114800375))) (node (node (lf 1253525) (lf 1026932874287022156) (lf 1253525) (lf 1253525)) (node (lf 9002839869819446395028) (lf 9298122885732774887482) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696388745191374874) (lf 124809469542470) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9445881521099734106334) (lf 999913476820959258) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 18144022454295) (lf 1144039658604183652) (lf 18144022454295) (lf 18144022454295)) (node (lf 12819226783) (lf 1135032458745249870) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 1153025967607234572) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 1153018272636338212) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1368199) (lf 3408241) (lf 936853182272372798) (lf 1368199)) (node (lf 1384489) (lf 9372080983420424912926) (lf 1384489) (lf 1384489)) (node (lf 14698504331) (lf 1022401787338113038) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488242360368) (lf 140752387686414) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 783713206178758790) (lf 95666572230702) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318524477583) (lf 1135006070466002996) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443449541) (lf 1044959918857977888) (lf 16443449541) (lf 16443449541)) (node (lf 141303956299993) (lf 6789194535126662774806) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 2214797335) (lf 126452763508814) (lf 2214797335) (lf 2214797335)) (node (lf 855785096216887446) (lf 1035930176393625658) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1567320846287716428) (lf 127558583386204) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3416479) (lf 7674593220167616217120) (lf 3416479) (lf 3416479))) (node (node (lf 105014166282391) (lf 1144050653720461432) (lf 105014166282391) (lf 105014166282391)) (node (lf 1597507) (lf 1135024762163953750) (lf 1597507) (lf 1597507)) (node (lf 136904835916005) (lf 6789068429939049660430) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391803) (lf 1153018272770555942) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1187973) (lf 3391869) (lf 122058944774212) (lf 1187973)) (node (lf 12416524453) (lf 1035923578652573742) (lf 12416524453) (lf 12416524453)) (node (lf 1062963875027697804) (lf 140754333843470) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023651) (lf 6789194534027151147028) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 1035926879402246196) (lf 10805715085) (lf 10805715085)) (node (lf 7583703081) (lf 9298185932829023305780) (lf 7583703081) (lf 7583703081)) (node (lf 122610110882003) (lf 124809469280294) (lf 122610110882003) (lf 122610110882003)) (node (lf 9445854497302812360888) (lf 7674728322658879438870) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416458905) (lf 119853210615813) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 963882477960216652) (lf 1531963) (lf 1531963)) (node (lf 1585320401323098192) (lf 8559955859918876213260) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3211535) (lf 828750298540867616) (lf 3211535) (lf 3211535))) (node (node (lf 8191075032088930599054) (lf 810734799580200990) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15369543875) (lf 125351842578528) (lf 15369543875) (lf 15369543875)) (node (lf 909355) (lf 999883789201260558) (lf 909355) (lf 909355)) (node (lf 3408207) (lf 1153049059096592422) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 999913478297354288) (lf 1204357)) (node (lf 1351717) (lf 918821192918990878) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 1135033558256975974) (lf 4899528773) (lf 4899528773)) (node (lf 7584194637) (lf 1153012773601722382) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624270987) (lf 86870344712222) (lf 140751447752784) (lf 13624270987)) (node (lf 11879669925) (lf 7527109350565335220276) (lf 11879669925) (lf 11879669925)) (node (lf 62128917192777) (lf 1022408384944848918) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980549861) (lf 140747421220884) (lf 16980549861) (lf 16980549861))) (node (node (lf 7748434236364146507923) (lf 102263641997370) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 981886979388588090) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769431) (lf 1022431477373730878) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884832141422) (lf 7010483408616565243930) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 8043618172539877081226) (lf 138547391594592) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341871) (lf 117654187327566) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 7231916387398939181068) (lf 1892455) (lf 1892455)) (node (lf 3277083) (lf 8560226086891635212320) (lf 3277083) (lf 3277083)))) (node (node (node (lf 565253) (lf 3408231) (lf 999907981276004408) (lf 565253)) (node (lf 10846892702916925472774) (lf 1026907583170740254) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638012101) (lf 1022418279878557708) (lf 15638012101) (lf 15638012101)) (node (lf 7449927759) (lf 999907978457432078) (lf 7449927759) (lf 7449927759))) (node (node (lf 25840603750411) (lf 1134993976442454046) (lf 25840603750411) (lf 25840603750411)) (node (lf 26941189316623) (lf 8486421107193269551156) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761491) (lf 1044959918455324698) (lf 1761491) (lf 1761491)) (node (lf 17114783975) (lf 7305631311597431685142) (lf 17114783975) (lf 17114783975))) (node (node (lf 47830836387863) (lf 1117004866700378188) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416606375) (lf 981886980865081402) (lf 12416606375) (lf 12416606375)) (node (lf 122610245001371) (lf 124808529150032) (lf 122610245001371) (lf 122610245001371)) (node (lf 9408965512754617893054) (lf 1153049058291286042) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 34636831121431) (lf 126452897808486) (lf 34636831121431) (lf 34636831121431)) (node (lf 1144019321196232862) (lf 1144040757645852750) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66528037642343) (lf 7969930265536739541004) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260711) (lf 8560118002699601379364) (lf 3260711) (lf 3260711)))) (node (node (node (lf 335879) (lf 3506545) (lf 972881979291402302) (lf 335879)) (node (lf 7046766631) (lf 8486313017503677579310) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140365) (lf 1022413881966198798) (lf 51132727140365) (lf 51132727140365)) (node (lf 958563) (lf 7674521155976508391444) (lf 958563) (lf 958563))) (node (node (lf 3288473615) (lf 1144009971924451374) (lf 3288473615) (lf 3288473615)) (node (lf 105015105872015) (lf 981883681256456244) (lf 105015105872015) (lf 105015105872015)) (node (lf 134154915823812) (lf 1022421580024102948) (lf 134154915823812) (lf 134154915823812)) (node (lf 136905775325369) (lf 1153018271696814102) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3825410069) (lf 136348502523982) (lf 3825410069) (lf 3825410069)) (node (lf 1107989974287171734) (lf 1116994970223247418) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 140202699612319) (lf 17181687907) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178761) (lf 6789194540624220913696) (lf 3178761) (lf 3178761))) (node (node (lf 122608365609119) (lf 1144052852273938439) (lf 122608365609119) (lf 122608365609119)) (node (lf 13624729795) (lf 119854284406874) (lf 13624729795) (lf 13624729795)) (node (lf 136904835899593) (lf 5903633721598635327502) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195205) (lf 8560118003799113007142) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253521) (lf 3506557) (lf 7969930297422576746566) (lf 1253521)) (node (lf 15637881001) (lf 9150548926545760272430) (lf 15637881001) (lf 15637881001)) (node (lf 43435743043599) (lf 1022408384810631188) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056403) (lf 1153018271562596372) (lf 2056403) (lf 2056403))) (node (node (lf 14027071633) (lf 1135006071204577332) (lf 14027071633) (lf 14027071633)) (node (lf 11879702673) (lf 9298194940028278063156) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881943) (lf 1022424879364341808) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445854496202495295672) (lf 1153030366324899862) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 50031738740763) (lf 1135026961791287386) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124557991190806554) (lf 9150566957436944203852) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 827491) (lf 7674521151578461880332) (lf 827491) (lf 827491)) (node (lf 3326223) (lf 7674701306558673305632) (lf 3326223) (lf 3326223))) (node (node (lf 2214846489) (lf 9150395795362336374814) (lf 2214846489) (lf 2214846489)) (node (lf 8412634141899923931268) (lf 1135033558256894048) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941731) (lf 6493974567954688507918) (lf 1941731) (lf 1941731)) (node (lf 3539279) (lf 828759094633889840) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335431) (lf 3277149) (lf 122057602596912) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 86868935426078) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416069) (lf 9372081023002843512934) (lf 5436416069) (lf 5436416069)) (node (lf 16980484325) (lf 7231952417295469838350) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155085) (lf 981871589111578654) (lf 122060286951512) (lf 1155085)) (node (lf 15906250917) (lf 837768493180338228) (lf 15906250917) (lf 15906250917)) (node (lf 101553901350691461298454544) (lf 1022425977131155478) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16443547829) (lf 5903651740395191353366) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182836929063844724740) (lf 1135009369739460666) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3557072917) (lf 1135009369000886330) (lf 3557072917) (lf 3557072917)) (node (lf 12691900407449987383320) (lf 1022431477776384068) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14093884496544902529086) (lf 6789140494130157486106) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805747853) (lf 139647037456480) (lf 10805747853) (lf 10805747853)) (node (lf 69823216705567) (lf 119853210615886) (lf 69823216705567) (lf 69823216705567)) (node (lf 108203214782563297027211302) (lf 8560081960708442816524) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211553) (lf 1153040262600785952) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1613957) (lf 3211625) (lf 1153035866164822072) (lf 1613957)) (node (lf 10847144907794593103878) (lf 9150611968144450551838) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 1022431474018287628) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 999913476015652878) (lf 7449731119) (lf 7449731119))) (node (node (lf 81605370723237347941498886) (lf 1144001175831429150) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637770711055) (lf 9371864822732938641460) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698602707) (lf 1022418281220735008) (lf 14698602707) (lf 14698602707)) (node (lf 2023655) (lf 999887088273063958) (lf 2023655) (lf 2023655))) (node (node (lf 10256777027746147745798) (lf 1144026464464650316) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577454265) (lf 1035930175722487866) (lf 16577454265) (lf 16577454265)) (node (lf 1126020317460381850) (lf 1130531063778312272) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304291885304) (lf 7231862355198526914592) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 34636696870927) (lf 1144040758250029158) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228325425) (lf 1144052852273938510) (lf 4228325425) (lf 4228325425)) (node (lf 62129454227529) (lf 1153035863212032012) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359023) (lf 1153030367264423972) (lf 3359023) (lf 3359023)))) (node (node (node (lf 335897) (lf 3252619) (lf 140752388079678) (lf 335897)) (node (lf 3825606697) (lf 837765195719196718) (lf 3825606697) (lf 3825606697)) (node (lf 100344827885064449117683724) (lf 1022425976594284558) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 974899) (lf 6789122476433113088020) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 98965106835508) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 9371927873127721943092) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134154513055892) (lf 1044959919126413348) (lf 134154513055892) (lf 134154513055892)) (node (lf 136905641238745) (lf 828744800982728726) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5973155865) (lf 981902375571374166) (lf 5973155865) (lf 5973155865)) (node (lf 8120639541) (lf 9372080998813587701818) (lf 8120639541) (lf 8120639541)) (node (lf 1144036915530088606) (lf 140754334580840) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3293449) (lf 7674638256163890004000) (lf 3293449) (lf 3293449))) (node (node (lf 105014032031887) (lf 783713201815928862) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953832472922519257092) (lf 9298185953719744233562) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1049465172316979368) (lf 7674521152677973508110) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342661) (lf 1153030367398641702) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646745) (lf 3441023) (lf 1153035867104346182) (lf 1646745)) (node (lf 3959808043) (lf 1026916379263762478) (lf 3959808043) (lf 3959808043)) (node (lf 12322920481182758551566) (lf 1022424877485293588) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9224480056518695862450) (lf 8560117993903508357140) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1543675923) (lf 102263641718842) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 1144013269855240244) (lf 3557187619) (lf 3557187619)) (node (lf 118211661586583) (lf 1044959919931719728) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007675) (lf 8560226081394077073430) (lf 1007675) (lf 1007675))) (node (node (lf 10671579283) (lf 125353251864672) (lf 10671579283) (lf 10671579283)) (node (lf 1126004372998013082) (lf 1035940071327137868) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1859779) (lf 6789122472035066576908) (lf 1859779) (lf 1859779)) (node (lf 3277077) (lf 7305793446681575456800) (lf 3277077) (lf 3277077))) (node (node (lf 6509830161) (lf 837756397344473118) (lf 6509830161) (lf 6509830161)) (node (lf 56630687883331) (lf 1135043453861691488) (lf 56630687883331) (lf 56630687883331)) (node (lf 1958115) (lf 7305631307199385174030) (lf 1958115) (lf 1958115)) (node (lf 3342673) (lf 7674701315354766327856) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 155659) (lf 3211609) (lf 8560172052492199690288) (lf 155659)) (node (lf 1335331) (lf 837756399626174494) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 9371981942711529554020) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859755) (lf 8560009904213916385294) (lf 1859755) (lf 1859755))) (node (node (lf 1812045835) (lf 9060335621) (lf 140752388145222) (lf 1812045835)) (node (lf 1532075) (lf 9298185929530488422446) (lf 1532075) (lf 1532075)) (node (lf 62127843434573) (lf 1044959918052671508) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389566565) (lf 8560181044298291658772) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013707411) (lf 102263507648570) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 8043699252721969889338) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 1022425979412856888) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 122055857766422) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 126452897726560) (lf 14698111123) (lf 14698111123)) (node (lf 8389091381) (lf 9298185946023162839116) (lf 8389091381) (lf 8389091381)) (node (lf 107598678076773038304280612) (lf 720652912367501324) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227927) (lf 891800693324169248) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3473761) (lf 8560145035292481929272) (lf 1335443)) (node (lf 15369314469) (lf 9150548917749667250206) (lf 15369314469) (lf 15369314469)) (node (lf 7047159881) (lf 1022398488668962828) (lf 7047159881) (lf 7047159881)) (node (lf 1941709) (lf 7674701296663068655630) (lf 1941709) (lf 1941709))) (node (node (lf 1155211) (lf 1026907585519583262) (lf 140753058463836) (lf 1155211)) (node (lf 1062946280492531852) (lf 9297996781644673400884) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14027423888) (lf 1022405086678351898) (lf 14027423888) (lf 14027423888)) (node (lf 8523800679) (lf 1153006177068728342) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220755) (lf 112156629106693) (lf 1220755) (lf 1220755)) (node (lf 828761849185206420) (lf 8486466146488078221370) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1117012018962432152) (lf 140752723673156) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141304358756543) (lf 7674701303260138422298) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10335977612) (lf 1117018059967332359) (lf 10335977612) (lf 10335977612)) (node (lf 105015911243935) (lf 138546787385422) (lf 105015911243935) (lf 105015911243935)) (node (lf 9076870068535266394278) (lf 828739303424589836) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195173) (lf 1153049058693939232) (lf 3195173) (lf 3195173)))) (node (node (node (lf 581639) (lf 3506539) (lf 1153049060304551992) (lf 581639)) (node (lf 15503515811) (lf 9298194927933650157598) (lf 15503515811) (lf 15503515811)) (node (lf 14698520779) (lf 140752723214348) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488510992464) (lf 1153040261392826382) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 711647915559436422) (lf 981880385338818606) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 91277957943849737030778894) (lf 1035926877187457076) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564352197) (lf 1022435873407041568) (lf 14564352197) (lf 14564352197)) (node (lf 13872496543863466164280) (lf 7305658333195195957270) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7895918115861830975622) (lf 9060483150) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12013854871) (lf 1026922977138868282) (lf 12013854871) (lf 12013854871)) (node (lf 68725987057741) (lf 124809066020952) (lf 68725987057741) (lf 68725987057741)) (node (lf 3195139) (lf 1153011675298037792) (lf 3195139) (lf 3195139))) (node (node (lf 105014166282395) (lf 139646903238768) (lf 105014166282395) (lf 105014166282395)) (node (lf 401441) (lf 9150611998930776129622) (lf 401441) (lf 401441)) (node (lf 108807751456828358694338600) (lf 140752387670028) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211569) (lf 1153049058962374692) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1253511) (lf 3187075) (lf 8560226106682844512324) (lf 1253511)) (node (lf 12416524455) (lf 918829987938271278) (lf 12416524455) (lf 12416524455)) (node (lf 1062963875027697860) (lf 124809469083662) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007267) (lf 6789140490831622602772) (lf 2007267) (lf 2007267))) (node (node (lf 10805715087) (lf 98962489376775) (lf 10805715087) (lf 10805715087)) (node (lf 62125695688745) (lf 1135006070466150452) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104419557713788998) (lf 1022425978204897318) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141303956054201) (lf 855766398747000854) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10805780629) (lf 1135024762902249558) (lf 10805780629) (lf 10805780629)) (node (lf 16711622825) (lf 1135019264605536332) (lf 16711622825) (lf 16711622825)) (node (lf 53332555800609) (lf 6493920523659648335884) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260685) (lf 7010591498306157215776) (lf 3260685) (lf 3260685))) (node (node (lf 122608365592727) (lf 9371729702649489375262) (lf 122608365592727) (lf 122608365592727)) (node (lf 125907571876035) (lf 9298276025712291807322) (lf 125907571876035) (lf 125907571876035)) (node (lf 893003) (lf 5903651735997144842254) (lf 893003) (lf 893003)) (node (lf 3391821) (lf 1044926379995136038) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548899) (lf 3359067) (lf 8560181059691454447664) (lf 548899)) (node (lf 11476967587) (lf 8043699237328807100446) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575462789254) (lf 9372063007504822370404) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9224444023323630321834) (lf 1153011674090078222) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403029131) (lf 810734803405406238) (lf 1153040265822011472) (lf 10403029131)) (node (lf 11745452171) (lf 9298276001523035996206) (lf 11745452171) (lf 11745452171)) (node (lf 62127843418185) (lf 1022401787874983958) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712114405) (lf 1153035863748902932) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161207443) (lf 1035930177802911802) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 9150503897146556252218) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 140752723574840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754468946164) (lf 1153049058022850582) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 102815008776339) (lf 136348368306272) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341791) (lf 1144026463994773580) (lf 4228341791) (lf 4228341791)) (node (lf 9003074085041039229092) (lf 7231862344203410636812) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162395) (lf 7969930276531855818784) (lf 3162395) (lf 3162395)))) (node (node (node (lf 106501) (lf 3424613) (lf 882806688208945208) (lf 106501)) (node (lf 1368103) (lf 8412697169198452523038) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 1022407284762116108) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 7674728318260832927758) (lf 7584211023) (lf 7584211023))) (node (node (lf 13758505101) (lf 1116979577932939294) (lf 13758505101) (lf 13758505101)) (node (lf 1433647) (lf 8043699249423435006004) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1022425977399590938) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 6789122477532624715798) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147957909) (lf 1035940073407561804) (lf 12147957909) (lf 12147957909)) (node (lf 1098977826827436180) (lf 981886979791339578) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12765696388745191309338) (lf 1044959921408114758) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9445881521099734106302) (lf 1153035864151556122) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 18144022454287) (lf 1144039658134208519) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325167) (lf 126451354222670) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 999906878811570188) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 7231952429390097743908) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1630343) (lf 3441009) (lf 999913479236878398) (lf 1630343)) (node (lf 2751782949) (lf 6862999539014284247086) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 1022405085873045518) (lf 1679437) (lf 1679437)) (node (lf 13577312604388730732592) (lf 1153049057485979662) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1187857) (lf 1116988373152940039) (lf 1187857) (lf 1187857)) (node (lf 105015240155279) (lf 963869282746941492) (lf 105015240155279) (lf 105015240155279)) (node (lf 14564237461) (lf 140752723378208) (lf 14564237461) (lf 14564237461)) (node (lf 141303956299961) (lf 7231916392896497319958) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3825410071) (lf 126452897726542) (lf 3825410071) (lf 3825410071)) (node (lf 1107989974287270054) (lf 9150620990736868098106) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1567320846489067596) (lf 17181728860) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 3514795) (lf 999890387479085088) (lf 3514795) (lf 3514795))) (node (node (lf 122606352326807) (lf 1144050653250650119) (lf 122606352326807) (lf 122606352326807)) (node (lf 4765294659) (lf 9298276023513268551766) (lf 4765294659) (lf 4765294659)) (node (lf 128108608659625) (lf 7674512145478718750734) (lf 128108608659625) (lf 128108608659625)) (node (lf 3506491) (lf 7231952430489609371686) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253509) (lf 3416479) (lf 140750642446404) (lf 1253509)) (node (lf 15637749925) (lf 95665028448302) (lf 15637749925) (lf 15637749925)) (node (lf 1062962225558880396) (lf 1022399588717477908) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023635) (lf 7010555462912068419604) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 98965107114036) (lf 11879456909) (lf 11879456909)) (node (lf 7583703057) (lf 9371972909123995729972) (lf 7583703057) (lf 7583703057)) (node (lf 119311441748119) (lf 1044959919260631078) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812229816) (lf 8560172038198548529174) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14563942553) (lf 119855827910746) (lf 14563942553) (lf 14563942553)) (node (lf 4228341803) (lf 9298122895628379537484) (lf 4228341803) (lf 4228341803)) (node (lf 1585320401323098144) (lf 5903633720499123699724) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3244303) (lf 8560118000500578123808) (lf 3244303) (lf 3244303))) (node (node (lf 8191210140627843104910) (lf 8043591150937750011934) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13758963909) (lf 1135032458745249888) (lf 13758963909) (lf 13758963909)) (node (lf 614443) (lf 1153006176531857422) (lf 614443) (lf 614443)) (node (lf 3440975) (lf 7010591507102250238000) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 8560226095687728234544) (lf 1597573)) (node (lf 55528894308389) (lf 9298077834343338311710) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416071) (lf 1144040757645934694) (lf 5436416071) (lf 5436416071)) (node (lf 8389501029) (lf 7674638246268285353998) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476885643) (lf 86870478929950) (lf 1044957173300133968) (lf 11476885643)) (node (lf 11879669901) (lf 837768491972378676) (lf 11879669901) (lf 11879669901)) (node (lf 62128917192721) (lf 1022413882503069718) (lf 62128917192721) (lf 62128917192721)) (node (lf 2072821) (lf 1044957169273602068) (lf 2072821) (lf 2072821))) (node (node (lf 1220629) (lf 1116994971229945914) (lf 1220629) (lf 1220629)) (node (lf 3825639461) (lf 102261024473146) (lf 3825639461) (lf 3825639461)) (node (lf 53332287348761) (lf 1044959920871243838) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884496544902529086) (lf 7674566195271317061658) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805797013) (lf 138546787385351) (lf 10805797013) (lf 10805797013)) (node (lf 8523341855) (lf 117655261069390) (lf 8523341855) (lf 8523341855)) (node (lf 57731273252903) (lf 7305703363693911605260) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408159) (lf 1153035864554209312) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1155205) (lf 3424615) (lf 936849883737489464) (lf 1155205)) (node (lf 88859811084653856798556166) (lf 86868935573534) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564335817) (lf 1022421578413490188) (lf 14564335817) (lf 14564335817)) (node (lf 7449927727) (lf 1153030365788028942) (lf 7449927727) (lf 7449927727))) (node (node (lf 43433863667727) (lf 1134993975837704199) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637904994319) (lf 918833287546896436) (lf 34637904994319) (lf 34637904994319)) (node (lf 1794259) (lf 1022407286104293408) (lf 1794259) (lf 1794259)) (node (lf 17114783959) (lf 7674566193072293806102) (lf 17114783959) (lf 17114783959))) (node (node (lf 47830836371475) (lf 1117004866834595916) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416606359) (lf 9150566947541339553850) (lf 12416606359) (lf 12416606359)) (node (lf 1126021967331868874) (lf 122059750137936) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304359002361) (lf 6125057710773940551712) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 34636831121423) (lf 1135033558861054054) (lf 34636831121423) (lf 34636831121423)) (node (lf 516153) (lf 136347495825486) (lf 516153) (lf 516153)) (node (lf 62129454243913) (lf 936825694481678348) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309863) (lf 8560145024297365651492) (lf 3309863) (lf 3309863)))) (node (node (node (lf 204817) (lf 3539313) (lf 1153040264614051902) (lf 204817)) (node (lf 3288670245) (lf 9150395804158429397038) (lf 3288670245) (lf 3288670245)) (node (lf 59929625468997) (lf 1022418280012775438) (lf 59929625468997) (lf 59929625468997)) (node (lf 958547) (lf 8559964871516177481748) (lf 958547) (lf 958547))) (node (node (lf 5435957263) (lf 837768495663366196) (lf 5435957263) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 981883682330198068) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 118761350267028) (lf 1022425978070679588) (lf 118761350267028) (lf 118761350267028)) (node (lf 141303956283625) (lf 7010591492808599076886) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5972893717) (lf 138547391594574) (lf 5972893717) (lf 5972893717)) (node (lf 1107989973884518550) (lf 1135009369001164858) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 140202699579551) (lf 17181728990) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211529) (lf 7010555469509138186272) (lf 3211529) (lf 3211529))) (node (node (lf 87421577519247) (lf 1144052852877934716) (lf 87421577519247) (lf 87421577519247)) (node (lf 14161600707) (lf 1135026961187078234) (lf 14161600707) (lf 14161600707)) (node (lf 136904835899561) (lf 6789077437138304417806) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227973) (lf 1153022670817132582) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384593) (lf 3359103) (lf 936857580318883910) (lf 1384593)) (node (lf 8560118009301034123428) (lf 9298122879135705120814) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12322920481182758551622) (lf 1022413882368851988) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1859795) (lf 7010591491709087449108) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 1144013270325116980) (lf 14027202705) (lf 14027202705)) (node (lf 97318457376912) (lf 9371981916323250487348) (lf 97318457376912) (lf 97318457376912)) (node (lf 119311441649815) (lf 1022425978875985968) (lf 119311441649815) (lf 119311441649815)) (node (lf 1024123) (lf 7969930271034297679894) (lf 1024123) (lf 1024123))) (node (node (lf 50031738707979) (lf 1135026961925505114) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015911276699) (lf 9298140910026889052236) (lf 105015911276699) (lf 105015911276699)) (node (lf 843875) (lf 8559964867118130970636) (lf 843875) (lf 843875)) (node (lf 3178773) (lf 7969849211738563002400) (lf 3178773) (lf 3178773))) (node (node (lf 53328528793625) (lf 9297969747952281223198) (lf 53328528793625) (lf 53328528793625)) (node (lf 1630279) (lf 1144040757645852768) (lf 1630279) (lf 1630279)) (node (lf 2056429) (lf 6789122473134578204686) (lf 2056429) (lf 2056429)) (node (lf 3178833) (lf 999900284157624368) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 140749300269104) (lf 1597575)) (node (lf 12148056227) (lf 1116979577060179998) (lf 12148056227) (lf 12148056227)) (node (lf 5973286981) (lf 1135043453861691504) (lf 5973286981) (lf 5973286981)) (node (lf 15906676941) (lf 7674674275065304383502) (lf 15906676941) (lf 15906676941))) (node (node (lf 1206973497100812292) (lf 981871589245796382) (lf 140751984623704) (lf 1206973497100812292)) (node (lf 15906250893) (lf 8412553066105004310580) (lf 15906250893) (lf 15906250893)) (node (lf 101553901350691461164236816) (lf 1022431474689376278) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007221) (lf 6789095455934860443670) (lf 2007221) (lf 2007221))) (node (node (lf 1243022085866012676) (lf 1144016568994218042) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 101716973740197) (lf 1144016568389845050) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384969) (lf 1022435875822960708) (lf 14564384969) (lf 14564384969)) (node (lf 141304358953183) (lf 6789194537325686030362) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 87971266199692) (lf 1035953267547095140) (lf 87971266199692) (lf 87971266199692)) (node (lf 69823216607263) (lf 119854284357710) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108608413863) (lf 1153018271025725452) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244321) (lf 122056528855072) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1105927) (lf 3309929) (lf 122058139467832) (lf 1105927)) (node (lf 11342766243) (lf 9298185920734395400222) (lf 11342766243) (lf 11342766243)) (node (lf 5302231115) (lf 1022435872064864268) (lf 5302231115) (lf 5302231115)) (node (lf 17114718439) (lf 8560226076996030562318) (lf 17114718439) (lf 17114718439))) (node (node (lf 81605370723245044522893318) (lf 837765197262700590) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 91276186993368266130636814) (lf 963869282075787316) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430134467) (lf 1022421579755667488) (lf 14430134467) (lf 14430134467)) (node (lf 2023639) (lf 8560009908611962896406) (lf 2023639) (lf 2023639))) (node (node (lf 10671562903) (lf 1144026464598868044) (lf 10671562903) (lf 10671562903)) (node (lf 12416508055) (lf 102262098362426) (lf 12416508055) (lf 12416508055)) (node (lf 9224371956382669815962) (lf 140751447810128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249059068) (lf 7305649331493499338784) (lf 17249059068) (lf 17249059068))) (node (node (lf 34636696838159) (lf 136348368306288) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228325409) (lf 9150566962934502342742) (lf 4228325409) (lf 4228325409)) (node (lf 62129454227497) (lf 972854491500707852) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408175) (lf 8560226089090658467876) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598041) (lf 3408249) (lf 1153049060707205182) (lf 598041)) (node (lf 7046832169) (lf 9297996778346138517550) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114947084) (lf 936826794463068174) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811091) (lf 7010483405318030360596) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 963869285364187188) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715618958) (lf 1026919677798645812) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134154915709076) (lf 140752723410980) (lf 134154915709076) (lf 134154915709076)) (node (lf 136905641238713) (lf 999900282412793878) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10268893333) (lf 117656804655190) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 981896874993238092) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139652943790238) (lf 5903597691702104670220) (lf 139652943790238) (lf 139652943790238)) (node (lf 3326217) (lf 792721501521838112) (lf 3326217) (lf 3326217))) (node (node (lf 122606218076303) (lf 7895990176750040891422) (lf 122606218076303) (lf 122606218076303)) (node (lf 97926681079912863791333380) (lf 1035947768579670106) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9150634525732254580904) (lf 7969669057857863204878) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162439) (lf 999913477626265638) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646761) (lf 3473791) (lf 999917877820325958) (lf 1646761)) (node (lf 3154468875) (lf 1035923578652721198) (lf 3154468875) (lf 3154468875)) (node (lf 12322920480632667160590) (lf 1022425976996937748) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2007157) (lf 1153022669609173012) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 963872583764852794) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 9298276004821570879540) (lf 3557187603) (lf 3557187603)) (node (lf 135804653068487) (lf 140752723509296) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072827) (lf 1153035863883120662) (lf 2072827) (lf 2072827))) (node (node (lf 10671579275) (lf 125351037239303) (lf 10671579275) (lf 10671579275)) (node (lf 1126002723126591642) (lf 112157703012428) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1859747) (lf 7231844329804901122060) (lf 1859747) (lf 1859747)) (node (lf 3293461) (lf 7674728328156437577760) (lf 3293461) (lf 3293461))) (node (node (lf 10625756950164884619280) (lf 7896044219945569435678) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 56630687948871) (lf 1144052852273938528) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056431) (lf 7674566188674247294990) (lf 2056431) (lf 2056431)) (node (lf 3424599) (lf 1153025970023153712) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p33062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x451e37d84410c36451a8cbd1610c1d46561f984668ea71bec414875322b1464e335867b09b14646382828d0752190c1bc86710e694636313918ca31f0a1c8c6c0b105511d4e40787150ea619444358708a31721e440751598df614bc29685eb22b1462637c871aa30f07e42b851858c721c6a43bcad910531bdc43b887b0ea61d34435881123091d3e3a78828a30b14bc29685e70cae1c228c1c4b50a114606149819122ff0e8c8adc70522b544c63828309226145f6382830907460dea1bec70506f945ee25c84bb005945e638283ab0e6945de35f814506ad1436425864a8a0f14343378506a2eb1be435386330e2d16762bb859ca2e70ea43975171875e1cba8b7c57b0afe092a420c753108217c240bc74f102d45b630d854522d71be48b4870910d61d4c407887721a545a622186390df2194432b8715094e14aa8b3c86f102145962269163889600b28b0c449088a00b2253c4a71021457e188802ca2bb44f443e515b86120e028acc65b0e29455e2be857f0059455625e85530a7d454e35487148fd3214c3f451518c9221b4437884ca29f42ec425514d896a142a8a5c62515fd452622086f9228f21ec3a6881110ee1d4c43585450e12195c29551458df21c5a893c3090e0a0e8c1469126a2870e8c8a0c28706121c14893513f8d7e05141a847c18f8221da3e2c67b0a1d1d463a887c4a27b218c41b513b84fa0b02860d0c10be144e61ff859ca26f20e44298800a26b03bc17b51338be220544298844a2630e8c1bc512f81620aaa2f7c5e90bde192c158847ca25b17bc23e47158df21c523f2c52b08be203c43c87e4a25705c41b5512984fa0ba4160512783020e02892c80f0f8321e4435471d90a61f02163c6f904fa0e6c163871d0f82214c43f512380c61f24890c8490eb5447e186867d021e0d4288ec3d108150cc601d8263041a08b2193c3270cd60cc288dc779223321a43ce4109897a14e2083c109020e19f288bc30306f1445635f8146a2270c041a850ad8d7a42b2888c4ed09e619f2887d10f1eaa09847b1510f84ba097c7b7510da21a3e6c2128f8ea21b109c2118f94a21700e40b48080a21315ec2d0860ea20f1a7c19543d5809e0f52882d0ff0c1e1c0c0ca510384ca098c1525101a2023e0c20e8f949efb3df47c584151f053df620d84211ef90f561ea8408a20310942108f7ea1ff1c14143860ea1eb0a0c87a50fd84a2097c7a850fb809a099c04050f98a6a183a27fc2830c4e111c30744f989fe13e433e50f7885612a287ac64105b543ce027842f010143c67d386451f2d435621c86e50bc11e9e43487a6a18f05b410250af81de03c47ae4c1781da03cc6c947df90ce1f7a600c399016e0702386c6ff0c3a1a543864bdf887202025e4d0db0ad92ebe43c8820894f1d3443d44a1894201e42534b89890a10fc22f4af1a15e14fa521c4850ae10e761ce8a43182e304c60a8af110d61d4c407887717122f7c2a190d3175d2e263818bc895e3304c60a8c170df20e2457890f10262431c60086170e12151c5c490d4a18f1a7c115832f0606431a878c67f0d0e30041c2822b02622d34877c303065d43566098c15073a290c09881a70302431a609c69721a91c4637f87109793060c37c8c130a7212f45e450ed8af21632875c6bf0cf943a638184470a79439e09881a2a1a71be431c84430e2a196c2954c138df2154c5e4cbc9175e1aa431c8714873b305c1ce8c1321a6305434690d48fa71d443e950e588661baa871c17506e9436e85d8820a1ab1bfc3128710a1a7434c8634b8981622e22869c6f921aa4364869886b0ea621dc38d863b07422a22869d0db21a5438611590dd8af20fcc2c950d38df2437c869817321ba194432b871910f606343a68bdf102214b286fc705050e0dfa86ec6f902e6434c38485e50bce1c6c43d818d0e9a2f7c408852ea1b70c0c1c48af0a1b30a1c86bc70506120de2869c54321a5435638290d48f9b21bc3e650d587160e7c5448309051a0de2869c18d17bd434631290cf8d2e1c32866c4850ad90e761ce8c150dfe1b0485bc6970e821c3a1cecc170d421be485b85430a8e2f7c5c48703088e12dc29e818d169a0e7438c88770ea620841c38af10c4e02c434f813108da13640d48481219714440f98572a16f305c35086f9216e21ac3a98877072e1c6285bc681182e1be4384861b171242dc863c385169942de38290c7050e2f7c22390b6a1931be486550c78d02305c35086f9218e150c86490cb901e20443a9874d10d621ec38485e50e29432638286f9219221dc3a9886b0e12179c297817306fb0a1c1be50c98e0a1be438a83090bd618ec2978a8902e60a341c050c78d82431c5c490cb2192305c35086f907161c6443d874d102221dc3a9886b03561d041da83090e0a433460a86970c461c2a866c7050d021c242f382870a5e05cc1bf50cb8a86305437f86970c461d0438550c9982e1a8437c838b0e3221ec3a688110f9a0e845a681750a5e14b42f7866106e9431e2a08c170df21a841c5871910f61d3440884410a5e05d45a690c58e0a05cc861c28706120dfa860c86f108542fe28a86a5217b1a141ae86c8a17721e443b50b98d2e1c4285bc18d216b14f433d837ea16712dc29e50b18a7a42be26184c5005942b62bd8641049216b2855c6b90e69176e21f83ff08ed17662ec807f0bb5) (ReplayFast.packedGroup 6 0xf8e01a83e28477011411d411f8062047a08dc0310235100e0238402880b011c2024401808e100238cc6f90e31166e2bb859a8fcf21bc3f3482d90de20b2415c8791065004642480108fb321243ec47b590921ed23d5c8490f551d9e42487668ee321243b847e190921f823ebc85d0fad1ece42e87b28f0f21743c3477b90ba1dea401c82b10051e664158798903f214c422481990a62142406c86310c11f76431882e8fa31f443ee47fd8fa220323f1c7d10ff91f563e887e28f77207c41f47b7903e1eda3d6c81f0f591d1e43487468f5f21a440c479190d21f523afc8690f211d1643387448ebb219c3d745f1908e17c2140c7bb0501018e3af80628eaf1d7403147558eae018a3a4c75500c500463a480108e971d2c00847478e8e0042408c87b10de204429851858df246121bac6fd06e91c2637b87088a5f1bec29745318df614c2295c6fb0a5514b637d852c8b0f15d42c352478092491a91cc57d247146b602491aca31f189c8c7519b8e02466a88ac04b2229434637f90d0a23b013c88e525b8c72454a8aac70322a904263818108a22f1c1488b50af81da42ba86ac27521a9092e026824a881b013c2064411809e1042205c04f081510260278408881f013c20747318e021cc2397c7010e5d1cce38087328e5b1c0439647358e021cd2855c701215514ee381853a8a731c0c29c43818e0a0e0229fc7030a7d14de38185368a7b1c0c29e519d8e064672387c6ff0e1d084e2bf821287b315f41ec40c980920322066c049019916b62bd85ac828f012c0a340cb8092032a062c0490189031e02480c68b1f15e42c745918af216422d5c57b0b5516a62bd85a88b4f15ec2d345a58af61692116c03b04590fd601e83f486f31c141bc437b8e0a0dea1bfc70506fd164e2bc85928e171bfc385524b8092492a921c6f7248542ce38190b2a46300ec91851ab8e0646aa8b7c04d22dd210e42185f08e8b1d140084095812a183a08cc06302321de43ab52599fda19147f152579c9e06bc79a5255a046406c3618ffaa4a72a3c1748c1ea4a310342be83d70cf9493e33e8115249912fe25f84c10059493630386050136455a8f4d1e9069d492e0759246a493199c33686eaa48f0254063524586120e8c8bb52438df61be45f452418afe181c11682a6a47f10fc242847ca3b71a448ed523da08a0f247d252338d4e1aa45e550e59c5a0ad47ed436986d248ca2c6c68f21ca163291dc6b10d22148437746f583320aa2379c6f30cca1bd291cc42d08660f6291bc16502c61bba91ac691096e19f2919c367010148c6034801d04593dce7b98df908e63dd28d7c6910a461baa436d1af10d945ce3569172a45f01bc0368204a45b0ffc696522b8d221bb23f8c8530fe148a615392278c1a11ba912c691242d48863499220a447108c8fc5221807200ec18092208f7b21e43de522186ca0cb290fc24f19dd47e68fc8062a43b0b241678380a437018c8fc80a4a43300e401e84dca42f12dc26e480f901e21e4410856ca42b180c1554837906e218c3f7521386120d3a908c03700760aaa907c5210a0920c642988308eb321743ac80628f471ff40ff87d10f45475603191d5043148360b18080a4170b2c1255209a3ce21643774805900a1e0e4338782a3cb20e440a485982da4792331c86f10b2198a903c54322d54816239920389c625023adc75b00c547be0ff91ef0f0d480615a84e31189201e403877990d21de28ffc545170547f620f851ca3f7018c04f91f9a3d61d5a8fbc5450a8624a288cc0fd02751d8e88c8762a3db0e448f651f5809601341ab51f38d16216e431885b0cc5202642e8808a3e31e6c3b5c8670ed547be42e879ea26f1aac27391370b3147b61c68a92a3d721a43b151e983ce0d4a8f3c16f23cb03cc04051e3923a47861c1822b11e9477e07a8080a3bb0e241c28a9ea3b7149437751d992fa260404051d780c6086c8eac7a70ead1d6e3ad811b10921df2890c0632242202a3d4c85d0f51474e4d689b1010147460b8808089d3053c0ae84e8a1731bfc85c44df84ae086226bc4d70cd2137a262d1ab0a7a183c26284c30512473e142802ca39b03d4102807d0951472e188830f22c145ce380864322e5472638086b50c7e1cba8e3c571175f2ebc40750cf8e06433a8e2c6ff219d1c6e37d871aa36303cc10247ff90c61ffa8a5d1b12295470e83485831f81470631784870be2210c23b47f390561fca8dfd0710b063f128ddc0f7010146c63138ab9236246ec55c8ae509422b2c8dec485212946ee2a38ae4a37310dc283483990a620e238dc3910e351c5e37c86a907221c5a8dbc5f70be60ec485551b5895e14aa8d9c6fd02ea14ba8d8c6250e8546be4378822a2bf1c141d486430c1e14d4226844b22be0e023f5c8790fd544e62bb91388c671a9c3198714a35b03a4063515f861e457a8d5c6050cee14f28acc3ff0b3120a64149158a3530fa401651a78b6219228d2c27106d5459605881a4a16b10d404050b3888e42ca858c70521620dfc85a830f0622459285bc705216d1e3e433878ea347448403150b18e0a183414882932161468613785e09087210c43787ec8f97207c3e547538c5a1d4a8cfc62d0e29211642285f0a33b12dc29b519b8d6e1cb28b1c7050cf60c3c18891630a7d1d363a6886ca333121c325513f861244fa861c7052185)) (q (ReplayFast.packedGroup 6 0x3dc25493c780fe0bda8bbc30126f11f1635f81450f8a45da9e2c6bd0c8209242d353c38c4a4f0634c871086ab09640198043029e468a1a6c3550ce20d329dfc27508761ba42f153bd82ae03f4271813ca7771b0c1af53b98412015c02c87b70f961eb411c835f0b6608729dbc4c7099a19f29dac62708dd4ece078846509450446088867ca76303f408d53af851200b29d6c6d10bbe1aec29353ab842208b29d4c58b0bc54e9e08e93a5800e027a9cec05f00b60024006939ca71f4e3c10c53a38ece02929d0c341066e19f29cfc3470cf94e7604f939ba69a046a9ccc20904354e5e07f811aa7074e0c9c3539580ea12a29c9c8490f0a1de408d539184721d743d2538f8f5a1dfa9c2c08527094e368f5876ca71704749aa813aa7130c1c0165387810a02f29b5d36b0edd4e1605d9383a7061db23c9c10102f604ec3c38792a70747ac050538182f61e3c3b0537f811a0394063537d8cf219b41a9537b84d608b28a8d1510e114de6359834ea6ef03cc86350b5807a42d29bac80d0d8d4dce0808138a6e303540698f5ca6df022405d536d81c2035c6fa536b8f0e04e29b4c28305b54d9e35e85aca6cb1eb43ab45cb8eae1eec2e55363822a00b2161c27d05851d162148744a6c3203443e535f841208629aec31d19b94d6e0fc918926b3436c2b850eb8e0a0c24875534986124d22065c0e701954d5e08e93558ef21e129a9c63b228937e60dc8df8a6a30c6c6be534f84b6468a99bc309074a4cdc99c437b86f6456c33886030e5d4d363b3877ca69701d417b534987420a341c05347900a146a9a2c6a10e314ca63599328a68709241ab53418216051a93dc36524f54cfe4408875267b462438c85e50ca21c2299dcb1b090a2c3299cc6b9074a1cba99bc60307014cd6184867ca667144495b53298d264ca2998c69f0cf90e7e1cf863b231149ee180927aa65f1a6438548538d72190c429532d8616092a995c39904fa2172994c3650ddd4c9e180836506514c9614182a8a6470a0c16e53218d3a19f298fc2830c1d4c7606c80a4a637190c1d48734a63308ac1975317956e121456453158262441a989c389156d4c4613582f6a61f110c31e847ea36711048d9530d8d12499a942c69d25094bc639887330ce24bc2985c61b16fd4c263568730a60f023401650c98d5e16b2414d0c910514c16115858ea6071aec2d3530186060dea97fc44308822d8a97ec0b305b9438634d90e0a5f702dc31e82c2a5f302dc31e923ea5ef1a0493352f58c1a0aa2979c443016e18f423e52f18c060de2977c07904094bb634f813109b14bae26c84d70d360fd2974c3e909a94b9e05892e5826206a2432c74f10c94b8e03a84aaa5c30c0c19552df872e461296ec21f050a20ca966c639230a1214966923ea5b71de43aa52d984564b5e3108592a5ab063485852d3888e4aea968c71921b615ba967c28706f14b360db8570a5970c0c33e52c98c4e02c423852c78c2e1a1c3845117850e445a962c29125870a4c8bd52c18dc604c426b519d888e46728acc5cd22b14afe8ce85f9219d4af635a863f0e594aee31380b108d917ae864852b0bce17ac38487c10e294ae685d852b0bd61c5295bc5af0dd54ad62d783f70b494ace28886c4a56312dc26a52af81d60b72956c3d1081148d62a39267090a48d443a51bd8a8e46f28d4c131060a46a426e52ab8c7e1ad4216843b0b494aa631f86b50b5a169413485e2a54f06b477552a59f2e3e342398e08a547042c88a52a18fae0f8a94fd1670a554a761ee87d100c54a6e7ce8f8d09c63b022c6c5d50b194a661ac8328a52f024406252958d22148c37752938e9a217a948c2750bb94a3e34185b30d8d4a3634886eaa517110c25788351076459c3f988030a6211fc0dc84eaa513139c3ff8812a50f0a341bc40cd812203328acc61f22b14a161158328a5073bac2719056a5031e441ee527f896e0fcc26a527d8e8e1db293dc693065549e634d90eca32b187c8ca52778122031a93ac64324e71ab43965271888e14da937c541088220fa936c643233549ae2a0921aa4d3190c39952678a8e499630d8708a2bf187c8af52638c4647122edc4850bb54986340921d8c36151490e91250e11497e07580caa4bb1fc440a524189e2149a91ac74f0ad94876257854524371104295520b9c1206d46f251e183f215ba8e0c2730bb946d6221852aa2e31104297515f8d3645661f990ec86eb09f41ba514984e6178289bc7ef0ffe139a897c0e901951d161e8840c826f16cc3624135826a04dc3a28748a23300bc90d44c58e061312871c28d22bd2bc621f91c08bdf18f42f747e58df61f9243cc579248121be2bb913690d31c0c578458d8af21632433c6ab22b1218e1c291e090c3184c8a442c78c760b1a42ec6fd21c5176e31a85da90b31c0c91a48538e0245c2428c705243921260219118908f0134905484584e2216241fc6fb2369137e01984de9067189c897482f886e128a2c2c5750b0916662bb8598843700cc10d421d8066087210cc03304310f7e01a83de87bb00d41ee43e1806a0f82051c02f0145027e017809e814300bc05040a5805e029209ec043027904ee021813a8273010c09c411d8062047205cc041017102f602080bc8177010405d40bf808202fa11bc045046d08e60228238846b011411a423d808a08f2090c0310241) (ReplayFast.packedGroup 6 0x1baca0e86ec80a731ac63680451c2a011c71b834b0b46233c2cf805309fa391c1a393b7290513f60228e15067e38941a583491c5a4724281405380a6011470a833f1c4a31ac63680471c6e0d2c2d188cf0b3e393c1988e0f09fa391c4d386c311e20c6c6e884cb273d13f60228e1500a60cc47078c6b18da011c71b834b0b46233c2cf8e4f068e19f49db84c909f9233e0238e37008a38541a5859f1c9e168c0298c6d18d619ac34d833f0662389470789cf1c8e4edc26884fd9c62233c6e8434b80a6011470a80471c6e012c6368c6b06960d1c19f8e2511d613dc27e923b1c8e1a6c19893bb1c1e273c72748eb9c4a011470a80471c6e1d1471892950d221a6c1988e0f2776393c4e785831c8e23ac2688054a77709a49dd5295808e38dc3a28e25008a38546369251085a10bc94a8e47134e521619894838c4243b24d3ce4f1c62383c2c889a6a77710bc2ef49cf8d361a444d386c31c6223c4269805586363742029c0451c2a011c71b8c6d18d61a7c029834709f9014e029869f008a38540238e3718da31ac1a583470cfa12e420440538262011c71b842f1c9e10b47238313008a3854001805300aa374408e877f0f960cfc9dd8e24934f1b0c2c189a6919f0c6c2c188ea8a07011470a80471c6e167c1248e4f0d86273c1ca88ce89fb13f4281867ca90344549cf547f845a0cc413785a6a8fb0c3c148837894c712442448a62a8f7189c155543d8d0650f2235c0ef01ee11aa367c6cf0db619f2a3cc0ed08d951de0739296a8eb012c02481f0a8e7111c29d51638cf6458a434c60d05220a4c4345471895e14c2a37c3a5215551b6346870ea8d715ec35d9330a8d31dc43ca5331896a4cc22f5c6a9095e17aaa33c531102e220492d5465895e51922f5c5430bd5219e2bb8866a8cb150c892c709224a46d2949c70925261b128ebc25b23ad518e7ae8f75077a3daa8b1c53f089a458aa30c6b32669517e31082a8a8bb10fc23b545b8b761b1299ac70526694e2643e880d0d894376142828927111f1e34d90dc85e3097c06d809f05e247ac3e354598d8e515e406884ea8ab10d41fa545387fe496c43f87f108ed51461ff886ea89f1c0435c944d860219f2a25c62d0c2a124432354498b5e457aa23c6bd0cf9511631686a10b7650948a252c38cf6504c961837ea1c3189c870529990fe21f4418880d0b0e1b1c10a9298a86350c443f5443845618841525441905a21329bad37510f950fe25a8526a87b16ec2c2485f905a217aa1dc16f287303d410248618c5a218438a53af855a0aa410f93aea86f12dc97654358162069aa19c5b10b0950c640c8648a85f1acc1b29112a85b04c493d542ba29e1c52a14c3f309b9509e25e90e8a60b18849825425a29e191a1cec39d17e5508e1d88146a84306e49c2541f857a08d2a0ec6e90daa0cfc2d3541b821e043433e47d58faa1dd2a0cc64105b1505e9e88748a82b059427b8146a19303f408e44718bba43242f1446988e217e423447a381c21e8c24c5413861e0a441bf5411882a0f3c08d93e107b9503e3d687da846f165c11b540d80560fd434d940b84425026310858ea80f03843cf81ff280b06ac9bf53f981b200bc0a981210efa1d9c8d193d3800202823dcc7d50f714f463c1875d027208d40d582af01894f3606c802f008603f43ad51b98bf61834236519b88764f423c6c7d50f19278e1e783dc93bf18fc39a49dda57a466c8dc8fa503f24f349e9902105d20f0482e88530762277c4f189dd09120ffc84c842b210d4f4e9e6807f00f2214c17b53cda3723e948cd93d327f242642b590a10a4e05c49e653f9a7f24084a01c0f70951475e02280330412475c11b875d0f4a1d242de821aa7f346e47d281fd03f20ba49fc53d3a3723e940fe81f924ea4f6425484a12792408417493d2a7b34f647d2540187ba4ffe3e88768a7fb17849fdc07b0a4d4fe625493d309414fde35c83b10e614fd607b84aaa7e301d429353e981e212a29a5c07b2695003609c800d04694f7621b84a8a70703ac25451b9a3724f7406780f301da039c84c8489092239348108dc705d202149c153dda7ba1ab439891b927d205bc10281ab038e07340e893f0a7e71db48f5809ea7e342647998f0d1c9a122424b849126de0404044876f0eda1dec8f5875f014205e46e3819d1d320e0c08f53ef85ee09c413986f2a7db09c417b53eb896e060c29c53dda372466c9f4816f27be01e403f843b040a4f7439982f720414fa68dc90992142159485253e7885e103a9f2c6650cde1362399c64307661cca9f1c5f30c0211b298fc627263d4f863e88780a7bf05bc29353cb82ae4e5a8dcd1b9247b1ae439851b9876247328cdc6b70e6248f48cd91cd01ea0734254842b2371466e84c93cb05d2466c300926d0912124495d8a62a7bb42649edc6452151475e01985b70b62475a91ecfa5247a4f6684c8569214948f691e8fa4a7af01fc9eac077095148f69e581f909420bbc17486b70e624f4c254842b086e141c19d923ca7a703c49ea93d3010a371a9eac0eb1c994f4e078844f01721db48f580a51b8d4f4637485e0a79749b49e593c920414f2e936902127963e9493686b70e6203cc17b807b076208128a8c61322a14f2e81081fd03f24f2c17b827127994f3e20d8758a79b0f1482253cb81de03a484c8dc71c9a12242489384a793))) (q (q (ReplayFast.packedGroup 6 0xc1cac544c5a2c2472c0c2837e87d702c42bc8447098a11bc307818703160fac8e755a98406080404051d184e24742ad3c2730bc5569634d8590ab4710ac20753ff87c6134e9ff80a48997132c269867c8d771aec2d5525f83ca497aad0c04302a21d629ccc2550b064e6204ac68f0b1d024e07480c9012602521efc06100b202949ff83deab3f03acacec1df24ed566e2c5822cab3309840ae8758ab2f0574361851c800b00d43eb8759000a0f72acac44f09454aa695485d8ab2706bca6a421b8be6180c152405f80be016c10d5591803e0fd2ac7c0eb01912f7e1398bdeab1b026404b860eab170c1401655898f3a07fa8efc16123bd4b2e38292caab0f190c1d9872ea1ff437c87f9585831206148ab445b887e116aac1c6690cde1bbaac0c42b08154fc6a7e810126d50b7e03c93f085af0b7c30182d6aaff15dc3158840aafb17349e24a91952242b460d557b8c3a233aabcc66b0e2155de29d853d097a1582943c309250d50ce3089432aaeb039c93b5573a9ca53c429e5571897a154429b507f8cd60d42722ce45211a11cc83f556f8be61cd2437c3ff0b6221baab6c8212176496aab5c5550e6152fe07e94bea763052c9d85569a22a539433e55678a02051aab2d1eb2a75558e348941aaa5b01ec03b8204a71f4e3c08e411386be54b409c411182260442ab0c4552abf0214aaf47c78c3e1f1aa00c2bd2801557e06880a0aabb0c3408a42998532183aaadc2090469556601a841d2345555e3b180a0aaab10b40405553811253faa4dc02f01c205340d6804329361d22aa8c1bd29fd553e0f2937eaa9b074c9bf5547a3461e840ff54018b2e08ea36cc6d90d9a506a156c453280253e2151c2a30bf60ab29dec3cf2a8e4ef2a79c16f29e5511e013824b061a511aa8dc1712a35552e21d8526aa93039c06355478f0a1e441f05545a90608b22c4c69f0b11550e332834106554c861809320aa8303f40a584e1272554fe0e98204a9f30374a7c553d81ba1154a9dc087014147be0a681ad23de04eaa9cc275010154de25b853caa6b05bca99c0e7040954c6294855aaa5f05bc102552d8f961e2aa5fc14b297d54ae0e19340aa5307241025527a836051aa5fc11b0eee1e0ca5f552581fa536aa91c45107b9548619e83330cf9547e13790f2aa2b47ac3c89514aa3b12dc29c48bb917a22ec040551b84ea0daaa8cc4370a4d545e26484d12741545622c83dd001602829e7c047279d0c96192831f0cf9541e0ed9506aa271164050407580ea01e4a1f5511886e03d4251550f87a60fd2a86c6b10d5e10329cec047079e4a7210dc061273a086c3d487ab0eca1df404f80070235542e18f822c97a72dec5e9854517dd54260a99396aa0f13d4a7b40038eb2000c08d55058b160fd2a81c0e101ae37daa80c2bd017153fe23980baa9fb06e49b7475b80621d6aa7dc03102ae108c3ad41dd83ba4a5aa7cc453014153de0b29340a9eb12d428754f3806e03b404042d38f2a1d9c05042c985920b4c30754f183b64d02a77c4e302754ea621a93a88b13162419854ed82ca13d40a3421984121eb410c54eb808a106c2cb875704731edc11c54e9806605440218427269d539e0a68101035a47bc09c480782ae046c4038518a9cb13ec0878146a9c7103c2088079004a0322977c16f25de4f7aa70c24f04120872a6fc27504da163aa6ec4b50a421a4426d409381260b2406454db83fe446c08d54d988524ab25efc0f717bd535e166824b00460322a6ac0890171440e881884706a1534e1e283c719e5340e1e283bb1a0553460489156a98f181ca6354cf86ca4c12a66c04b009a4df2a65c04900ca0b8417b54b183f227a2669d4b119a60c7463c54c981a63182a63c2ab296e0aa2a62c6451989530e31286670e21530622980dd014952fe07e8138a97b0f1468654af878a31e290fd4af243e3372a5dc31d26bd52e6043809ea96f15e42bf937aa96b038c06a8c60a967074c17054b186320c5c63954af84b6095466851d58066096c212804504124752a55d4ab0ea952b606c80e118794e9e3ac87550eca1de49d354ab8ef20482a54c2cf05ed529e1919304a94b010462954a3811a0322670cce119fa09446774ce184be0954670548d885a5232a50c07700ea0daaa4fc07d00fe0daaa22c611288923c603688f0900b04ec4028518a93b03448d147638ec607faa4dc78302714c162bc857f26095266a4c8beb0b762fcaa4cc5b30b6a2fb2a4bc583198152560a6813aa927011c0218c9ca92315e42bf826f045921e6036807701e203dc43c548f8af215ec94891c122411eee3dd8756a91b15ec2be84f10819522e2d88d5a939f00e44e754898cda19e42bd857f06a20d4c1d6824aa90f155c21b93f10951507603187d107c54ece21893b2a77715e42bd806b00d217724c5cd0d079233f24c2c5790af6261c4c085b1131925fe2bc857b12fe26142d8898aa73f0cc416c534781e2128a916c66d0cee15ec025804f130e143c4af922d128d4c16136822ca52b32f465b831b18e144866678d0f079233fa4e7c105011e455a4d3c5790af601f403d85dc91e301dc07980ed10f123ae21c9402919f1a5438845a38316061c01645a18c5a1a848a245038d3a4c1227ec36b0d824d1c09e40538086014c6f2434ba2421462029c047008a38dc70a834b0b3e16842d188cf00a6) (ReplayFast.packedGroup 6 0x1352913d227231920160a888048e9700cc3a594e0825f1a7c26a84d907de04bab5fc5750c325ae2b5ec3f509b95aee300846ead731bf431d827d103d5adea1e945b07b6144426a545b8d06516a5b0c48909222d82b5ac49115555ace21984dc825f04bc04056b187b61372b57c6830c32161a997c625265d5ab628a856cad5745148ba8639176551162489444ad5318e48a256a7852a0a7430756a587ee11dab51c0a9089211b2b50c60b05b9517e143945ea61f02dc987535387b6116a1f5d35307d545e6142959aa2b7456c3019178ad3b17ccb4e569f8c261c22b4ed3e308de5a6e21884a8ad3309c48855697809601240f54801887e191c95a84768b3b1674400569584fa5a2ab31c1832cc55a4e350919ead23129c8a9568f8c5a454ab46c0b305c15a2e31e843f1081587e221961ead131ae4b43c55b0e615a163108330ad07180c15456818316113429f567f848a571ab3ec6390e2958162bb9604a6a7180c8c6439b87364d4a34ec5bb17d5088e34e82230659599e35c9666acf7068c0d4808f0329535e13294d6acf32e045d3848717f159aeb358ab0acef0c24b3ac18d21bd59ce2a895eaace3084433e56038616580ab37c183021159b6306844b089a4844016566b95c6121c56156698d6e19f2084c5530211599e3a18730accb1c74b0c5663897a154429f56618c1a14f2b2fc03b00720cba34cc699289914de2aa95ea82bf057c29b565d872a4d4a114c87524c9088e11482230495595eb2b8a9d07122d0ab2dd0bb0b41596605481a0acaf0e141c18ae6acab528c0f656538aee110cb025651815e11b2ab8c4472ae1593e2aa963cac9b1adc2a88730a78f01e49e344ff8e02190c27f564b8aae1cc2b24c1810ab5591e1d896458d721cba8bcc6b70aae45e2a39c55528e5590e7148ee703663de2b20c283231958fe181828721fe20cc10f84c4ac7b0ec4855563b8762155c855563983d61c9c0f6561581fa052cb0a5637abde11ba8e7c287239d04ae180812b06c60caab1ac63f0b49575617495d4ac571adc321962aac672064413563185d258c2b15c5572c5558c6318864aac5f00f401d85928a0b1adc282514187564502b16c6432c570ecc39a5285815a06a24f3c38f071a279a8bfc3012509064604e81a4831f19b418483a322fe06448fa818f22ad58a63bd87fa8d2716bc3495627826608bc1ab46938d661a4c1b286f0ac4b00dc01c81a0ac470c0c1bf56218d5e1692b0fc63d103d448e891835eac3b16bc9e2561b809a013c2d647b58c1a0a9a11ac2350f6a1e228b1c62b22c558661c992faac2f06cc0ff5557810e0364aab5615a6ae04e288dd11b03fd584e2da86a30d8d20ae4158648ac2318bc324485b8aee216ab07c48708b54c9e3499326a6870eb49a1560d9072219ab05c0b12c1346e48c65607897a19f2b02c6351081537e34e92d90a0608ac98c928529be10d415180ad2215580e186802cac031af42d555ff8c5e57e2afec33905b957ee6d284511b4157e62438646abef51043235473830651ca42dc6ab10b51d2e3d6874aab7b0c14ade55f58c7e1ad42d355f384420a92af8c3ff2516219aadec2852b7957be2fc860d055557b601d8037054557ae32183af215557a630a8611170d578eaf18a09071a2792af3c029032957960888194abc70e3c1c98a5ea6331a7498c55e1a06e114c6d355df83360aaaaeec21f05553b7e52482e913c938867108ede9e3b3c740d78e0aa33318bc8cc51638b6a1922434c86922c60dfaaedcc1f181616cc60a4c198b7630627b3cfef078e3d9aaecc5f30c02119aaebc3db08cd57563188648aba71abc2d3528787424a1aae8c04f080e00b2ae7c267049520ae415884aab9b05940a355cb849250629a1c6bd268557262da8c06ab8f0b648d682e0a8df51bc30191308b3b20e42ce43a7851a0e9c1c055c5872e462294fd153095e4a7c43d55c39082212aae0c163028d50c617494308a6f040c0a344c38986112c29b55bf888e02c49da55bd843e084aaddc1812b730c0c86f55b7a8621a841e185bb2b6b4dd42d054318c5a18442d085bb28614ce699c8603239d56ce85693c52b6310bc20451a785d2469aa3dc30906fd4dee313947b26f60aa2a2cd4590c9104d602181348133182404c421984b20862a92c14d2a494e7620a939c8227053c08954eb84aa53aaa65c0692995536e0a994daa75b10cc9d65251809e4942578c61515e11f9622087e4ab33109cacc53f183724fc28f7c10123dd500612a9400aaa3035caa85447a2de511a9dec4192779526e080949aaa2b0364a8a542181a250829e6c14d2799514e31c9452a33709d48cd53fd88764ff2acbc4272b2d477e02591deaaa7035caa954ff81ae53fa990c579264153be0a894eea977093ca5d54d781d2535aad7c15302354e16068938493c710644f155ad82a2432211bc255046d4a3e351928e919f187c467559b84de566aad5c16f2a31542e136950aa75309bc9d45505886a54129afc24f26bd23c62fa88f090f317d443c543d8c2250f2a63c5f5298d45de1b2917690cf18d4433538781a24e1a9b8c0d726e14db6071936ca2b31a3c8ac527f8d3649fa424c14b1091211e132884680a7010402954a381ca528a4efc6b513bd4b6634e92d8ab17188c85c511d8852447204cc11101320652710c1b31c41473e1d290d6a397)) (q (ReplayFast.packedGroup 6 0x1bf4b4a56238e9e587e0fc857290db21b42b8560da012160c7d65575838a55d2afcc3f72c6921b643692c6abe716ecafc4b4590322d12af8c38516294ae68c592b8abcb0634b309622a8b710fcb5f53618d425a4c9b0945aab1b0e1408455718c760e548c45375ac4e13aa9abc5552c594b7613e961ea5a321fc1cf52c181fa052c9ab459d8b3a13aa959c5b114894a4e3169188a4ff16c4433516d8d5657c28aad34b2361432e2d896d2981b583440a4b538b625b525a8c42f04de178a5a2c3c30c912cf635186130b6a4a4a599d6dd104d2c6622192b296171a849ba9692954316d42d88c0c8f771a4437745c98f761722521c1f9072e4b42502c2852be52446216840c921f07e4521469385d24662084c90f12220424609927f16a104260848a05167a07e45508b0b0d261a6c34b8b4516a218642a38b19164f12148aa469395422c2c59e8c1316a2151c933869302625bda349cb3d0d262ccc9608b2695432d4c86589110d262ccc859890f07d2168c1c492dd15412d4e34995bf16652d361f495be964f21d43a784b709b214442b64693964e2d4c59e8693161615040848a0503f20e5c5a695e4969f15048a3933f0e32205c32d926a969b208c4109167217649ac32d8718964f2cf43498b0b0a820424502958d2ae22d3c39b8b51169a07e48b68491164d55c63498b0b167a58ecab88822ac7704245028b3d03f21a4c58585412bcb4b042b8558d963204245028b3d03f21a4c5858541090a15c441387f125f25ada960c485163145563438709164f21b42b84a5bab1a5792349cb3d22aa304c52d8109140a2cf45a892c110e621d4418874f2c764784b7b8511167a04c497684d7096a0f6c1f98b27168a145434385850d262d3a52dc1090a5242942af8109140a2cf40fc8fa310a6296ab7ed34d2761296e58c8109140a296c05b80cb1c95598e09684d6a5834b1c5a2915f07e6598c3408689169e4b0455056f988e63bfab7bc38915415ade4298a5aaa7310e4a9c56679c9a06cc786535386ba1a1436352b38c724a7a22dc6b30de104266098b5125660424435916c8213116c5a98109164e42ec92d8b18a5672cf42a3854316162ccc892c1832165116e5a8845b224a45a61d89666a24b116c5a7868102122c9c3528b3d0a2a45a42aa8b1916665b7c409918b101a208436483c50add116e5a69169167a184c892845b0766296c9598b18a2db243c4888389258e45b2959c613091258c442687e70e9a4aca8b4cb3d0a8e150c8b48b0aa567122430996fd2dee4d4c585445b8c261ab439887350c862c6452d84892c625c144268b0b0fce1d342a396ff08b5449659e8109164e243c488855516322ccc2a184af224a49fe1c4868722db2a8486e8b44a2d351cc59945058d421c52084cb3d21962c648b68b0b0a0a2d4c9598b4f021245a4435918b2176434c59984bd0aa649c28b4c521258e598c5a2916924fe2cca084c1090a865be2b31c7092c77184c5a652b38a0a2d4cb1d86a10e2a21ec3a6887d101a1a048b68b0b096a598c2a98b330a864b1c95956638d025c0c30b92b2a2db45b42828b52a2db2c648b6966f166555c63a692f7219545562a190cb98262d42467cc130e7914161d88b19169a2cf42828b0b0942185421f85570d6e2c6424487350c0258ac52d963b2c62212c46796631665233e3f586fb209e34dc23e82bb1081141628286110c262d144678b508a0b155c35b8b19167a122439a86012c56296cb1d957122aa2ccc2219631109621543f5874f08fa11dc05983f7096a07bc8658504aae3155cb158a5b0d6e1cc459e8b1909125c145a781732ae25c1c5a85571891255c459984432c62213c42687dd101a459c29884ad0cae196c34b96b725674acc5a257078aae58ac52d86b70e622c642449705169e58ec340970310e6206432385af0b76457c5a25703ae061c22b82c73716a258c4426874d2dfa5c0e2a1919d16655c0625a85210a115bfe1ed96f6adfb4b1cb7b83f316895bee32b87088213150c0848b32adef4b1c1c48b4525b22a82b1dc6292dee296c31d963b16a55be60c18b32adef58ac5a9863916315bd63568734801b1e1c3d9800cade7021405c56f18d1a1c2ab77c433007a012407491d0addb0f04814411982ae03fc08c56eb8a2a48d2b74c0110f2a05e2262c627050e20cc05883f30442131423756e78d3e0cba970c1310d3e4b82114c81704515b7e25791b4a1bb04c496c96df26320fb486e56e581fa1d6ab71c4892079594e37d96528d331bfc34c5431872a50c2aa8c0892aa15b8635496a8ac971adcb25418f8c0e063aaf4c6132bd1542e108950aa82f0114a0b44fd82a213f294cc683253146a633591a8adbf188409892d904560aac98c83ed014e472a947c4410a82117a42fc5b310be4a3ab6ec7f125f158d635a9634ac5f1874b1756db8b765b525c3cb8d0b762e1a1f5d5ed0e060faab6cc48508b55b5e40c96d4a8af18442dd945b28ae5b5631784890c8d5b4e3158646908710fc42156d18fe61f0ab65c0892d955b3e52385b514914e2e07e938aa33318548cc516583064592b57c4270695217e42f96aead9b0f441fa54838d36520aa59c1d529655b2e0dc8792ad9310dc16f84a28cbf197c93556c78912192ab62c4910c2a192ab61c62d0c8d5b062448b8ca8bb1214a2e52b38d36457c1f985af2566) (q (ReplayFast.packedGroup 6 0x165c548556d8cda199ca68c73f0dd943fe01d94cd0cf2199c19594d104d60a6ca619103020655b492681970e7e43faab6c0e92ada0bda881c66d0c0e19e42fa857b0afe440aab6c66d0cf20b3c166834ea9a319e4333832b0c0e17d4154819d298b534c65e83c31975479666694c5197543fe68783c5199d27264e391e516b227242fe86050cf217d487f5321839a081297ed4c30e7d440e881937ca57f19dc333926b88661362922c0072b5d47961c294c318414786377843b238145ae08594d0a27f19b42bc857b0cce176413490cf8dde3f7e21d85dc95ef15e48674aef887244e21d3cb0115de16cc57b42939fbe0e9c14950cf896a1a6c87550978c2645aa7efc3a7031e2d4a60fcfa3213e15ac84a4b53896a307a59ec5690ace423a1d3c06f007200f492283a3227e099cadd94dd06d50a4e92283a3227e099c35f830923ea0514add8181293e52841d383812b520a4c06481ea923f1484375490d909a1fb43179199247e0b8c97e48f98cca19a48f244e589ca242241fd0911c9211cc84148258d022cf22b6d099210e11cc72644e5826e0194027804d00d201ac2b6891d09ca247ca8f8109122a23f4254848920f242647ef87370b2e178484b44e58ada247409b806700d6144441f89010a4e243447c84e50d9a2d4a272c04f00963c3484392bf09ca240c9358541231620844124b5391f204dc032804f009a01ac3718915095616ac248810920f20ffc47e490d80d6019c41f85270ada247493186e322be24345a988fc907f04dc027804b096a20fa412d0cd11f915b609b804f009615b44818825097a20fe35f850e904b15b44818825123e04dc2888901233a23e42a388fd2ada4332412c13700ca013c035951f0212245447e84a909121c2448083ff20f11c2635b84bd23c915b647e8543026e14448f08443009e012c411882122ce42ec8da883f21a612b4480891f0d6e143a279c6b7096a479209bc13711f90ae68b3874d24d6195cb6e4137826e242428882b92b6a247438486570ca214848678901264215b441288210ffe42ec273925b07fe13ca990c9090a8e4c8447c55b5826e0ae43478909009e013430e85211202433c38586e30d9a1cdc8af85ab123e23e40849389887e514a384c1371212144491a88f90e124c8630f890900ca01ac2a18903088e0fcc25484668e131444484870910ea1d3c8f0c56d219f122448a47098e12184c48a44f3923e547c08442b980ce01ac29384f309da245c09b82b90d021a1448e88d90dfe4c8215cc06700d6149c48b813712121444609891d246a23e48af85af0572247c34cc6a12712141215cc5af122e547c2a885570212240c44886a30a861b1443291e0826f019403584a9121a24242888699123a1a1c15c8917219e21c4435880d2176141448f951f02121a8c09b45058c721412867c90d0d0e48d447c92c70a864b4c48142b9921a1a6448e86170dee15d4484804f009a012448a862f0912433c48f945702121abc2d585ad0b5e1b8c32096d51c8241f47f188bf109a11d415c90c0a8af185c31985b12dae21fa867c909122a1224486806900d6547c08485dd0b62426c39386e720a20edc81d4699921a2424034806b0a221a6448f951f0212433c48a85dd091216c484d50cfaa3e042439b891528ae245a34cc90d009a012c2888639219e2d4c27684f32b6a5a3448b86830d421c5443e880d217a1b2446c835926fa1a62b46c8911212019c032804f009a1b8c35d8915040a042424481f90b623e52adacb530aa656d25a9c90900ce013c026806b1202149c92d86e30d9a21fc2d58915103204243088b52ab6b1c4c28885590a4256d448b50cf921a433cb468916a19f1c4c484804f009a01a4035852124c624042ac88f9219e121421f85f308e216a4a298108ad1b1444adad361122955562d88108aa3f18fc35a961aa4af495c7d34b4583663e1c2398f908b431a04309862d0d4216841db83b928b1168634086130c5a1a842d095b5168a21fa9e1c03b2a3d4796025804f0a1d25464a989510059307e34890ea98131acc42c4be389c63c325aac04f2aa926fe0c6837c858b26fc5aa82c52cee2f8a4dfc9bf07064f0a5dbc22f2d192be6221883f23ca2b924e0c16329e10b1660982c515f20e2460f42c5858a05ccadc8b55137f0e1460f42c5983e26fc4e0898f0a860b14297881710ea4b1c86e8c08858b110c5db42bf858a17b415f5665871e0dd4221827d02ea14c41e3966510295b762a29264a7874f0c57c56d388865b7c92e847e95cb1aac572444da3561c0c29c853d089611342b096030d7219f2b5fc38d1ffd5ade25d917b22c25986054846ea27315ec2bc85de96834724125498facc2263c1c28b40861f304c3a14291861e0a441c04bfd87da1372572c63522712646134834c931f263c5728c1307122ff24c7c991131e5a56adc8189030a455c88b83030d3e1c149708131065e087c8bd9520ad27023c016566198262ff2b03c7032c0d58ee34f803b00720cb2a6fc62129bd3ae670081bf1d7158de7128ee303663dc29c8c20927224d7aa2bc6a328ad2c9e30b8547164d589e2d98866abe7189cb1b532b895e05d42984c018aea589c42595f28cc319849954843873207e41ba47978aea1864421923e8cc31984298437582ea110c600879722ce1f34298866106e957ce31795f2ac4f) (ReplayFast.packedGroup 6 0x120406b857f0afa333c44485a30fee15142a193b12c521262444c5790af601ac034804d1112253cb6b86e30bbd1fde4a195852be1127630284810cee05cc29e849d0fee151c2a192bb16bd1fde33b860502e614f43fb94c317411fde24e86050902150495d94c316cd1dd6393855e8a9713d42ad449d8cee18140b9853d011202cc20b80d70af215f4333854b089e0fd40358435086613643fb94ff0eea1f8c24e8b9d0a8a15e42fa857b0cce049c3888bf7175a2ecc2d88ccc8fef19dc2be8579089e199c1fa843309b219dc30281730a7a181c33c85f50cce0dfc38887f7163a05d45d047f78a8a2c5409883871581152e30281730902105c06b86070cf217d433384990fee1fe43b587af2aa60dfc388854b070a4aec582454b8a9605d458e4cc182c24c82656c57b2239326e6ad8a911a8131f62bc857d0862492262dcd3908e634b261cc1612a55289e025810b2d25272637185d891133314663804b009e04dc64892051985045e08b88f0826f19b433b804b009e142a08bc13709c2348c2bd948d09ea346ca498c9b139201240268c5b19ca045c660814d144e034c61c8d250836165c12a888911521d2467a8783195a040409d4c39939201a403585790af6177c3718d26822f27240268ce500d201ac09b8d231a42523468d811718fa181433b85f50af6199c0cb853d0e2225c42908597227234924e4c11718fa04c44e48bf11981272608b8c7d0072049c8ab8083026204dc69184f519363484270814d144e341465681010f2604ec3c291eb139230e406c80a10a8247ba4e4c1371a4613d464d814d09c2289c08b8c7d026200e409391571a0a32b4080813b0f121dc44e4851f291a346c0468c5b2aa64d1c68e4d05822e31f40cd94c6936352644c741379a46045c63e866d0cf204dc0af8d0506ae34444d8971d0ab9344669188f1291a346c6828ce5022e31f409b815f26fa15ec8cd8d250b2e326c02480651152316c0d990c7198125c64b889870a8626e2682c1371a4601342ad89b1822e31f401c89b0826f348c09b81cf03ce33041dd8d10826f045c63e8c9b19ea32b409b807b02d2522267acd23022e31f401c866d0cf204140bf81e123ea455a09bcd23022e31f401c86770c0e19e4333817319ea06740e981d506fe34441b8812709aa04dc9264cf582e6348c303867919820dfc67a8d049a3f01249834d059a42045c63e94e70ad2159c1e28d1d1a3e349c68286e7148933d608b8c7d007215ec07080df01a6347467a8c5b2b4601240f48d1b17be3444a6b8d2506e23394a8cc597021129160b59518944f045c63e81ad036632b4b838c5a943f291451383ff143d52662bc857b29315cb60819156935f040c4d7572b8262531ab83c0492e0d5a4e2bf857d006e5a4a8b7c265059a45bab94c25f279d077616781dcae4f036ca5c57258ef25422b91c45501495c86042809eae3f039cace4117822e47fa577c2750dd22bbab8ec7271a4d5c6e0e58204ae3303743aa571781c207fab8ac2cf225d5c4e02282550ea95c4609894b6865719e4333832b296d5c3e0bf915698ab034c06f8c5497ef00e45fb513f8cda199c89f86ecae1b16cc2d882c4ae135c240d681af18955c2e024804d05c1478633685790af6199c8f086ecac7758ec47b52db8242011c20d92daae1332440dc8c4eae0f00e42bf857d012204140165705992a328c2cb8c9cae075bdc69456d7adae330ab7fc0db22315bde69d859719d15b5e65c859719995a360f082e099e3356c67885971a61598622c911899bf356c693858319bd301e6038cccaca3074486355c98af215ec13a84350bbd56ee30385f5055556d65ae8383160555b65bc8bfea99f46c41544cab995232ac1e48ca6a92f181c2fa82a6a91709a412553c384ca45ba97ec2db0769492623283f4a3ff19dc33384dc9a9334ac2b48d28988f15ec2be84f70819306e0799320981f19dc33384d895530e141c48aa8980f525c65b4bf7833a065c9264bf1833a531a5ecc38316b92ed62a08be896f32de42a191fe96f32f642a38b78939318142fa966088e309bc9e1843b08e126c62bf857d183526be0f294ec934f18ac3178bb491e319dc33384d490f3039404043a7a5fa0e9c2bc857b10f2176494886e9087223c46a48d410aca353a478c3a70af615e443c85d906ca2ba4a61838917fd21e64e485790af621e45f8948b17ed21e61d389c91ab6303c92489c90af615e44d38c070b6e303c1b289b1135a533c66f825b10f2148c1b448798af226bc06788f110f2333c6a081fb092244640568c46934f303ca678cdf06ca18142bc85f50af615f42d88583137a26ec693843307ea0da443c9650874f19b433c85790af6199c1d385d9134e494497e86ef227e10ec1a783532642523aa68c26922dd49462bc857b1a1f01e403b85dc981f15ec6074c1b8b4646aa607cc0f0b7616c460d4c0f8af215ecae48c0e9523191467f43a78cda199ca6194d11522530c39d83a71a1e533401c810321ff455c30385f5014e0aaa687c66d0c0e19e42fa857b0afe0d449be884705490e9e33c8667065a15e42bd8d5b19be343c645831b074d2a4633686790ce615e42bd857f0cce43fc116833100fe0d3c1a994c32b6a042c0a1814124a255b439d90df076a356c6878cf11a620abc54855b5807653348ab80a721fe531a548c3a706ba))))) (q (q (q (ReplayFast.packedGroup 6 0x505a4d1c5c9025e525a2e4cc710af215f42e4815719ca331a2e4c0490afa15fc01e808d005a03ec6388cc5199a04bc65b825b0b92038c65d916f197208249c78c71063a32da2e4cccd025e32dc12d8cc5084a1724024857d0afe00f4046802d01f61d6c63845c98cee199c0238043198632442148c4709b104be6668049007a18142bc85f50af615fc2be812f198a10945fb8cbd04c23494638832b173a00c40aa8cbb23ca11b407180e5011a00b407d8d27198e1724360875b13665c344d145c98866331465d80e323ca3334212803d0af6348c29085250e8a02046618263008e5b5c2e44d27997a333433686670a221b0c3788d229a4b2fdc65e8ccd025e19b433384cf2e0e331c37886c31a460a6c0d24d23a3ca0b125fbcccd025e529c3028bf69997012401e86050af217d42be843302e20fd443c846c825f012401e86770af215f421880eb07ea332c1369305010205c40974ccb997a09842bd911d1986106c02385790afa10c41fa844f18fa30b466584cf18e20cac0aa96ff1975332e2bc857d08620fd42278c7d185a19dc2bd8667198e1364213815d0d865c1c65390b3010e028c3b288090a36138466587451986156c27181e519211dce05f8773199d347613a910a9a3731f42188d05185a32ec06d85790afa0fd422784cf15de31c465e8155014a1d943bd81210626524494a4d11995e0fd2548ca911ab532be30285f501ea51e262dc57f0afa0124046802d0cee19e40e581c502292d7e21a854b8c0a19dc2bc85f50afa199c2a54773822e2d7c3b949718af601240268c5d18d23194629859712e11dce01e86050cee19e42fa857f0afa1dcc2678b9d08da31ac024937f011a072c0e293628ee731ac07386770cce1dcc0b384d88ee708140e98d568a970fd426c819d08d902fe08b80bf0ee6045c0598caf158a19dc33384d90af6447462d803d0c0a15e42fa857d08660fd423681990a9533a669d84731a5d152e33b86790c0a14f42a581150bea11b4076857f0afa5a8c016952f0cda19e40ea91f499cb10cc6884caf96be045a5d8c14b27151fde3fb820496bf10c407a84a88a97073c2a547738af644746618473198a332c2bc857d08620fd42278c7d185a557c3b2877b0cee199c3b98c7109b206849d8950719211dce63e972a817f045c2bd80bf0ee644746614773822e15e42be8773086231f41fa844f195a30ec9c281ab01ea2d7c64e816104092d7eaaf87650ef650849d88caf032e31fa339c04f0cda19dc33c86730cce493409384d9188e493a3fbc17d2e1d1dce08b80b3158a33940588b9c893b1d9c04f40bf8166045c24e87f71a3602fc3b98ac5833a2d7a3b9cd1b017e34ec20d83f70bfa02cc303857b19021dcc68a8ac517625c0c67482e1057a29b25d8c33f193e06fca5f4ac59a2a342456283bd19f12b166848c811a7600f433686790af215ec333832b19b20cb418d8ac7158a2374b7b85b304ca2b2c378843323cd1dce64086790af615fc3338773108e5c0c5d88d0906563364196831b158d2ec62bd894f007a4afc42247739a7601040598cf9296a097c3b98a1b0676327a3b9cd3b04be18142bc85f50afa1dcc219816f07ea11b450d80ed2642327a3b9cd091a7619b42bc857b0cce34cc37886c317625c345d540bf8cee15e42be8667086203d41fa844f017e4e140d587732a5e13623b9c167017e15e42be843107ea113c9c281ab287102fe63e8041188a106c05f8c3301aa097c3b98d1d02c2070ca1c4d1d98fa30a40cb8c271437052cb72477381aa10c463e803d18561dcc61481b929fa1dbc3bd87871a391dce615808904be035420d80f5008202cc02591df02c2493407d8103184e1d6c0aa8c3521f609b46188c2f056a082405e82370f6e1dca05fcc7d188a10c4059803d1a4630ac0448d25017e015c05d876f0ef61e1c68e8c29009649344228103186a055461340bf98fa30ac692803d0af602fc15793c31862165c15e8c371a4e073450d4d2798563494059866d0cee19e4339857b0cce310c0ea88a92362059c9274d2398fa348c0e48c42817f31f4059803d1856349404480bf0ede1dec3c38d1d1852012c92680fb0206046c6134d2581ea06f40dc8c37198230a2691c0f50cee199c10281971a4305bc26c4d1da762040461394ef1a41346e30385f51a36347463e82a89a43133c61f4d1d8af215f421a8d119a220fd268dc4351a09344630292ba9a0b15e42bd91c0997f03d486347f78af215ec2be8cc5086231f41fa8c2d089e00bc04280d101421d943b0876b017a0abc3fb94d119720ad48e08cba8fef1dec0208ccd08361fdc66384cf18e24ec46488cbf197a05541308758997f0cfc65c82bd067632fa3fbc41b0f66010433b86670a22566426c8cbd294e32dc12d95a119220cec19f8cbf280232e224ec49d19921fdc08b4cf59a8e138c65047f7816612043fb8b5e99cb02cc5af47f78c0a339224ec60507ee02cc2408417022e12743fb8b5f19cb06745fbd2bb17392eb612d875a973b19dc2bc857d0cce49ac1fa4b5f8c0a15e42fa857d08da0fd403592bf1113049c5fb47f7994e1fdc06b84810c0a15e42fa857d08da30b41fa808508aa02842198769198e1f8c2b284988fef00f42fa857f0afa199c5138c910e221fdc4ac96930b4605f451081bf199632fc3ba8cce8fef289c648819b18e2) (ReplayFast.packedGroup 6 0x2fcc05790fb19e1309e08b8115017e10cc0f985790af61764371948e825302fc09781288ff304bc05f80e101be33e20fbc1170af6447408b8115099e2e7422780bf190631fc0fb8c810ad204bc63b80df082e309c24f87f90f5e153c38383c9078231e463d8c8b0dce1cec3938c84984f04bc08b8115099e31dc2bc857b0c8a322c4e48c8683ef02fc0978117022a133c63b81f7190e2bbc1e48c7883ef045c08a84cf18fa309c01780bf008e04bc63b80df173a113c219803d0bfa181c2bd825f083631cc63c8171181e31bc63a80eb0b2e0b6c624955f056a1d943b08a7f0eb21dac0fb96f298e704bc08b8115099e31dc1e480be98df106c0978117022a133c63b825f18fa309c05f804701be2e7422781f3007a31cc6248049223206840a6916b18dd31ce08b8115099e10cc0b8803d21f631d42cb8c27025e31dc5ce844f0bfa181c2bd80b32abe0ad416d876511961ecc040823704da08246394673995a045a2efc0d92a124d34a9d412f8bea045c08a84cf173a1814097846d01ee10cc254412f81de0a6c08b8c7d022a10cc26780bf007a19e4333832f0bbe04bcb7791d10ee6012c026804f0ce633346698c9d1896324c239831d11b9334e05f80fd2762536c3be81b30f563144a5d8c52999b02fc3b98c61193e331e0d995248ce7013c026803f009602fc3b98153022e045426786670cf20cbc2bd8d490ce633646308c9f063a06cc9c588ed07fe2372339c0bf0ad2105c66d8ca119d6093c50d412f817e177c0a98117022a133c14d812f19a604843be8673199a331c2b48cdb1a16352c12c948d1a56011c673c4172345331e05f811718fa331a672c41b234533360fe80be8ce7045c05f8c7d0ce603846634673822e04542ef80bf02a615fc2bc829b099e334c09087790ef631f4219857b1a06211c66391c10ce5331e1e28d088ce702fca5e8117022a133c09784252e2619cca0394a48bbf045c08a84cf01de10cc05f803d0bbe012c8e894ae8bbf02fc08b8115099e31bca5780bf029a045c08a84cf18fa3204641856901de2e742278433007a5bbc8e88c49009e06cc63f84170bbd32be670829b243d31c630385f50551077607481dc98cf55943aa4c5ba48a0282444c889067e524a61ac0ff0eb5303e2fe86070af615fc133824b21f60ce407b92ae97ef138c28c4bc380965cb25afc1af2aa52b161e48c34822b045c08a867725da31f4a6349a3835a152a4b8c0df01b230ca3fbc1b3036e328c19d8d16822b045c08a87f7007a18142bc857d25760fd45ce806b024e43fa444c047008a339a402ccf51a55045603f806902291fde33b85790afe4bb411647a38f920d7a3b9c0e1299119ce2bd857f0eaa487c681884729a5177e6248c7f190211cc3d1412f806200cc639412999f2048e1e48d08822b00f433b85790bea15f433383f509b25a8c0939156817f045c09180bf022a04a40ce867725da531a094cc0f022b039c0b78205007a039c21984cf173a18142fa8c5b095211b205fc129024602fc08b812f022a19dc3338d20822b177c62482050356045402594bf189504562ef8205007a1fdc5ce803d0cee19e40d380a922ae04540e78c668bbf15e42be80791a2104be01e85f50cce2b140cb91ab033a10c438888890ce625c2094c123025204bc9dd88888a970404402412f822e02fc3b981230252303c21a82190afa15e41fa857b02de1b8c65785df04d2081409781d518cd04be3368679069d04a608b84350af215f41fa8123007a18142fa80e7025204bc2a5816f08da316c102454b822e048c0948b5e825f10d4267854a8253048c0738117086a12a2091c773017e045c33b8667189e04bc09182190252346c26c42198dca5722094c1170ee602fc6278123025e10d409491390dc6303a094ccbd18e205542be8579086a0fd4024803d0c0a17d42bf826904de32e465b929508da023401680fb023a08643bf41238af215f4097843507ea012401e86050bea15fc2678cc713463314236842301ca023401680fb0206048c0948c91216a52440a8824d04d209cc65b8cb9197600cc10480e3282d268e2be8579025e133c663843507ea113c2bd8c7d223a43546828c2d0bba330c65e8cbb049a011c20c815d2dfd04be09785c988624e0a097cccd025e32dc12d8033009200f430385f5198a10942e484cf198e268c65d91e501c62f0cad08c910206455c04682a69787038c2678cc7009200f43fd8cc90aca049c24f915708aa023461649a38b923314024803d0afe15f44d180dd185a0234016810322061724024857d0afe00f466289a301ba30b4046802d020632442678cc7199215948b780e90cda19dc2bd8271221610a466196d70a16138c5e149b3872204224d1c12f196e45bc65c820901d217242678cc7199a3314212825b0066012401e857f0afa268c616808d005a03ec0818c9102a2505a4d1ccb9008a133c6638ccd198a109465b825b0066268c8d1880b136632f4acb8565199126ce6668cb7197200cc4d1820904e2442c21494eb1985268e2678cc702ba32f4138910b08525b5c1f784cf198e15ec66484550aca2df22e4cccd198a109463885c9185a03744d189b302aa055c65e96ef198d26ce0978cb722de32e41048045199a096c019803d0eaa1de44d99397194d26ce8b78cb901d201242bf857d012245ac0168c9101f6)) (q (ReplayFast.packedGroup 6 0x15c616800307b6181433b85f50cce11bca8884d480af016c067800301b2034c08b8057295a30940fb916f188a30c408e8c3b079e165c0948c2902ee30ac08081ad03c610143c6949483c7047461d84e327ba30fa0bbd59f188504a606c8057022e52b40fb8c4501a630948b78c31023a30ec2cb8177009245ac0944177800615e42bd803b02ee267a094c05701b2045c0698c2522de30c4a5681f7188a047461d85970c0e19e42bd8c2b06fe04241b88129186d05de2c18c2e82530b3c92f8c4280af038402b81170ee604a41dd8d1482530b3ca5140578afe045c2bc829b01a6000c336857b0cce07dc02b8c6918a2160c08e8c5d0252318c0f1804d108e316410c8a27067e31343788c5702ee06c43618bab147a0ffc0a28bc6843331646318c5d03e6000c33686770af2312c28584e3277a06d46248a25139e07aa0f1c0d300ae04a408e8c5d0006045c0fb8c69053631442c1805b00b2033c629859702ee08642e381e31079086613885fd0c0e1b0463582f729860b841d7873a82ef318c634866d0af215ec33386f118ae1b0c601412981a6015c08e8c5d0006045c0fb8c690af20a6c6288583006e033c2bd8437043205dc6298597134204a210cc4370006034c02b811d18ba0f3c08b81f718d20a6c6288583006e016c067804b02ca02041328c530b2e08643ed83e08433082402c823883c71e9c9cc4177809a04a68e8910280af015c333800307b601244e7867709b9015e0248037011a455c08b916f03ee0a6c02880cf0cda19e42bd8129235a032415782cf10a2078c08e81772a9e015cb168cd119ae33541d38597136505de07d80030c0a19dc2bd8c8f1926325464e970504120f3c11b81090a7a05dc3d8411d8af615f4ac0405783c6023408b80371786553c642808d0006160c024803722ae03ec8b7831d00ae04743be87ab29c233b20f1c117011a033c06482af0252012401b915701f645bc0fb829b00ae01646518cef19ba2f0c64381e3023a1ddc3ae955a83c7321c14d935c818b078c16780c482ef000c01a85790af608242c1874702ee2f6a0fbc4391a0904a6a02808d019e04a4064412f879e1002094c08d009200dc8ab812901f6015c09c4129822e0b3c157916f053601643c587b707763354aad8ce2824708d409c411792e231540248037011a455c08ac00307b619dc33380bf824e1372001c117017e04bc001897118fa1fe2001c003025e31c2001c003017e07dc0978117022a10cc63e8219188e289c6a485b9008e54243be81290ad233e40918d408253045c08a81f7017e31f410c8a270b7254243be81290eda000c2198c471a92011c0b2804b02a600c401e8d35082e2d7c8d18c65049a21e210cc11718fa000c05f81f702a600c409781150a1e1df42e08d3519f632840218d4b1a9e52346a484172346097c12e8d4d0432342a2e0c11718fa143c3be8003017e04bc08a856919f2327c69c8d41008652346a48123824602fc0fb81530062045c10c8d3b18ee3392287c00303ee02fc28785692762327a287c1f727623282094c117022a07dc05f87792a12000c2678b9d089e04a49d8850f18fa16e45138c9f0ad232822dcc003017e32c42b48cb28a1f04546158c292a0e310a001c0bf03ee054c018812f022e04542678b9d089e000c63e89710a1e19cc2dc879d0f3e04a46199729187516e605f8117022a133c0018c7d025e25c40fb8b9d089e16e43bc8129276230cc3fb8c2907820cec61b45b9817e07dc0a98117022a000c63e812f12e219cc28785af006210cc01e85790af6177c0b88c0f19c222243aa841b1a621b9c4c785c10b722faa2efc0bf03ee054c08b8115099e000c63e812f12e207fc0d5850f00622e7422781f30af61fdc3fd85df0a4232ac3a294f7292625fc13083c90eaa106c67b497f83ee04bc05f8cf31a0e326412f841b27991fee08b800318fa1fdc05f812f0a1e25c40fb8153006215ec4c7911d0ff633cc683825f008e106c3aa47fb83ee04bc08b8115099e2e7422780bf04c20f241ae8cf708364fe23fbc12f017e2b14619450f817e045409781f30af215ec28787f7139244823fbc50f017e04bc4c5450f817e045c08a84cf000631f4097897103ee054c5ce844f086619b433b817115de311467e87fb0bbe0fdc65a81290f3a07fc1e087f71ab6345c63486e70676567c2878526825347ac3bc8c5a800704bc08b8115099e2e7430285f508da1fe461389b1000634ec67e8c7504ba3432001c9b1025e04a4001826104be33ca094c9b1084a04a2001c97f03ee045c08a87f9017e26c42fa84cf173a18142368153025e113c0f98c6f186a286c0018a91195526c62fa8c270ff2045c08a84cf173a18142368c7318ee26c463ac7fb008e105c63a4c77825e045408b85fd0c0e15ec2bf824d19c2332cafe824a98eb02fc0fb8153186a286c65a8a27194526c663989b1082e011c08a81710bea04bc61387f9022e133c5ce860508da02fc0fb8153089e10cc01e80af21f632bc61a8a1b000632a4548ca27192d26c65488c2713621fee08a8d2f291a354a001c031084a191424f87fb0ef6000a639ca91184e26c469d4c6f817e045c08a84cf0ff217d45ce860508da07dc0a98c35143632c45138c9e952304543738d410af6045c08a85210e8a17d43738171025e309c2678b9d0c0a11b4219803d1522) (ReplayFast.packedGroup 6 0x1bb23e0c013009648323d8c03508a6107494e478d8be648523aec47321111c2e727905f057a3fb2363c615056e0aec8cc968b10951b16344969e8d471ae41d29212846b184460041f78e5e17cc3854073862e0c7473e40718c220e5431d91a7229e45d2036c3191cd5004eaf6801300da01c417b406f88aa400a01ec5470922425201dc511217900e68cf80378f825a7a00bc87f10325b0a00ac62d0c91004e00b8013007200f40fb94dd002a2594354806f10fe206403989950506270c3168611006e16bc2d88234806f00dc01d86470c921244171850f127101ce00a803d002e1a4401d92d7135101be00987150c5a270a00ac015002e48849438283242218848ee4015802e1a4401e803929ba005426b84dd0cf612dc35180730b02004c389803b007a01c42ee873f0ab201ba351c6b3278a42b412486e906a64de41d694148d2f010c50d44db8d0e499a11bc4410a8a4a7a037d1bf2151005e0388073046e16042f1875d002e08dc26d80130d424f1449785b30d2e18ca00bc06f046e136c36286a30b6616bc11a85b30b5e004c97b886b2176141400b46c5846e16043ae80130e2601b403880730bc612ac3a08037007a3724839845321351a8e11b84db128a1b144c1961d00261a8435146c580261a842d986a38a0a1a5e3418039007a21f440686c50a22135a2efd0cd21b6141226dc0130e261d7411b898f00de24d42c0806d007600f40388073058a178c25587390922470c84d432b8cb6467a11bc03b007a08dc19589a4846f00ec01e8237065625f211bc03b007a08dc195c69b25ad08de3ae8013125601bc4d492f710d642ec2828948846b4f144db4017a78a2532009c039007601c40398013002e27344e385df046a24f43e385e300de0cac34f88f70e723a6c18e8fc680df01bc01c803d00e61a5c26b943f09b908d600989c700e2005c03984db046e178c4e685df046a4f144dd862b0d4626b43418615006e00ec1418625054e0b8c1ae9458846b004c11a88f68d47004c00b89cd0d464f144dd44db802600e401e878d11ee1a7c26d921712f1136e3c68013138e005c4e689d30d02177c22085452dba21c4435880d2316136c32d852a89b723dc34f8039007a1b14363851106b2136c33d963a8f1b004c1c489d28bbf01bc036803b007a01c403985af0b7656948e9432b80de00e401e80730bbe486218ac69709b9005e01c803d0d22485c009803d007253744b4806f00da01c403989791336488447b875d127a49bc40b8875002e474c11b930d13a5005e009875d127a25e44cd89c7092218540368073095600f401c94dd12d249bc40a88311026488447b84af0df6005c2c0868b0656161cad9803900e201cc4dd85dd10b60c54746475d80da00dc01e80730c1b12a4234452d8aea47ca009c52d00de00e401e80730026177e25a85de802748643d8860d0f1a14b4009806f007200f4039869b0eba22bc44e8895114222942a18617258e21cc40c96db11551ec62968039007a135c03780732ce6149a306c039007a1a5c90b8697007200f43d8860d096a13723d8c52d00de00e401e80730eb91e36296801300de00e401e8073116a1d76b1585df8a4e135a296c6430d5a177c29683b32b0e1cdc3ae4773a38e49ba3aec06d00e612a401e803929ba1d744b2899512ea255c4e18773127249bc8b3828312191dce01b803d08d11d763ae8389244223823aec03d007253741c29127007a241c47d891311fe184ca3286890d0e235c96c890a8a5b177c009889d007a00e4a6e88990d2201bc03688a1040a14b445a874b8e6e214a296c013007600f42a1852d258e4b5c452452d8a8612bc435918b0a5a05ccb12474783723af2361c31d1e75004e00995ea8ce719ec26e4013835600e401e84d7245e19cc361806f00e6149c0d58015002615440ca96248d87190c037806d00720054009803d00e60a341d484d70d864c6ca768527096a031c26e82dd0cd61a7c8d283508d8700e401e86958cca19bc26e4673807a00e4a6e85df035618362ad95ea8bbf00f401c92248b8f3c546fc8eb08b83096c21093cc8b733d047ca85831efd143e31382a6865716bc9e2832a874f021406893f32de50cae4e385b1137508e635f869f0602581a11bc6952c5d08d634f83012cbd07de14186252421078e026804b0cf619bc1ab4125809a0124306860105c1047621496cc822b00bc020949c80b70e5c1c78a6080af1324268867c80a3015c00183db0cee199c02d80511922067426e405180b6015c08b819d00a2331406b823480a3015c02d8117033a08dc14d8cb70336329c08086790c0e0dfc2fa86670e22014400183db0af607dc6038125189e022408e8cc3079e078c08a823919725b5c1048109070e1d2a11cc0370afe15f402680a70059078e65397090af215ec2bf8a3f180a07ac42396d6824b15e414d800307b606740fb8c070cf2066c303837f0bea199c388857b22de078c08e96d7024a04245758387180908de02d811700ae067465d80d5046b313c09381e3806e15fc2be8d1e80b704a40f1805b01ba036c67c80d118c245bc02b8cc5019e19b433c82352ca20d5a11ac05b01ba036c8818cf8843352dc098832a83c7033c9ee41778c0a17d4237412980060f6c478405b80b6045e00183db23fd016e02d8c3d1886035c6128057185a059c067953e80b7))) (q (q (ReplayFast.packedGroup 6 0x5a72499c5f92cd9248e34195b68133181404c48f9806a4e7245ec04d299522c630a960e914f004c21d827323cd1ec622980050eca0284000800b0f61223e0708ce690373e9482e81b71c991ee600995b90d3e04c40c490ef043e45ea388c01307e65ada148c6b9028a14842ab9182848b0c2c1d8828b048a24e4170418f80261a440c7918103025184148917a8d77181c1c0469986ae0d3c08795c08b0b1a1c2c2461d8d1a1c422efcf0b0372392a282c4b50a4222d222bc04f00961ac4290914c807700ec4ce88bd12b6304c4eb845712f224fa22bc4850a8e187201dc03b0d3223e400f806b0a0a115c35d889307ea12dc3dc89650ac2267c4d485110bbe22c23dcc8930a8e304c45c46bb8076115c45385050d3223e4ac588b9115a515c45486bb0ac2467235dc04f009a01a403584bd0d7626a42f1445791f24b4c22b454d809e01240258dd508e63ad222bc6990a0a1534244845712651536035803b003e25e41fa85050c3a115c47c804b0f72153477647b980d600ec00f897907ea1ee422b86990a0a23e402781b3037e4614440874f0ae614444cf85611362248a2a6c529009e012c77d8eff1de215841e78415111e0f7438387d7103615324bcd2d311f125d60db81bf1d6d252e07e814b28211ee602486990a0a38f42b088f925be22043a7804f097a012c35f850b0a22587a22bc6990a0a18e401d86f911f2013c026801f009201ac2278485087e0fd430e894b247e38f47198e1318be38bc3f687f10ac2115c1e78415218221fc270820b073e18cc20287b90479252e242804b129625fc0fc8eb69297121430e85470c7206cc0df918510fe22043f8874f28ba15cc28884e31826267c4b346698cca19a4285461d8092012c4ba450580761a6447c88971296141460989588a0b25e443d874d09b6265201dc69911f200ec30e8505112e2374344897910f61d349338995a5a624824bcc04f073e18cc4a790ad1185223e25e89a90e791416282861d0076223c47c49759df225d471d488f871225e446d45058d32187401d88f90092012c2a3848512ca3be471d856112ea223c344923524ce1444435899b21761414458497580ce019402789a48c3b1a6401d857911f225d42a3861d112e26544b2461d807625d434c85470c3a019c032804f0092012c4c184851df238ec4d2c2051689260e1c288fc92eb23e44ba8979124125d647c897512f2224a4bac69911f2019c03289830af208e230ec69911f218744d2892112ea224c4bec06700ca25f24d2c699007615e447c804f0096151c4d28897047215844a090831e0e1aa42718a42934b00ec34c854711f225944bac561097a579230ec8f9088e0634abb403b8d3200ec30e857911f222e44ac806700ca08140fc8975132b08e42b0403b8d3223e40338065009e0134024803b132a26b445c88b10e1a08144568489134a158444d896512ea41e42b383ff1c8a22a437186cd0b5526c627190789337013c025899a935b00ec34c89952af6272c47c806700ca08140fc89750ac2269625e89a8933712f44d2403b80762656abd895880771a64282887d101a1a8447c804f009655ec47a8995097a00ec4cd49958d82019c027804900d615844b385270a2a39124c1c56112fb25944be820512e925e622391948d3323e44a389790ac212f44ca8983130226a44c786a12cfa21f440689ad0a221a644cc861d217a23a230ec61d27811a6628886a12cfa21f440686810d321b242d7835d0a0623a24d6c4bd009e012c4cd49a9809e012c29089a58d62142a4c1c01f00d616041fa8983133f12f4027804b256219942854995897a013c025899513371afc285499580ce01a4032806b088e46548ec89838a2214844c79361131925e6451897912fe25d24bcc049009626546f181ad1bda06346098909070a26624b4c4e31c8923e62af896912f2228c4b78947245a110c4bf89751306461443d916711f22656027804b0366262e77984731df523e64b788a300360064024804b1bc606b46f68531032a12b4257895f11f243aa4c1c049009606dc0da8de292ff019c032820492f3019c0328c13040a25e444b894312b207e42a18f9e92f325944ba897912fb012402585691c7a06cc77d4979913e150c45c4975809e01247c98e0508e63e224b8c5651f2525a62af899d12f6256c4b285410a8624fcac589d692cb013c024883e92af40347c483c920692536937925d0bb50cb634f832c92935284102494582b6159c0ff493d81ce431a0b1c16329ca4e8249cd5eb0d7207941ab49358fe62152497c013223e465a2e4c46f0b9211b248fc301123d24ae0099538923f1afc99849138836216a486c02f18cd242e0d6813a88031dc43f080bb001610021f0c3cf082a0f82483c1cf2ad123fe1e7952291f75a242ae48f7896a1ac490748f18e0a0c0ca3548378b3220dc23b48e1869a4cb41a848d783f24d6494948b58d221362457c43727e922ae06c953a914b10742129060914305942778526900318bc40c87f1090e200244ec43f0c5e11da44ccc130e7d22566098a9291131ac4348891e90f31244937918b10425ab2438c8711ef60ef47b8487187925bb2055c627051202ac153485b80664d3a197c69f060e0cba428c151027520f62488487162d1fee15182a9041e08b23fcc0130102474413986ec8fef004c07b8bdf23a2) (ReplayFast.packedGroup 6 0x326b1680c89b631b9c3a14d9b9e1e06cc7274d8f810a33426abcbdb005a0834b734d53a1fa3e6c7c584191a193526ade8d31814e2a425a2cd15026234c40b680f51a92069c6a5843714c212ac86381c7039205fc0be8d53096a355c034826d1689355e5aa87c49aa749ecad54d4b826203d4b4d84d69a9303d46a4813125da135c25c843108ca140c1fa4d31826206a40788d311a9310dc6a3c0b1095534e61e38fa69a670d843e04d31826206a497684d70cf612e4218846526320fd2696c2e3078240943938cd899cb011c6724c859ed23494757449d82ae109c0908c850efa000424e4d278c8a0b8c6de972718dd349621086969a470ef47404d21944e1d0c39f86ad0de2149428287012a4d1b6636c81469a3f1d0c3a0956f2171346e02781310352068c33d81310d3e023c26e83d117b5344606d8d109a2f04c434f8c4b29e64bb268ac30126293446a5c80ff0eca1dec08f4d0d9cc61a5c75f4d0b8c42342634790ec9a0f55042934d0590924d549d844f7885a13dc0b285269a070bcca514cfd9ab21c0437f873e99f71c04381855c8fab37148378f31010e0f3c156412f88e6554c3ea812e99f301140208df299ef011c0228f4a99eb33d467b825f04a23f5267bccf51f9209547fc4cf584a6098412e8fca99e73f5c1288ffa99df09541308f4899db3d441298f6e99cf1074671c08505593386307853514b533769f083e099b705945aa4cd99fee40e4322904296cb0b14248848916c9335e7508f15036637a266accd5037a06c40dd8dd499ab171c0d781ad1bb1003615a800c8e8f334c3a381ad1bc5334e78c87471c093346b7e809e999b05543ad4ccb837252fa662ccc5199637142288db09997114c22a906e998b41a46de84592129330e39681d50e5d32e670d8473202132de6b284731b6532d639b946c996710743d84cb18aae4fda407c515101e5b7a521c273148532be2a091b2995b1bf413e86312b8658c2655c3e9005932a642796d4994f18d4a284ca3895e4a24b6f4c9f8d3e15ec35e944c993b05b407a892a992f0a0c64ac5790c42183a649c5412abd197e37d84910882192c42691670cbe4302647c6d52a164eda2a5c4230a95322e335867b09a9321e130803102aa4f3a201c4732aa21f542014c8580624e9a641c10b2b811d1e0d78746990305540ac8e5098ff108c28e4c7d81d2020263dcc7b1ad6036c7384c7b81ba038c6b34c799be23aa49f88f1098ef012c026834c8adf20842b74c758b622df2134c04d04d20202536c6310c5e18ac5364c73a9ba047447b482b9502121c535459990561662582c83d26762cfa41ec83d161212245824c6f9e463cbc3228f3498d717ec2f9970a98cf00d4019802f1b1d318e75281b31bd9318622085410a5d317e3509352968b2d14b734c5d895e599262dc69f06ca1bb202ac0551c1d31661d2923c98af3c3419d904498ab15549f54c53830654da628c36525c1313e356935687431854248864e851b190414683a104924d24ae3809105c1313635691c9219e1bb21d1c07d25c50cb613782750659063e1d1818e806f00dcb474c499892312c548817f014e069a625d6b309b1312661392850101311e35f86bd0e892e5e138826d05452bc60a8841917ed21762bb83ff15e11f3e0de83a68e3304040dc817a824715e4347867c812b188404a400d84a200343b780b9000e0024091465d89ea18ee0e7815e8c4707548d845ed91021c6444091890d5222049a29293188e0b148ba8713073a18e42f685410d5e15ec5dc8b9716c61bfc3468623096a55e433e45ed8c7618e42f686a90cba22049a29293058a45d4389839d0f9e14a45cb93c50492312450e855f10ba41641d08b1a989305141d6834d0dca416a31dc881252618e431d8a6e988f220443a854326793116596838315a5310e6098bc49453304c5144c3f8d7e5c0261dd5b9050e0c0c98c86210456577a61bc0b12bde4aea619cc331f0e15947c24c338ace15ac83b490591ca0e1c4824c31805e00d421f8615090e1172617c389070a2a52616c101037605e2615c0db04a247e4b934c29a9760c743d5877d1365303e35583ff0c6a110c257913708ed004e0098c0e984f004cad44b5580262d52226c0130899131600984c4984b004c86e4869802621a2603c0132c053006009963e97bf004cae84bdb8026472a5e3c01323a12f0e00992d48b47004c2d14bab80264eba5cec01325892d7e00992c2897f004c25f4b45802646a25a0c01324990da60098368962f004c9044aef8026479a422c01310892bae00990e2958b004c8584a9380264582548c01322f5298600990fa9487004c879402d802600b2040c013010101be521806f2026114c802406f88b201ba521cd9b1b3211446ca4a278cee5ac40014a258e0259a250dc1810756456a4ebcae522ba5b824e9c0132d29273e321863f049527364298b409397004c21b91ba9393482c0df81b71d8125260a78138911f011c447439982da25221bac39906e9271e37d92dc9227011c489489d890e227243cc54110f1270e07396509377093c9c849b78c6a45b24d9c14b219109163218244825f105409740c581d203124d8c24f2ab526b6069959293530344b79412b8d3e04aa4d2c69f2595267e34f944e86531a7c194499b838a51da384c5510e1125e634f929887d7187c1f549398c02)) (q (ReplayFast.packedGroup 6 0x357e06e80d71abd363e6c180d11bfd358e06c80e101a6358a693cd271cd935de7f983bf1ff935d678d8e0903723b026b6d01719ca402a62dc6b318b535ae7ae8f631d5a357621286969aaf25d47ba4d3d9c3e0efc7134d3383663862693c3bf1cdd2eb607e84251759348e72081b31dfd336e0ac814d1ca5206e48990191eca39d480f8cdb0ad2541c19d881b1b89345e80e85692029344602480e50101322638081471c261ae488f4c3981a6390258bd05b0ad2414a489d37126da385a34ec5b50d391b465b285bb16c1193e0988df32629177609089130ef916ae06c80d31ac10f96004813107ca141432781a9034e30e42d586e908761b8c29286d122fe0c9c98a826f0cf6177458b88a70102033c0738c339cea3b546cf8cd1010a386a58bc065186624f417b45ab8262193c0d4869f25da135c9f285ab0cf610d41f9832d262a4a4464486e5162e03cc49e93ee8c9f04c434f80b1015a16ac374843b0a4a45fc193931504de19ec04084dd003e51522d5c13125da135c33d84b92a0a5b9a1f2c13107ca16ac9df83012631193632785e50c99336e7b2901f19b633f62b4901899cf3fec7b283bf1ffd336e70d8f651cea3b5406981b31b8916ae098869f262a0c9c33d85aa801334541b28008991304c497684d70cf612e425d84352dce4c64a8285dd0162463431386032c362eaa205cd8b1cca33447604119886a0f4408e85cd081500260048d15023232249df84c725b132261f2800882330c0400481310d3e046426e4c7b86025b9a304c5f70c1211b2619c1310d3e007cb0d8603231a5af25fbce791b4a387c6c78eda968b39fc7718dab1b1e3892531ce531cba06cc6e649c1a0e2421c72690991b8e0f3c673493d8c82586a415cf2f1f2e06b477f46ff878e0f0c7b845aba752137228cc21f1521137e6918e78893b298c4158a66885303546ff43e582624bb426b867b02334ea4b73400985c604c41898b4500120bb4637811907ca191474780ff023e1df43b38d2687cb0c4c6e48d111d3504665a2800905c60bb46378d15138205b4098831301da10a4322825f1d1e00c407f811f0efa1eac24e8eff0296046426f826d16aa0f9483e44df9d1e1a7cb7386ff1f810466214864502620bb45a28e8f093a3bfc021803104be00241718c6f0626423c21382ef0231127618984290c8a04c41768b451d1e00241718c6f01fe047c3be87ab138203b468a804b093a137c136833b19b6345c980905320fa19bc19f837124b216aca8c44df9d1e14647e0449d9a8a1a7c0988a2702da4bb433d84bb120e4262214c9c101da2d1400482e305da31bc68a816d02620c4c74d80ff023e1df43d587d90852127484d80e3214e3c3c49e826d16aa422420b88ff0d2e41cc128843309bd24f674d869f2dce3f1c37fc67b2976312c26fca6124b11276214831302622d141768e9b00120b8c63780ff023e1df43ec87ab138203b468a804b093a429c26f86ff04da53cc66d8433211223fc83946ff9d363f1c28cd4bb067e496226fc4131a6512765a282ed213510a61898131168a0bb474d800905c631bc07f811f0f021ff44e080ed1a2a05b497684d70cf65b9c136805f0852426c85390a321123c3c2b2815708462fda214cd1525da012c19f8d4885db0bb468a43e585de3392176cc131865017e02784290101002668a89c102da2d14098869f0332289c00482ed0c8a097c7478dbd1a8a036c67e8eff0d2e3344209841b0b7a021483e805f1c82013c7e080e704da0202176c69f144e0c4c6e48e9b01b6426c8538d5d08aa02943b2877b136633f478740099a2a354c17680090c8a27041f28199168a04c497684d7096a0bbc12f8313093a1a5c213841b29b241d224ecef7093a35d2176c00904be19144e08d1507ca2d141718d53026206646b5802f1caa31ec74584272b421d9404f80851b9e071449e40099a2a354c68a8b4513820024071851907ca0664098831325da37b425c84bb0efa1d9c26f804301fa1bfc6e082ed29f51bfe0718cd1014a020c22a848f1bf21a5c1288fe689bf038c6bb43e5826230e471785050dfe1d0a004c519033205b4098869f062634f46dd90931c5e036c77e93b119a21df40418009010a1d9c3d584df1c7e02947df804901ce1164136808120ce104c62583e50d2e12ec6ab82511fc114660cc82e3026231ec6b68c891d263a3422a80a50eca20247178e570a321b9c3a083b91d2e1c9c741451982623a4c97684d71d2212d40a884230aca146427194d91d0d38be34f8131144e33f648f8c3893832d144e08e2e9907541c6418cfd123d38be1e390f09c271c04a118721283535de6bb97231e1137ce13696e69383270468a8d53982636c269cc56b18fd270697289c121cd30ce1b2874293832d140988313011e4bb426b84b9097612d46fc94d91a7219144e090f11d1e354c83e49c19a72097c32292ed096a04c49f284d729b22d1468a8313138238bc7098c330836354c75b82ef0d2d354e018825f01be054c96d4c33986641d269ccd39168a37cc97684b502624f9426b94d91a2a354c4e0c33b13820d9468f4e13878e384a717c3c71cc1384e75b8f85221a3e3c07e84e3100d354e1e38d529bf301346ab4df381be038c7ca4ded824226cc0ab8f029bd3035406d8d5e9bb303f409e4dc582a6446c0904db3a9b210241ebc3d709b9) (q (ReplayFast.packedGroup 6 0x9847a24997a96e09acb3895448f973584ad28df1132e0d6c3e54d61808635826f8c48122023db46be8f6f1c0e3cec7b484550eca160c950499798ce12046af910100c61d643e88765132e38bc6fd8df10f6235e2717cd870f623e026f8cdf11bf735fcab08dfa8f97319c2408d5f220237dc3e580431c5d1f2e24084691eda35f47b78f3b0f963da2717c14f224537de24084691d7635bc75f8ea91d661f2e22a85831565123e0cd80ef053658e467695a51a1a57d42478d670f963c4c6fb8f6f1e763da40dc858318f30e2451f47cb829e31e406b83170f9537c62c1845107c531e618b8df0891f56940048c79091d34360268265010131e624091012bea394c63c814f1d763afc67ccea91d563acc104858308a20874a0783e2891f3c4c7578df71ede3cec2478f6898f333e424091010f9600cc1aa87571d7e3aac75987ad11cf160ca7047cb98f237c4239840f1e7d123e0dc858313e5077639b85250dce148c29086e30d82123c3e588e7034607741e283bb1ced239e72e81a303ba0edc72f47cb98920994135824d001233bc3e588e701c233bc0d181dd1a1a4ec434b8779092a10943ce81ff00e606d47db4d0d86320c7476148e781c200c46248265049a03a4090877d0b3212542b486971a36011476447cb9c4234343e588e701ba1a5c757831b1d51239e9a88d788f9733bc01881210efe1de43e58e2f01ba239a717c35f1af9343667786c31a1938862409101084a105ca6c8f8a8d870c643614d0d806204843bc8e5311cf1a5c68697131d55123e29286cd0dce148c371848f11ce06a2531c0432231239e360829b03463724126826514c6372c473842500e639aa6e6c7a10ad2585a6e5ce5d062e3962531cdcb14c610941e28e7c94c7372c473ccdb11ce0f1473d8a631b9a39f4733856903fe010442d87a086ab0d543d14dcb91ce394472e8e631cb233e40a7842510b61e8a473c0d701c2372a247c5250d9a1b9c29186e3091e239c0d44e079eda35f4ab08df6932f3e8470395611b11239e677873701de0a6c0d188e71c5e37241268997084a01cc18c8fb49b930a6c0778691144e1c0489a8081052e0a7c05880950c8622f43078dc907660ea425b8098932f1a5c18c8edd0ad21a5c01889970eb21e7c0ff8e210e4e0eec76b4e21878a38824cbc389132d38be6768d670d2e10940398f449acf3aa418b8eae91cf0c64a81448f8dce1cdc29285230a421b8c0d48cef02421df4018800901de394c2478599092212542b488e7049a020405888da91cf00c48d18697008237822ccc2e311d2239c5738acf0102184c12682652346223cafa842515c218ac3558598891f33bc0048ced1ace123c24a8e2e99db093440d8cec9ca7002424b84931c5f02c45584e1981ce0584b8d4dab9c363c8c0dc8ed49abb01646d58d5c9bdb3d9470d81b31da9374e7b281ad1da9373e2488489124127264e48e2d1ef606cc7754d8f960a1b4479a837120bd362e22994f90f621d942df92a09acf1a5c68d8d61808237526a5cb05092212241c28b669a4b03740688e409a3700c4a554d158b7e0f8a368c6d10d3b1a744c74c3981c230e2156c41d055933be0aa815302963aba676ccef19d90f96738901720063fcc1f28ed099af053c3d84c839b7a5c847204c7d9cca3d1c7a98c291d81027ea60809f010a38c2205ce091b1602142054c49809231f24e0c0cf1abe0124040481b809a0202327d0170842400a1f2c2611a490c9e1ea9634823f335466b81b7036a374a004c81b1a96206c1f285030262002497684d71a3619ec25c864f2dce4c540b6821f02621a7c08f960b07ea01ac03c8c490409047e10f8131034e1a7c8d88295038e312445e806b27c60fd2004c81b02de1a7c0988a2700120bb44e08e75023e069c6cf8327040a039c68a8c831ac10c9e00482ed1382047c6cf8131034e39d440d81c50386358208fc13100120f9417689c11cea366440d816f0a061a7c189819901da31bc102832701fe087c08f8c490eee01243b58d8e93833664176881b02de0f9428181310d3e03cc17b91b116aa0a0c6b381a7038a07240e38327043e3124035801f117a4f8c1fa89c0864f04c461b83269acf04c4058829b064d3526a59962c90370f942818131035202c40568d1b105e206a68dc0a7016204c497684d7097212ec6fc83f500d6352240dc81b009204c40d480a7015a02c41f285030d3e373c68d8327043e0a6c5488c4b1a2205c470c4d1b87ca00240988313044a193c6b38d1b1eca40647d690111cea408c0a980e10bb9206e09881a9015a02c40d183e50a0600241898dcf1bda0c9c14d881b1c3300246facf651be70f147fd43278d3e5b9c193867b02e2372626e8c4b1b9137b618982251ace206c1934dcf815a02c460981310d3e1d0c6d885230a4a4c54193867b044a13746e4d591010137066e0909b083641f26e0c425082e42226a5cd4b1b7703d49ee4dab81a2037470b4d619ac21d943bd93b11da936766d88d20982f05bc1028d9d1b3e36c46908c1704c235726ccc3010c9d359e1358271064d35766ae8d669ac3386c80c9561203d35766b08d9d1b3235c406b8d5c9b1f05bc5aa82050356406470d95532021358e6b180d901c236626b1cd7b01ba3d722d5c5ab1bea03446bd4d5f9ac6357c6c74d339a663b4a506c491091228326abcd571bfd) (ReplayFast.packedGroup 6 0x3b347f88ff91fea3c7c021814d035a0bbc210803501c211442b481ff0f3a1e7c3c88d150eb1125e2bf867c86371a4437185210a461b9c36685250e6e003c03084c9099e0f140314259a90a33d210ec41d084a401a0eec25904c23eaa089ca13092228d2031d10f00c6085c9f48f6a80c70f0c3808ead19763d7c021814f0cfa08747b18f59084200d400484510226018c47c929d06361f447ad83cd1e720f8c20682110b0218fca3f41139ec600249b684971a22044c13195f51ca6089c3e541139eb23d8cad28f390b060c5c56f4061801e1b9c29186e3022601840ee85c10eae4fa473c475787924fa473845c1878a0bbc06f93e90a9340b476d903b0842097c34b42efa7d23fca0eec0610226003c37385230dc607749f48e6083bb087488782ef27d2077210ecf5d215e351a030c113001e1b9c37186910012018410b821d01c233bc2a486451dc240c402180fd083a1d6c12b85bf99ea52147da454989021522030c3c500c1166672d86451cc5018624080608227003c37386e32766044c2cc8ff31a5a3daa2ccc217043a0f1c2a4c0e11d9a3fd407e856929b633640da87271fdd124e10e8cef042e03841e38ecd1f523fe40218bac843b39b43228e7c842f3d543228f6e82274ecc08983c507863d72089d3b3078a0186004910f01620f0c72d8d6b0632124a007c6cd0dce148c37186910012003c0898495043a018410b84cf28063b6c81d902d1f62369481b8043029a108412d80d92cc1085e03086910dc6148c36684950dce085ca018edb1cf240ec8168fb10b82369210bc6910a46125429092ad280640cc76d8e7920763ec46d2841b04b64f32030c6910dc6148c36685250e6e125437380ef1a1a1524ad282130336085c7928edb207640b47d881ad0b06166403096388b3331e44f9421381de343434884dd034619ec0478dc900d2084a2a4c4cf27663b6c73c8fd118523ec224ac701053612544cb84c90351125614d848f899e06a21aac42126ca4e6218dc0330b061084a0e421395220a14109421d878a044e00786cd0dce148c37186910e02002418d84c9099e265c10e8dfb0636003c089852306aa500c75b4355899e002438086910dc61b34264899718ce14942918043029e123c1aa94031e81123e02682651892272c4e08dff1f223dfc8808d830eb202143b2951286ab500c7ca8f911efe44046c18f4d0b0611643d6431b801e044c0d4421da8063daa0eed1010d2e3ada089c5250dce148c37186c101de0a6c6768d0d03ba133c0cd82171d6e3e547a08f7f0b063dac78b81011e9a0824089814f062e02349e887a50439085e05888ae82273c5c6ff8101062e06e408941dd8a4614940778d0d0dc61b9c67686cd0a421a440ee84dd0cf60d4a0eed4d927663e1475b8e611ed63e547a08f4d08364ec434b831b27721dfa030cd031891017602380451d8d003e24087370a4a1b3437385230a421b8c34886c10e02144400481dd0992133c4cb95a5001e01740748c491a1a0934afa806108d2319c1e2821706aa3b843d38d7286ab10740708043029a1ec4aac80631b4e1e8440e87e3091d085e24084692062368481784550ad231d45bd406181d23434afa8c49049a569400483c500c23b8476c8ec31dba160c2b487cb15bd01860708043029a085c01a841d00c21d5c7d990410f463f4a10bc14d01c240c47d78fcf092a4752030c41d01c211440028569280d017600780090e02265cad2848106aa11a42cc805d042e01842a48ed8842f3ecc12d904080c315a42288ab116f616fc10b8fb480bb018402e80e104b209847e18ec51f76364470685692a2a06ccac44599890211a4ad283c50b323b846b98ed90f4f3b0c76e84550b0615a45bd459998ce03842408043029a152420e87b100c636346d38da90fa2160cafd83e28a93053402180e1206238747d7902f084a216c6e6449988a22dea247c41d01c215a4228854903fe126447c8b7b16d62df431786ab251649fa1aac00f00121c044cb819b01de58e41aa824d226a020414b8643075e22f21aac00901de56941e283551e3a382c7618faf1f6601040a68569091e27c21aac3551bae3b8476c8edd1d3e160c2b481af14690d560198d0d2bea0384021814d06aa125420e87550f4e123c7e993992081123e0709559103a123a24ad031092a40ba1aac14d008600cc68695f501c20d5440e8599083a1d5403187a70fc61f6c7e988e720811f6e20e80e10ad211445678ae115be152424c84af0c5621ba2ccce1d205e06cc2b489f0892b15a43e5448f8ad211441c4854e86ab03842cc84952345003e0048701132e5694240848f01d233b468695f5001e11a41aa8f6d1afa3dbc79d8f6908aa160c5b08b7a86ab56940048355029e0d6c6fb435589024404ad2800906aa0c5c6bc8f3d01ba1ec21aac48108d237dc1aa8493892e124c558400f81d21204880800f1eda3dbc79d8f491ed2160c22887ad87c61f6c3d1c7ad2731003e3d1814f001d1e8e24091011d763afc6b38cf8801f02340cd8481220256943d18d6700860c5c7a18f451e7a3cdc788803508a204043e58497282e003c94e47cb8f9616c41c48bf48f970e245f747a38902440472983551d7e3aa47558eb300660824b8985830f4e08721aac04306aa3cf4aac87a286ab12048808354891f00243808997091e37c43e58dfb84b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x301c004818f02fe207405c81dd042f0f241e0902483bb0874738900b10b63c8205cc7d105de440467b8f6b1e2e3d747a68d8302aa30aa003c001099a001c6098d20800f000400383ed03460f6c0018676800f068c00081d7030202fc004833103560f6c00186b9028a0d3ca6c86772756304c1f484a1049a09ac10b8f9307aa077400387cb1a2d001e0a9803129b607fc003879b0f3e1e843b58d6d017238fc70f8c871c6502e605c82b5056e3f6210bc21703ba352c9b6803102a607fc3d0888f12ad19de025870102fe1ae460393b6842f4db40208cf505de085c71081550632346a158c2b1074d02fe60980be83bb077469345dd8bba0c6418b8e6884270394039d1dd070a5552036c21300e601b47da4213871203920f7c109165a2d2c93f8b1c817f02fc3a140e59542306460240bf8002059402587010d221b8c29085230d9a039405f89df2dea18042fe840f1912084c264805707b2301c0bf81ef011a0692109c5232dea17cc30088a502ca19dc10948a588de119c05784a88427148c29089df081e084c0d4486f959a2bd456d8c0f15a50f8e5388a771516303c53d42138942032410983e28cef5bd430085f30902119c025818f107a00241c185e2817f039429086910002059470994230cee02fa42dc04702a630d2072c7370d9a1484371869100020594025870107b6133c26380031b3a19f4709834728c206a406481ef011e301c1f480e487c70f8ca3140e593be44749d98009103a0f8c07245dd9f620c7473c43e387c60f147d88e79206640ec0a9831d0bb903960728f4d1f2a3d047c28597137520762f18383107901060238045008238422e3c0230b8d1f6e21d91a08fa300c401a802f1ad11f2e1e48cd8892f55149d584968eaf1a740fc85c28d871d5c36145b78b6e16f483d841520cd1ec60da81b31c4d1eb66778e51029e39723d3ca0d14211e962ad92472a6d178eb3584892d69170621d85e3255201ec2e047a38aae15440ca477f89a21324a90475b9eea0edc7b5400588b200123abc0df1ac51b0e6b180e301b6360a012c0252bcd044e0898f950b871b0c51e85b51475170621692408b7b105c45245b78b7a170c2db8c02863728442e08a2c823f047c18d46c38b764aca339c29b25ad193e33586728b8f009c0ca45c18a8a28e22dfc4bb096e59ea2ccce81297e3b922a4c5410a8e28c211ac6b911c1044e41e849d141a044c4c78a11046a286212dc6b9019103960cd825a8193039404680c926fd134ea4183308927124c2a48e7889570f141e38ff2891f3d741e18f6a885334341a644099bba25d4772405d808601721f1c0d3078a387a1eac0df12250c6e2e38cd51bce06fc74e42ef8b323982007c00f1225096e3618dca83bb0f241e08e7680c3054c66d400f81c610a2005c0ad0101000618780090d221b8c29085230dce1b34007806105de00040ee83e304b6002c1e483d5063610841e090270e4e410a18dc46922be113c380840909563b8476e8c9906360014761815319b61324247867c881300d46b98043029a4a7447c83cd0812368a1eac44f2062368476c84ab08360f5481544ab829a298a005c46922be113c0ee870100163da465e8d7d1ede321472e84c90cfa0c6c79d848fa7aa4eaa18dc4210b064ffa005c44f03ba0c6c247800b1ade134c1ee83cd079e102475a4005800a1d5cb30400b806a010c0a788f9253a00141e6800b0eca02842048d808637113c759831b091f0f547be431b829e010c88c8d7e84b7002434886e30dce003c177800107c6148c03081dd04b60c6a1f1c25f04ae09742df425b8dce1b8c12d848f083a1084255882f01d60f246d48ee107c6388a255c3c92075123e24783c91db1123e247882f01d60f246d08e1d07c706cc17483a684b7096c1f184a107923b843228eda87c712840a6804307c659843d883c9206d0f8e1e48da50c8a36a212dc3e309563b6477781590c8a3bb441780eb1bb6010412d44ab80860534247882f01d6096c1e48e1c891f0f24816864520610f8e1e48da086370bbc371831b0942440218dc0090dc61b9c03082ef0002148c0ee800f221e0c6c36686910e02123c2558c911d5e3afc3228eb7105e01dc0758d611baa021412d8c81099219f475d84592a261d943eb83e30b02160c9d58ea88957443c255814f042e12847b544ab80861ec4b308f91105e03ac12d8e02891f362432284a11b050c6e7c1864509423dfa12dc085005e47ea0eec0cf01be038c06d84a91b0500061778061001e1b9c29185210dc61a44004831b0b82096c227869100120774000848f07ab0f549da4001895605643278035000a23e43b280010eb64a72000c043000202846b8475b879a002c05084091b2d193e6ca8a631d9d12ae6bd8f591d5a3d8c021814f0842446218dc2ef00c2003c37385230dc61a44004831b0956096e6c98f551fe23b347fc8ff5005e010c0a684212a2a096c3aa44ab8a46003c030831b05de1b9c37186910012077425083c50955087610e864e895735ec7ac8ead2202335c7ae425b84b612aa3abc76527a5170623480cf095112ae12c8fa8891f123c8038415201d123e210841b20010c6e06784ab1ac5077612c81dc85df018424740638c4e02ac1538285237200b403284a880c3003c39b85250d9a1b9c29185210dc61a4403084c9099e066c031831b078e) (ReplayFast.packedGroup 6 0x47c2fc84ab24f220962e1909a8fa3170c85347cb90a608d23e2c7c51e5606d475347c583624a9a3dac06b00ce149a3d6c0010f4f214c0c7475b87624722371c6e31ce91cd689583c88dc73a6c3228e8e835f06bc71646d9942e27ac1c389fa8d9b425480f8645214d15266ba85491bde06cc75346c3ac1a408a351d01905d23b7c4ed854713c115260d781ad1bc90c6e18d8549142e150c507467781d21fe2327ceff1d1e370434b45dd9dfe3a3c6688dbc8817374c79143c99866102c1e48b448b7b06ec71345b98ba60202013c357061a542c1858c0707da009a2ccd0f11ec9161675d81bf1c0507660ec94f68a7f0634b24409b8892026a29dd2470a7d137e2da8b70877b1b441de44d38bea181423344cd97b6441a263c297053e4422261c21f005912ae50687a7090e286224ac1a9034e123e0b7952888db130c0124429841a273a1f2cdb7074e38ea193d2ab064d051e0b2814687c701fc9fd41dd82e207721e9c4ab091d0ef62dc875a841f4f5c25484a127d2019431382a3047e0aa4237820f276e0fa4116830717550d6e9db950f07a64eac2248bda869f373c4c34347a4f64eac1988352862b0a5c14f860e828f1c040a386b928350a86b1e814684b3267ca50423f8bf24bd210ec5f32d05025e548809680c301843d641ef885a103a0c7d34b278e149a05fc62708d9001e31689a68003002400080070dce527c1cc93df0d720ec42ab8d1e800f087400340978d362ff401640738d36502202ec073131e124455c4007800205bc11f80070e02002402e84d10992133c0ce809680bb00040b780072a660172039c07315761244573407380e62ad40f88824812f520ca63830f0d9a08148d8867d00ee4eac15140738922263c56a9261159d017608b8c13000205bc11f800700e61c04004830f0d22148c3668db3040a46c48e6807700ca033c07682a3034e07bc08880970c9e134c05f825910b20174011855b032a4644150818f07862fda150c55b239a05bc11f849d0bc616f40b7820501da033c8d882e9182e01bc73991190d2e0d6c766409785464edc9d582110c420fb40168097055107c655d8aaf0a862ac20f7d15f257611a40e193ab276d001e000816f000e155c11f81ef2556547cafa8243184d07be000816f000e1c8c39381d30392080c0d580730012304c8a087430a4612a40f881ef033a02c4214831485330a8414c4315862a20742cc84df077a52fc76d4315903a39c47908e1719963b420f8c1d326460a0c68694b283df08d41a6826504c60a8a0e1c5f90f69063e6ae83e4800f001c00081c30d9a01cc1d887350be6180c0c782a88387001c366962d000232d429185210dc6080c039816f0a220b8c68682f72bea09ac04a91412c5a080c00484a90386071c61b951d103a29b4af4864b109a1d34427913d03e20e241c181ee83e321bc617838523ba136c54e41c38e6a1e340c7c199019207c2003c0070e8502e65b2898e80e701cc18786910dc6148465a815f1a4101ce000816f0406073c0e6807308761b8caa5826909ee1f12039c001039e07344ef81cb0386080c0258701061e1a4429085230d9a32d4b7a8c272c5a180c30085fd081e063c03984c9099e067402b83d90136301a039d3d70bfa18a430086030be605bc288853b0172069c03980a9114a4edc1f48c0680e7002440e82a500120c5411382e907c60ee40399050862b3ff41db8ff281730024171826b1a1a163c1a792bb0c9e57a41ed881d0bba192c437884f0fba47740398584800f46dc85c4001801200040b280070dce02e427a81dda93e149a05cc0070002002405c8701066e1ae419d90ab0bfa015c373949f1b62228418a40b98e020f6c26384cd00064e82031c165293e05142934027805a2a441ec40078012000400384f500c6009c3488165047e541c38f81dd0e4e134c05c84950d22059411f80092a8a4f5c1be821725922072031c00102ca001c27a823f00c50bbe2a1854716e909deb19864a847f1b8caa540638012000400395070e3e13d40ee872702ca012c38095a5047e132409389af02be0c3c2918737031e0bbca628057068e57d4207871f23d209dc18580810d4602bc54983d900c50bbe27a815f0aaa05944d7950700961c0433b95f505dd19de0b2804b068e343402b80ef16810bbe28882ef010203bc0d242efa7ae4b24af493d705c60bcc536881d0c9621543a782ef0b730f141dd902485df3e442dc857317a508fe00080072a0e1c7c0ee830f0d221cdc6ce85230d22541c0b2804b05de08fc33b80808d47128405680f88cef02b40d0423f809609dc11f84dd1a620682177d50702ca012c177808101de0682177c2650c9e47a20eec4cf0345009e0b2954b0a4e01fc21984d3017e009ca1180b8817f551434d822c8173084435c834e800f00040b280070172049c10e942281730874000800702ca508c08581a2800f02fc00089df0172001c10e81dd02bd0876290830e83bb002405f89df0172001c26784d309921344000804b0e021ae485591b70d460d3c4cb860124f24eac03f8077081e0f6460380a708de20bc40e81dd1f25085ea3181dd842e35da05cc6e30fb5001e4ef80bf0002059402587010012001c269830f0d22148429186cd2dea12542f986010bfa103c12c88a5069e19ec1ec8c07014e1b6425086c3069e5bd4300867b07b2)) (q (ReplayFast.packedGroup 6 0xd3a02ec34300ba170c36885dc80bb366c255909a807b0f64057800b0332000486896c9077a541c380803d064e58d4afa84c706cd00f600596c902261c0405783d9011e1ed439483d3077a00240cc800121a214440ee805d01ca1a743ab803d09be3e8a1e9c1170d36044429f411387b2002c057800903320004b6487b5077a541c8e4854f0b1e06340f785c50d2a1cbc32183d3139230e408945c5800247240f783e30866503427f822d18fa30e41e9458fad0e1994338866f0d2a4b3c625802507e9153e0cc90d1011e01cc29f829b030e1b344e4831a877b0f64058800b000202bc0f091c90f6a0f8ca43855503920f64047851121a205f4004853f22560ef402e453f80e6088404b448f83be000424744ff90a6092a24ec79d0f5e153a24ac43b2551123e42980cc87b3002c16f849487a72724255907d2136193c2e28a1e86cf1b34006831a86873e9c3688f96853f3b540da8ffe801b16646cd8ded0c8a1772005c00b086e4fa4006427381a603646b2420f8a8e150453d40619daa009ea5f8e74801b0034374800b086e02bc000802700c24fd407b827309fe0bda030c0af001610dc34886ad0e02018429984dd0942045c1f9820e80c30004057800b086e0034374855b004f1a4435681e109424f5c3978c4d0c4e18041f988a4801b1a445138001015e1ab400584370d221bb4a83800d004e1c04030853307b101860058437015e0004a83800d0ab5009e38096870e5e14cc2f986030bfa19f426e84a128060a9c1f9950a801b1ab434886ed03c21284a0193d70e5e457c3138603054e10a4a85835680170004057800b004e0034030872b0a4a1b7421d86ad0e02045c1a18913053e0a5c8b98ce086871ab400580af022e0004013800d00c21cac0cc86e92a0e0d9c42c937f068602c49b4826984d20f4a1b3c00d0ab5018629286dd0dd210ec35696870e5e14cc321891309ba086c13789c0801b14943568001015e078400586e92a0e072403081df2b0e06ac01386dd0876244c00786ad0e5e086c1378429139e0032134c4ab093a0ba46f6418b8dfe37b2013c1a9015e002c29280270ba6173413486230dd21ab4a8383470545009e00580af004e156c35686dd0e02045c0888859091e0194687818b0616025a134c00b0dd200040578235aa0e03e68e489910f9500367b28e091d8200347a940278d5a002c057800103c24724ac386e92a0e009c057800b03c214940ef81c90dd210eca8380f904d20d32013c2730469002e00086ad0d221bb401386f50e02045c00583a50b7e5482005c6ad0d221c0408b80010dda1494005915f235e163c39789af0be6180c3218c8f12260a921a7c29f2209002e00086ad0d22009c37a8701022e002c1d285bf07b1002e3568691015e0004013858f21a21bb429291af0dea541c8e4872f0c864dfc48986cd0a7e0d3c1b380010d5a14948d7800a869f13944e486fd069e1a8a2eecd231f2d163e37a81a8804f009c0588027015e00040f086ad10490d3e24e8dcf069e09f4494894710ba257a013c0af0bba00040f091c903de1ab40f0872f0be6023c30086032b0e541c8d786910a4a1bb448981810012163c05682a514c248c4013458f8be65bc434886ed235e163c056836910c613922eec0af03be1bd40c080091abe00040579507103a39046de80850bb91bd637a80af00021ab40e4816f0c46326c380869107b214cc2ad46f5800202bc0e486ad0e5e180c2f986910dda4ddc37a475d8eba426a223c4470ab513fe8f084ff0ab525d64ba9022939f21c46f949c18b1631324ddc8532945047e52284cf08d102be08f90b3015e156a4d3c0df1bd102be1d8811f015e521c00089a7135e10cc9ef88a0935f576434a872e932f189c15440af823e000429180af0952265c4d3c4cf2bb2591a4cbd435023d25d67e68597202122f6322905e815f02bc10181a4914302c40d0482b8c4e0a1415343d58be65aea007c3d5001d20969f1872e8fa3035400645bd8b7a3a8c6f581bf1e4d16f63e885bd1bb91f460de81b91dc91e963af817a80bb426c74d9047063201721ecd5210dd9051e1db8ffe823f0f640d188bd02be051c0b585272556552c16f84cf2d92002400090d103ba047c3e895370f4a17e493c88a110562092450c4ab0da2495a3e8c3e305be000447094a9290622842ef87d09143228418d48e18d9a06b418d48bd828e0f640d1816b0a4e4aacaa584cf2d92002400088bd07560ecc9e388e0917b0774000837b29060ef46c7909a89bf0394177854309bd0f660a393df25560f8c16f800900020774a9781cf03aa1f2a0a3c3d90d2225d48d581470a46000429289a7034a4dfc35689970942152425588bc934f25d41ec8691096e54bc032844c932f214c489497587b2156a4abc8e7127615044bb48e7925226642a2896e87b3149429186910d5a0004ac383d903aa0eac0d288e7122703bc89a80690ff1239e00484a10002238640e88bd9f2e0f1c80c43d98d5a000439785fd0c0247240f7837b2b0e1a4438088bd034a068cb4b84cf09920f6433e80a7180d22f629285230d22002410188bd0ff201a417b48bd8942207482983b92031177e2ef8f30914358dc1e28d7490df1bfc6fa485b81de1fe20d6c59918de06b4415840b0c8a3c3a3e2c7c51e363b040dd8f7a8fab0c6c84a87d52109047e2ad87a52a6e) (ReplayFast.packedGroup 6 0x9a663b892e84b710dc3fb42358c6a20da113c0d91219084e3138c0083b32ea42438b82835b04242d88b4a834322f4829418f8abe356202dc39300b5062e0f0816590e2339a091c6272451044e0448718821f15a4b8b40fba1324f6c81040f1aa1a0f4434a40ebabee161a064c04f005a2a441e884dc818b1a6ca144099813242446e1845320d902beafd845508b240b204cc0991b5e11446dc409988aa1164832409585ea0bcc040406d830206342ae405d926654da01ec2270129003e597854516850036a15864a8017026405880990002002c01e80af001a01b4007937f099e4af402e818b115e0d0a007c19b001d026601e800100160264057d3f702bd0266057803d099e000400592bd00ba00340c58a45023e02641a78342815f00f426884cf0002002c95e805d001a07bcad581310e1e02641a78469198a15b413740998e66063a007c7332ca9003600680b1007a1344000800d0e1e002c0cd951d015e003c0af805d257a4ff404c88e0815f00340ce803c801b00f402e811f00024344000805d007a01b4098800d086e1294a50886e801b000400592bd00ba00f403693fd001e057c26781ef02d60b7c2938413015e49dc0068122815f54740d687d480db0a6402ec00b000200f402e806d24ea1ab40b584d101e101b6000800b007a003c02e806d02be4af40f79275278e49cc1a785fd26121ab438084cf09a213241ea867d2806048c057813106ee044a036c16b2361017601e800b00020174007815f257a07bc356819d0192148c9f481230336152202ec00b000208749394041963a0e0c566403d81d600f4020805d02ca012c000800b257a068491e942303b200a4010810f12220a6c062853921a20cbc0d188a72b56469435c811700e609a433f856d00da2aac5608abf243a2b32020c05d007a000400580fb03420104ad584650d2a1cc40ec88a081f700f40208099886e4d1a020c05d042606ac35c8001001648f462c95cd021e1cb42fe899f007a096c1a492bd0052244402085f301f60d1419d81a10266471410d87db0dc633d4000800b0e5a17f42f992bd0e024edc93c85b72132026406b8ccd18ad084e02e804b007a002c00093f72b9a316491e833b00520084266800100164af40f7937f0ada27f41c189ec834301740b2800100161c04356930924e6508c2fe9562831710ec8a440f18a46244a02ec05d01d702c401e405d8002002c00780f1069e062c01e80eb257a22bc9fe829b00e601720c5c001001600f4356927501e24d2c9e38691122503c6000800b007a03ac078800f26fe062c11a40f1807a02c407882df105e003c000800b064d062e1e38fa481e3062c01e80f127b9062e0058001007a1ab406480eb03420034374818a83430004005803d0d5a032495e81ef001e048e2b689dd14310436335835281d7003c01e80ed2a5d038e06b80e31c3502661098e4e807b002c000870101d600f400795cd0d72043404c872c807b000401e87a70642003c01e82df024649dc0d04123800200f4190800903ba048a1a7d71524d244ba1a1d48300b903ae075803d0f5903ae190800f069e00f41a18437064200042528077019e03ac004873486870004190803d05be0d0c00781a110a64a5a1a1c00100164af4190800f007a4ff41a1834fa9ee06821a1c00d064f12ac84c4321807a0a6600792ee852f036c06e9018852b1a5c6668ee284df2d9c1c48aaa8247048c1e442698e020594a0d9422846b34cc7b04123934e16aa057c7471e6502662fe93b707a900f60d4800b000249cc00785f30a4a180ca67400f801600049fb400b815e002c0cd800f001600f408f4097886e11a201ec001015e002c356800f099e0f5439781e1088e4ed2007c0af0016066c00780af007a0b7cace403d8016003cb6480af02d6541c000803d0aaa149caa592ab032e025c2bc805c812f02bc005800f007a15540cb816b0a4e4aacaa584d1099e5b24a838001012e164402e4097801605ac007803d0a4e1324057853524721ed438086b90992134433e82110b4500f600584cf001e5b2400080970afe15ec2bc85fd0cda523424a872f1936211c01e97111935025e35c800b09921344380867d0016132426884cf001e02bc0b580010e020f8caa5855b03c21cbc2f9860324f20aac1908496801f02bc005819b015e123c007403d998a337c6788b84801f002c0b580af0002003c374803d0e56025c04c85f50c0e49448f0913f08e20a9a04cc001015e002c007803d012e078429184c909a2133c356816b2a0e1c0433e8377013251b415193f50c464c9c66286d9022720742ee4099864209bc9d540978e5602bc0f086e90016132426884cf0d5a541c00087010af2048c31092d706ee33840cb8853052a1284134403d801e1ba411a400f8992134426786ad0e02520c376800f0e5e1dfca5395ba801f2e5c2fe878d0cfa0c8c9d5400b80020f644dd8117000202bc005800f007a10ec1ec8701012e452414b95a7239218fc35a8c950d3614d404c867306ee4eda04bc00b001e02bc1ec808f022e1c043da85c127fa1a6c31086b50222281404b403d83c247249fe400f801e02c41ec400f8016045c3da83bd015e0f6404795070e025b240cc81130e521cac1e9803d0a6a061c14c8327001e00042cc805d001a4aacb1a84ab0a4e536480c8171078a124a193c08f052e))) (q (q (ReplayFast.packedGroup 6 0x56b49f089e2898f414c2b590568957131c25544d99522136212ec70321f106de12e8cf283631b340db81b11bdd23fe07a90f68e531ca42af48e1a88e5202255c4ab146d235e15191790551142625a94f516aa14222c1c58317d922f612a8ce4914b079c0b2412f825e4062450c4651ffe3f3415e8e1a825f404470d9009025e3c8a438c419083e418a431c6e70a9d21762cf948a9093159cb5741d9960a0e440ec48378b9a34222dcc5d10b7117f6a618836897f0a1425f41d983b217f2423c5e32cd520de1438625043a08fc307482f896e13622f1c5e3262d1fee31387fa8e6715543998c4f0e850d5e1378356904b01a4033836b18ed1dce248877284ef09dc2b8481da27a179c65447638cf612b41ff86ab0ffe44f43b1456fa57215ba408d07709c63be2400c691256d1fde2d783428fb71214b6047af8b5e1eba01cc6a10d0200e2075c61101d50fc62ea83f11a15064e257819286a30d5c1a8949f14c11f56015840c8f971a043448ad08f5f457c2e947ad8c6a0ffc3f8883908fe2edc57247478df618d43a344a78a62129c8c247a78b5e1904b1047578d222a44a3045d381ca576a120c2410ba6574a3a3c3ff0aee12bc8da96d30eae2054059827910721d1c170477f8d1e1baa388c6270e21030632080c08ec74dd457246718ce21bba3abc44322665b7a3a9c615100108d61ff82348e8f08bc57247418e061d023a2c13309d51d0625b8c9e8e6b0b8c99146bba16615621c0c3810cf21aea398d3b708dd06860d08ffe87af24443a283d687a731dc1e9472d81a24fc212ec25304ba3f32351c27301a23822169c08901ae1a8c089848505a51c665188a01070e27ba1c0c69128c20c245ce83808e1f0e8ca1c46ff80fa4e5237ac5d7001229241c28a068baf175c1c2838913d1131e50684c686472e5c151832306d51bb664b8283273d1b8e0f183688dbb021c0448d6481370a3c04d46d99c563ca40dc8ee88daf1acc322410d8d66043437741b5836a3ae2369c61326151b4636f86d30cf91b3678d8e09037a3dea365c3c707763ffa351c0d1022651a4a7e45858b7625e229ac5350b0a590a34ec31d2c291a667218e3b0ad6380a34bc4af0886519a33fc627047e46342378289050a32aa33bc5650ace360a339c43108dd193e36b86cb0cf9170625b88b4802f005c94941d983b217022e2c249069914b62e2852d0aca159c7ba46458d3e51322fdcdb51b0a15a46df41b5836a06dc6ef45c58a5a412c2b48f768a5b4154826856b1ef10b6e2fd82da832718b4b48853080db01b4296408f83262b12007c00f0c4a471430e8740801f003c5e185c5011d17f60ec8bfa8b8b1cfc11b800f0b8a1cfc2b0805e8baf28241c189f68b8b45942504237846e307a02fc05f214916fe34892b0811f023cb2b452d8a5a3e7a2d5d469022514fe142802c8a5b42442b5909c8a33415c2b38f7a88b74e8422d42f985f20ee41db8f5485f33d9c1e18f56846f2cf47ce85651f2d02b634892e880db01b44b88f9880db159c2b4908c801f003c036873f050e4294898855c80db02b4007873f05f201b4ab685ab011e0e2431681f1159e08dc56a406d889e463c05881a9034a01b40c0818902be46b47d290a11b8e10a4139815b0ec64c7217cc73f001e02b49218bc517ae2ffc5fc84af0d5218b48a9887d10f6459c28c8b81011e110417c8ae68a33463c05881a9034a01b40c081891f4a28e40af91ad2ccd0be62988173034a068ca0990df014e049c17c8c8b005a14b41f68bee8987110c40896a8815b1cfc2ac805f9f4a159c850400f815a017c00784c316722cb42a08b1116ba1aa425780b1034a05cc5ab919f10f6459c29884431639130e02f83830a322b6c047d2ed0262439c33d84bb097206a4b73808f09851466007805f0b7e0e0c2a0853f0a820e442f688170a3212bc1c181f1016206940b9853108862b322dfc38315a62f042a092e716dd14fe58192e717251466976813121ce19ec2df96e702fe146202fc00f00be02b639f85592149017e2a183850a7e0e249738a9a801f003ca169656801f595c007855d060204c4976812b03464f9425d84b929e207840bf8df906ad003e39e90a50e7a3e9485083c7078a0eec0079021208a41745e2827106c60cec0988be309ae06a484380ad00bd003e1c292e7001d170e58e8485162117065c78485177516de001845908a230f22d5cbf917aa15145bf417780060f6c05881768b3327c42c7c3891471003e0078b088a9f05c48d2453f960e151c59c420f841e29942a18a688a6b14d40da81b31c5114d677381b71bc1025e219809689bf000c21084151a5d13760fc8f9e899b0e441ca89d88183030499144c7942a121450e44a599e2268224bd55f271a26a224ac0490ced11c60b791b083b311c40ec848916d1124e3098752891f3e7c78381b31c9111c624881d888cb439415982b71c29100e20b84028377119423881bb037a3792238cdef037e3a9a232ce2d1dd606e479544538fbe10121bbc37718c6334a223d6cf1495100642484010f110d3e080834e8853599c7d243d9a0b63c2c0df8e4a87a7301c1a843d1872e235a06ec0dd19650f2633d8698877b0374b91437782e61d1a1b3c15b1a710d3e0a6890a8687184cb6a4327882a23fa190c14b1bb10bce374951a8533058460d403d8bae00f2137c2630851) (ReplayFast.packedGroup 6 0x1b041b3901a87df0fbc80f441d84aa0ce47e643ef86223b5473a80fd0752367c0f98ded2042102cacf90192b5e1df43b383bc87530c440f994051bd90d6e2118417083a0d0680d9011201213c4a6c431183e60c4219bc1f310dd031e06780c6864f34040ad8159029a054c80d8ffb1daa39d40af8341066e1344277857c862321bc19d86ca8533392c71883271c81027e6928c831a4a027a108d05d076e41120bbc98b1bc505ae18882871066463c13580b10e0a05dc07b846302d6135c0968081250e4f1a0bbc35b02ee1314a0981810046463c38291ad28fa0a1c4198211178602c4234829926ee06a41d4872909950a661ad8177098a008c14394130302463c38291ad28fa20cc106821117860a648e7855e853302c423483a9032e0a6423883ee8753304c0d4812d09964a8c214859886b7473c44c417798261314a3e835b02ee0ea439f417797861314a3e941303020d6c3ba918f050e20cc10680b10422273c11089db08d205dc036819726ee0fbe9f2835282ef463c60987050c0e218c267872102ed0d6e0588bc3098a504ca3e81810046463c8d68287106608444e7835b07de276c8e7855f27b2429484c84710aca42821f7c1810162113c15783a90abe371c726808501a2125c6688429032e3a621adc0b11786463c1438833098a0844a3e94130302273c609835b0752157c39f8f0c86b702c45e1918f050e20cc262821128fa504c0c089cf06b61dd478383ef27923bea1f7c5690aca3af42388f0086b702c45e1918f050e20cc262821128fa504c0c08311139e008c0c286270b3a0884135870513b611a41f7835b099e27621adc26b046e065c9f2835a93b74f248c7416b812e272c0b589d995de06a21adc46907de0d6c77f8f0b0aca3c124e7cc13030a1c1414c81a9025a057c88a86b1074a015c39e855f00bd05de1438833231e09ac0bb873c86231804262947d2576463c1688287106609ac07b82f6830b0c440c290de898b0a1c05884c526f527066098b909377190c39749b788aa555a4d7c3711859269e5fc8515058919860ba84430cc1269691b8858934311f43f892d089db13b4005499f98262fba4c8c1450ee632945d88131191926160ed942e92e325c45568c1307122dba4bcc3a51ef525c60048b6c8d631ac434884b50af9255e2da89b6926f184ca32493388ca3ffa498c38b21ad21063178840925b108c20b841d203640448048c470c0d061e8598187169a14fe144853e88c7118c230857e923f054407e93929227585474c490d87fe328a485c389155d241e1c28389154518de2bb86370be1239e5dc82e914e12386b2d884a84bb1aac11a400380060972457c0031215216e00188e08eaf000c3ab473180061cc2368c0030da11b5e00186d68c9f000c327431580060c52322c0030c891b3e00186ce90b3000ca93435b80060d6a12cc00304b120160018c8e82c7000c0b147738006247a134c00304d11d2600196a68dbf000c51246a38006241a02bc00300ad08e600182388cfb000ca8b467980063022338c00314b5132e00184ca8127000c049466d80062692164c003059104460018110864b000c19246678006548232fc0032661196e00193348c3b000c98f460f8006267a303c003276d181600188588beb000c57541078006041a2dbc003223d13e600184f88b67000c888459d800644122bfc0030c1d15f6001867c8af7184cb61457980062d4a202c3cf0809137e328969e89a73034b6f44b985d20f2a254c0b32645116e001845a88a719ac33843c980061b7c0b141b1871606c21afc5410ee5030617a80c0868f027435140ad897202b2028c14f00a1004e3188012865319bc1e442418c820902114c545228e467c32884410cb608a4295425b883a362a0bbc6b3068d04de30a865e822f1aac2ce405184a60d7a009c38d2251000e0018117033a5caa001c0130af6096c026804f121a000c66496d7130e530c4dc854702ee24c2001c1770006096c028806500d6134c09b84a90b6d04de12d8003022e066ca6191ab0949000e12d8013026e000c27087b480a3004c12d890d00ca01ac6a684a90651000e009890d009e137c0258051009a00fc0018035194233ac6958d4d029a09541e7859708a61d2209bc13700262434027804d009615ec6a68ceb1a56201448944d3802615e42bd8937126216cc49643298092013c00183db09a6004c4868d3b18d211446748920825303dc21b8bc68027000c1ed86050c0e17d40948013065211bc45782a8802717d430e8012894b239c4ab91f70a8e249210cc06500d612a2009c2190026000c1ed84d30652045c0cb91ab094a255c8fb85b71249129610c804f12e201240018d2b18ca34d462083cf19c50ca62be8012843315fc25282190026129433c832917e2045a252c129002612942bfc01318e215f60ce8116894b148c42240138026533412dc1170262531c08b857f0afa049c053802c802724cc094866d0cce1b9c0b886e904e2045ca53885b086e03dc009825b16aa000c1ed85790af6337c252485b82521b9c374897902521b9c08b94a70cce05c4499866d0a46216a4bccccf1ab635046a785691309216e42d95ba926704a449986e7298924ce4998cce92e3000c20a841d1a5124ce1e38cfe925f1d543c883e09227165c4b0490d80d601a489c490b8d7e191427d91128d9b)) (q (ReplayFast.packedGroup 6 0x1140d5807b0856406407194e91f5a0834078407b820207540d5807b01e3273409c80bb8f0a1d7c2ac8529022501ee015824708190186217885d0b3e1f52008d02103923c8c0d580571daa040403d901b10a21e1400890190a96074c70d87890ee2022407180bb090a018205cc045184d00460d580571daa40840e48f23020201ec80d88510f121f843b887850ef2074c70d80890086011405c8413087210c42159009202200d41e78405002216544ba820704960abc4d481151b3d02e681080f50356015c76a81c91e46040403d901b10a21e14251844f00c101ee81081c91e4607547ff81d31c3601140d5816f00f602e407a808110363f3416b82bd118a0a4c1b884e4817306ac81081c903a601ec02280b9009e309a05cd02103a6406407180571daa072470d81ab202204bc0858417080206da03dc437086610b40974045844e3b5403d8f23035601140cb8026808b01141ac886e80f70574022807700fe06ac05c811d01e23d9402b8ed500f60674267860c81e302e4227815d008a01dc0d581590396367caab901f21ee33f203dc35900f601dc034807f1cea341c348852101e20f5c2dc922a839702c405c411d808a0d6408e8ed500ae072a08ec045203602e4227835910de04040d580610f0a2522030d1eb0ef204546cf955f00c104560ce93cb1ce90386a848e74817302e46cf8045022a3d940ac807700fe06ac80f84a3203233f44db40b9a042011408a8f6502b205741ac824d00fe06ac9a3901901c207343d0820900a65564804811d29b2447491d84f10b9e495405c4115822a01860308e1a822b011402b8ed5029e02f4126807700fe06ac14a8d9f12921cb43c2878923d60454251955f0906406214ac0571daa06ac0dec19d031739d418c961482bb01140c58f2302ba3d9402b8ed5020206f43c2875f2042074c0ea8e1b1ffe02244d741bd80ae3b540d5894882bb062c02281591e460574808807700fe06ac14a8e1b037a128c80c4295808a0efc81081e91ffd06f60e691f12aa5062e0de818a82bb0574113c057008a0d640e5c8a520410576808815d204206ac0228359089e407c76a814f1eca062c79181cb1c3608260f4816483973b5412680d303960d3c8f7878519fa47ac47c88ab20124ecc6cf41cb9daa0404023824d09c6406c47c900907de133c3bb8e750ed60a541fc936e831701141ac818b204105760ae8f23037b0724810415d80c2386c76a804503560404044902103aa3ffc4a4878502b71d7c4d7410b997201860e99020808b093403d807700fe06ac7fd8a6104da09d40858f6500c205740de81cb041225d480c80e11f5a00cc7e68045203e33f4aa3815b02a6406c73a84cf09a21b0caec85910b522faa104d01901c209d40ae826d1f5a00cc03b807f00f629847e68045049a407c67e954702b6054c80d8e75099e134480486c30b2212620e5cffb02163d940de901901c209d4030815d04da3eb4019807700fe01ec5308fcd008a09340d581cb23461e840e6c10f203d072e03b806900fe05340ad8ed520360da427b41bd80c201fc9f4415da0461094210901927664022030cffb02163d9403b807f00f629847e6804504ea408c6cf806102ba40840f381e11daa3c8c0de84270842106c1a041bd849a01dc03f949b044e565480c415d9eca053419d8ed480c3042c7b28d9f04da3eb403b807f00f629847e68209049a06ac7ff815d1c36018476a81e5204101860d5824d00ee01fc03d8a6104ea09b47d68fcd0412042c7b28d9f1ffe057470d80d920460534030901b29d21e249b9835b1e4501860a681331b3e036413a902300ee01fc03d8a611f9a09b412680611f5a00cc02284cf06aa40220dbc4cf1ce9057606c8fcd010a54043b787b3283d042e02b8ed504da3eb40d5810b0d3a39d2085c19d172d02f602b8ed5020203f420f8f2280af015c73a803102c2340470c80531c3602f40e68cc12872033c076833b2032367c7fd8155203e0d241a29561036e1d944968758817b386470d80bd039e408205ec0b31ffe015c73a8161040a50e406780ed2032367c05e8f2301fe06f480f845507524e1481085291972140447d40bd810a02cc7ff81610216407cab083b70ec23fec3b5833f1f9a0af405e90212ace32e20a3c2a3043a08fc376405783963fec02b8345028d015e0e58ffb1a02040c0b08463039a44540ce80570692367c80d901f1f9a06dc0ae8045005e07340b08cc12872033c07390191c36488cab044639ffe072c1db8ffa8397340408181610396057c88a902109f6058c86386450d2252820e5c1cb1c360cec7ff81971e460cfc7e682bd033a1f3c6cf43cdaa92386a156c2bd1f9a0cfc0b2425ba032108c0a88f2309c2138c808819d1b3e0a5c043845501421da43f194d9093e4024156825b079a56c4811441f832e39d220ed39b2ac1102e0cc8d9e87df133c9d88e7487530a5c043845527020282188d01f1b3e056c048856701b207fc3ce83ef20120ea41888ed487df107ca8a43a982b602446cf80d903fe1e7c4048af120220ea427094d88753056c0488d9f01b207fc3ce91eb0f361e0c9d2885086cf4dfc6cf435b83be408214fc1e1204102461d48d9f066e06ac0f98311081637b476a90212b3e40641ad8091018e010c14f832707de05a480f84552232093420e90232746202c098836b05e6) (q (ReplayFast.packedGroup 6 0x53c72583c51c12065c6f786dd0202393409e878523d61d7c1de89af1c8238b40ea9438806b015c0288313009637940278e3709c6391c2708359003a1ed436086b3245600d471884cf2b360152028c057009637940278e3709c6391c270806700d63904293804f1c6e012c0268359069a37947268e1504a6053c36086b300a20d4c3e48301110a021a01ace41009601341ac834d1bca013c71b8e4d1c2a094c0a7803500f601443e48087911e3824041c1d512fd01ee0278e37009637942718e4706b201341a983090706139202bc04f1c6e012c6f284e31c8e01949ee404585ee0042013d2c10641004603d8011004e3d940418057008a36ac07381670409020e0138f6500ae011403d8dab2042020caa68d9e810739d40138f6500ae011403d8f231b56039c008952f203e081480d93cb00fa1df49c187672a7a406203dd021004e3d9402b8ed5032e066473a8d9f00f6386c04280d119a101ee0138f650022065c73a901f010601ec80880571daa54d4acf901b203210642718565100d020e01380bd1ec901ee0138f65017a009c7b2840b203e009c7b2971f1c36065c73a80271eca015c76a814b023610743be90190ece03d421595952abd01160138f6500ae3b54022901b02a202f403d8e752042023480f80831e460664b8f8d9f010e0242041c0271eca015c76a80452036054405e807b1cea046c3bb878f011a138481080110ab614a40bd811301060f32046c07b1cea009c7b280452036015c48f8ed480f7009c7b2801102ce01ec0464087804e3d9407a80571daa138c87b901080f7009c7b281971e46407c022901b00ae3b54240856504b6152a022d01f004e3d940b780112872021c0138f65002201ec80c902108aa011427880a11c3632e49c240a1804e3d940089534808b40640138f65010e00448638455008a40840138f6500ae3b54008807901ce0b7ca988e1b0d220b4c9c28f231972065c6d940879ff6009c7b280571daa062c0138f65017a3fec05c80571daa053c0228011033a065c6cf8f23010e031c2a090212a62138409d878523d6324c0508e1b27060a5a063c011004e3d940ce8d9f032e3c8c04380bd02de05ec3ca84cf0ece4024a7c808c8173009c7b280571daa053c21b8433087610b480c9009204640442288261129639d40ce80dd1b3d024680c841d1c3501160138f6502de0044022808da8724062022c0271eca015c76a80451ff606f424080111b3e1154b048a10808b120400880271eca0114508845500f701ec6cf4045804e3d94008804500f611a426781a680f703b48634045804e3d940cc9608804f011480d80611e46024481095071daa009c022901b03e63404365886f09a21324333406180c2011480d807b203e004404880b919fa10dc04640b9a1a205cc4518a39026227c41c38a03158a463c18d408d808a406c03d8173099e4024264901f011a386c044801119fa408405c815f1daa54c408987950ab61d9c8749513268e367a05cd01f2042011480d807b099e40240468e1b01120044193809109c213d42788ed52022040409d8793079e10543c2854125010236046901900220c9c048901f19fa26dc1b3408d808a406c21b938280f739d407f809129b654243bb87830f1e407c022901b0122004467e843720424e0c70d808902f614a42ad84f501c10116022806100220c9c048901f0622159c4a2879f101247f480493b318fe4062022c33700f63c8c02286ca80f701ec73a819b06210116030833b1daa0114a73407b80c201ec365406181b201846cf407b81220cdc19d8ed501fa341428a94da80c300440698e1b011a031a022c567203d00460088f65008a386c81081e90d9501160228f23053e00443658f64808b011409880b8808b00447b2807b00c23b540b980b303da011405dc1ab076202ec02c4045802201ec05c80451a0221bc0b4836b06661ac2030c06100f701ec0b980b300223ffc15681ea817301ec04481ab1cea03fc0718ed501721ddc3c7902102f2079cb5f40e39cea00447b280e32e4a1e12071c0111eca06ac02c40e180b23b5205cc01101c23d9203dc0111eca26b40d5876f0f0e016476a876b0f361dec069807b0716059407080111eca06ac680867d2036251480f407b835600447b289ad0ede1e1c02c8ed51ffe01860f3902080b305349b9401180ae3b5481081c903a607547918e1b1ffe0224008815b0ed900460d580571daa40840e981c91e4607547ff801100c23f3402c901b1c360af4a6a80cf01c64f7480c40599c360af4270815109c64dcc808878b0f121edc3b894d500b2038c11d90190b2a568a030c04d008a309c03082af0022015c76a902103923c8c08081d31c3606ac03d901b02a2138c808842b2032038c9b594d480f740840e9806110a6004427081c91e46386c04480571daa04040d58437085a406480895530ab21db429487a480c3013481081d51ffe074c70d81c91e460114030901b01e2092c2ca80b9086e10cc216807a81e3018480d804d0022138402b8ed520420724791810103a6386c0218045035600ac103820d1f5a00cc12389112022309c0448437086640648049553079e49f203dd011203240241e7840280c340840e48f2300ae3b5408081ab02a201843c4813880c3004427080571daa138c80880612046054481081c91e4604040ea81d31c36) (ReplayFast.packedGroup 6 0x2c08d8573211a423c41387230fe21d4c2ed810882372cb40fc851516b612dc34885c10b7e057c09694d90236047477d8eb70e4e08140cb80e70b790476596891d09c63e140cb844c82373bfc271907c822b1284089c03d0217247405c40ff89024b4c2e140df807a595c48e8aa7163a02e458885c301be31545ae40df887e060cb378b2d28a6496c084887f10fa54dc4068601217e2d6c357875316ad00f61c4838511b203fc554810b0306595c089861b0a8e2a5c31c80df0ca21a043438715011e477443f83f1007a1fa461381911711044e1c2838911b2044a085c38507122364085811381722a52085c0ff1552175c1cb83850712595c2a3933f0e9e243c54b40ff870a0e2454b810b185e03fc08985d72cae186c1c48547121e209c41187e90e9a5b6497b83db011e14842df4113acde03fe0858c2f070a0e2407f8a4f0a6e0e241c2810b185e2a6454b96570c360e141c48547090a52c42b8886d104e208c8ee87e90fe21d3431096d90bb64bdc1ed8109106e023a085c3850712236405c4101816e1a4c49a80e281ff0e241c28a972cae151c0788c550bad03c6599890e81c718bc21f848708f9038631c80b71341037e30d86390dee151c933887310d621d43f487f121761d3c5c4923f230a4b3438a83a705761964b4540dd95522f62063caa9160502f66178aba8147241c57d408f8146023c57f914b2389023e04780c681734b4cadf843101624f5ca0183eb0ff502a61ff9048811f023c9438a56811f263c47980a916020e5485b8aff017227d40478ad9169e05ac55c408f91e6023a05ccb0111e60e7c861816b02e606341778876815302a48a089f48153263c05181f9072625e40d582af01460b1417491550021028e05e8aa5228623cc05e8aa502d62ae405480a3017102a658080bd239e2a92051c0bd154a02a456c91470145036631584892ca61432068c81510fe0cac29540bd870a02e66098afe8153263c609873d01722ae45658c1315fe151c05489f5017a209c48740bd817a02e455c8c1315fe02a44fa914b11e61fc497c8a570bea031e1c28aa4817b304c57f80b91572151c05489f51596121484883a32872137205cd19d182623cc39c90b322961c8c0c380028153304c39e855522d102967bb91cd2095028e4fa839f0c66295c1468af28143355c3d88408813f3dd43938f968137131c7bd409189220f42046cf7b035e3caa043c1a3034e01ee076820480b312dc30740578a42002a013cc131472009c1c28a02806b02a404d4027804e27c4609858e806711040c940279146274a002c0271c1200cc0ce8dd100963794002831313661df43ec804f1c6e013470a801f00d630a4707822b01620fd47188299006a135a002c0271c1200cc0cc819d1ba20014712804d1c2a012c6f28c291c1e48c4868805723c60df419990de80af00cc72590d101620e2447a88db0a8e23a2019c0271c12013c71b8d650066065c6f78e4b0dba015c7188415079e11641ee87d70eca028a02bc0330262012c6f280271c1200cc0cb8def02020014712804f1c6e019c0348057099e391c27184fc806735940278e37009a38540258de5003a37446148e0f00660164918959b0e1a393c2cb960111da0e244dc4059809637940268e151ba230a47078065003e01a40358c6d062626cc3be876700b20fd49978009089e029469280db08c200443a482f7138a0e141689117122901666e8804b1bca013470a8c291c1e0014712831f263100ce0258de5009a385461480271c1200cc18980588067012c6f2804d1c2a30a47078033246101660278e371c6210540258de50296359400289b30eee1df43c087df0ece1f643fe809f006a391c27186cd0a36101442f83e0806b013c71b804b1bca052c07e9411089e5442019ce31009637940a580fd009e38dc2c08cdd0235009e0f980270066383c01a8d6504e606a401792310b02012c6f2814d009e38dc0268e1500a60164718858b099e393c7258e4704aa138c4244059809e38dc02b802f00a60f3c1f087910eaa01641ef40358066383c14d83c7002100ce0258de5009a385401a8e31006601ec6148dd080f7013c71b804b1bca066c02b84cf1c9637bc72384e30ace268a019c0351c62013470a824f0066012c6f2814d009e38dc02982731852374402b84cf1c96391c2718567069500d60268e15049e012c6f2814d009e38dc0298415006a3594139911900b31164725403583e6012c01a8dd1033615246f7804f1c6e10540268e15049e00cc6f2814d00d2014c02c878b0f121edc8d189b101be0abc89a8010806b013470a804b18523792013c04d1c2a012c6f281311ba2009c13980df00220a6c6148e0e804f0c4c0258de5026237444d9877d0ef200c40a681f3000a38940278e37009a385402988bd1c9e009c707831f006a1d54128801100a30a6c0d44035809e38dc033806918da105420c8e311c8e162c9d68606804f0c4c0258de5026237444d9877d0f5601349af8e14800b012c6f2803500a200140138dd080af105420c8e31099e391a002c13100a200d4026804b1c2a094c6f2814f06b2013c71b806700ca01a446f834d0d7e12d42858509099e38c4725841500ae359400280db068e188c0084057833a0f147044051862e383c028829b00ab0f0c008405180a20c646e8405180ce359401a804b1bca))))) (q (q (q (ReplayFast.packedGroup 6 0x28201fc38b007e04940f1860f104904961c586ad014100fea8f804f009201a40358125007e1b042f08139119a232c2da80052112426c23988c2827301a4a8f806b007e1b042f080490272053400282bd022504e61c68914807f04e4092838b027604f401f838f111900fe46886ad1186547c465964b2ad62314464803f118d04f60928139071a04ee1c5951f117e042448b930911fa0e4c44885552c962424481803f120104e60928139029e04f409d8958829f04e4092951f0036006400e801f00d201ac36085e1118625440a6d51f029a16d44a7414d87160134024870a8273049409c813d917e011448a4139824a04e409d838d11a504ee1c5813b0d5a1a340fb413b871a234209cc1250276547c09e806900d61b042f08138827b304c4dc413b871a233209cc04f009216d43ae8004824b0e2c380812518d6190c141857e826b0124002804f00965be477a412fa0a611cc8244119840a02d2089c049000a013c0268fdd08e63f8a05ac049009e4a94002804b0bba06cc2398ef4800302d438380010e7d035e892803a81430c248fa4001816a1c1c000951f0e4e04bc29485550aa21d0c06b800b0226251c01380a1090e4b4c494411380ce0194102804f023222a444b889b09120ffc83a8f850ace044a08cc049009614d42968049009602842b281b481af019c03282052a3e013c00d8019003a007c024898d136a2544456811903f20ffc7b980d7037e37f2097c001025e04d422b855a826b04bc00080b50e4e31dc36d871f00ca012c0358135285e1b8c32d88dd070e23f209ac12f000202d4393855718ee1b6c38f8065009601ac09a942f0dc6196c4718387120504d6a8f804b026a26d44b08987126e50bc34488ec826b012c09a942f0712237a09ac6c100ca012c035803f285e1b8c32d88e9070e242201fc3ff0d5618d4221803f0a862be4b6f8ca3102a205c28b85130fe220e443a847710ce4b1c244848b04aa222c2e5412f80021c7c393870118ee019c034836b03c6191205acc13016904b642596c4816b00044e289990e7e547c39389b9025a25dc09780a11172155c4ac8967088625343558235016a24ea050c06700ca012402581ab040a0282097c48912b104b64cc806700ca01240258555040a22e44ac84890141035e025854d1d6d02d62d894491355000644c8c130092012c0008959128e04b444b897f06ee02d447e818d1286150c24740b58096012444b8377128e006c00c836d032a1c244a08049009e547c4a78887009a012caf588c303f23e4c75e8f4f1f1238141198231082e0ff406b80b5026904b60008c1312b22264a378982800322640008c13025a04bc09c84890276002c3848a1b12ee0e14481413b809e41e40248e3d009605dc2838e4502a2138c4ae96cb03063cb209ccc5512e504bea8f804f12fa227c454870911360ffc83c8485233a224a096d51f009e01244b789870e12257c1ff8c55004e38d405b95eb1191000644c8c13009e012409d812d1c8a0004027804b0272258a096cc13113204ec0978049009e012c2888507025a259a09dc12f0092013c025817709c204ec244800b12d241e209dc12f12ca150c4e2412faa3e013c4c384f312be0ffc09790791252121c4c641398d6e53d2097d51f130e0124027804b02ee110c1ff8e35025e51c440a883910ce16bc09c915f130104e6a8f898724fe2632097c1730372009c1d89474825b150c41f411d8012115c46e89410d1217ac01b89430a8e4674490411b8d5e24f208cc9630e1225ca07ec0fd083901160328069055e0ba402241158aa2467425e87030a421a4461f88f708b604642df4113a11617042df815f29b22042085c61305720d7c42683c701ff18bcb6340df89de216a05dc389070a023c5878b2b122e2cdc90e8687184a2d22052c915243a241c3438c25168d028e342868300122bb204fc6270afe0a2425f4087acae01b603685d718aa005c1c1803d11ea021a036c03d002e0e0c47a806d010f028c05c84a080db07e400b838f035600f41c188f50176021c03685510172211c250800b15a6027c05281970a2a1704047406da33a00f400b80bb13ba1d0c04384b7000222d4250819700d9021ea8e81f9002e0e3c0d5803d070623d405d8551008202e4423800b09422aec04f808701be2962052c0a50e4e423a043c4b72a6e17e422580ff25d601f404340ff825a06748d8932481bf12dc47a86fd04fa18f405b879715da1a6c22640bb87062bea051c03d002e4b4c02080a301fe060c39f8f2f21320dc42a9905303ce07a40ea8eff1c8202ec7cb40a381be12dc05140df8bae00f4ada92d3008203fc2888397230a588c44040a3807a4b4c02080ff0146037a07fc03d0fb5037e39f908e8147175c01e95b5072e010431c92d301461f6c9ad40a3807a005c969856500821cfc05185612131028e2eb95b5072e18e48c2887f0fe21cfc2b285d7072e4624829887f10321afc1c18abb014651748cc83f70786142c19d903c802f00f455380df0bae2c74b2b80ff0226037431c8397231221fc3f8810b16224be4a2e8a5f07ee128439f909916ae42b430a8017021216bc2da856111122d6a089c03d2cae03fc06f85d703f2044c25e855124e25a042508551163a3e4caa48e3d016e59cc52f4113822a00f459681131622037c2eb96570d7203fc58e81f916ae) (ReplayFast.packedGroup 6 0x595c1c28009167d08ee58283852cf108d66de83a71c8108ce35e830d0af9006630a86a9001a496c43f88190af6097c21f862f0fe211f406a847707f2011c3f48c3110f61d342a3801909b622c428b892e846321cc43f84df233d08ae21f862f0c2a1fa43f88819103e117c91f82b101fd08662d88234841b190412490ad028a0b8420380c301410826353800c833f15040cf4207816e0ba4317848901fe212c3de87eb225a5862052c0ff014a212a06ec6110b09031e06e80c6814b1bec2218840808b011471c85691c01005eaf58c1310a6029400b82090e6e2d5a00bc0171826081c248861510a61c9c0528643167215041068b2d2c56282458e81f9230e18bc41382770fe20b8c254923e841b029410385410c2a214c393871f0c8649bc40a8b1d0ea61d1c0844207814a02ee6098b42814b02ec052870116461c1c3b996568177113c58284a10176151c84840bb889e2c1438388530e86029405d8b29163658ac2a8820d140d02ee42987270a8e081cb158551043208348c380bb1629086632189fd140218bc10c4207814a190c589862f040e27fc6278b2104330ae43f6884d247e5b140598734840f151c052870703f208344368206842712448c380bb8572208a052c0bb0426005c052810b87120862052c7070dea07e41af80a48177084c05d8c4f02162c6c113c38900122a5a085c3890216086659a80091535042e08580a48177190c109821909c2113c00b80ba84334bdc105886b231649bcb278b1484272cfc38380092cad08362a381f9121e2c9c411838905722a6c0408b3084171a04b7542098e86214a00bc44f18aa0824af58551002e304c5a18a0916b62cb42e186a50a2a016455381f9217a21942b940178e9608245ab8009002d082625b860f007b1c1c01e4207964a020404341f79826297c52e83890012293a0fac1090d0a584a0f6c66520fd078e14295dc839b57d45a89366833f12448c38baf195d04460838111033d072e0d281a702ce50e209bc615092258c442a874f109a459c1748631088204dc90d852f230e09ec13f84b109665ba20dfd3c50dca17120dec2e32c8106e60b091b0836f2e5c1518263069906d6332866b06a106ce180869f02be550c42c41af8d7e19120d1c3a7247d064697d930f016e123413d94eb057d062e0fa84e9079505160a29342830f0fb4016417b809a187204fc2e900210006000809e8173000405c416b800205aa0bcc001030d05de000853e825300040944165800232720aec00109b1056e00085b882b300043ab414f80020e020a6c0012d31003e000800e827b000433f40958002025202ec00100b904ee0008710827300043dc41358002274a092c0011395047600088a6823700043fc4119800224aa089c0011a39035e0008c26816b000443440a18002301a045c0010425020e00094de81030004612406b80022f1a034c0010b45019e0008b5e80cb00041b4406180022bba027c001108901360008a9280970004548402d800200b2024c001010101162b385651bfd00fe33b85fa80773b042b58efe807352fc744401d962e3dea006c62d0019006e30890ca80332f2438a40058d5a4a32000c21900ce0194027804900d201ac000803f0032011400e899d11aa256c2b68489000a006c2a981191175006e027907d026a019c035896b07fe138c4de908f0236149a002c001007e013c024801d12b615b44ce801909120114002897b0abe06ac1d38dbd0162006c49f401d800200fc00c803b009a018400e8943128e0e142a188fd0072449c4aa855f023900760258001007e006401d80b10092013c2278045003a0012030c04b01620124027804b089e00ec000803f00320114002926312b200762b6801d0abe06ac24b404b8002006402280610106012c49d8625238a24ea030c00100320114030808381062482030c03b0e0e12940008019212e012c492404d80020064022806500d20bdc02688c10096230a026d18f117e0e1493188d28077000400c8045011600ec96988c0807700fc06b8001007e006404589950226013c0248045000a24a46e78d3f20fa11d40268c53007501363168049000a0134300936921a20b8c49d861300c2192a045c0010032011402580838c2a18b4027804d128e230c2488fe320fa020c171864b109642ec8568633129d020e316804d009243d416b894f071645d42cb94248097000400c8615008a0124002804f009a044c21f84871a7e41f403091992bfe012c2d785972c02232a030c62d0df2213442590c12176022c10592930c6608f41c887b30501012e000804f009215b402682e305ae020c1e392a4803f475c7e0401d809e012465b8dbc8033006486889c48037150484a40198036006400e801f12a2012c1c2891507120604adc88ee8097019c0328119115900fe0008061007e02844a9894713ba049402580b4824b155c44b404b80ce019410285570016013c02580831dd64124901905681430284033806500360064024804b035608144a984290a921e8c05ac00b046e251a030c001007e01840278049000a02d42b68083025d0186000803f009e0124002812f024a0124027856d01064a9409a811302721224030804510a62232030c04f20fa0124002806500d207842ab83b31e5e002c17b80612402423a09cc027008a0ecc4644125876222b2050c6b9074a)) (q (ReplayFast.packedGroup 6 0xfe66098a3087eb304c59c43f198262f021f7cc1317c10fae6098afa87cb304c57343e198262fd21efcc1317fd0f766098a4c87b7304c50443cf9826291a1e6cc13151d0efe6098c228777304c5c043b398262e9a1d5cc1315050ea66098bb2874b304c52443a3982629c21d0cc1317950e066098b5c86ff304c60e437d98262f321bdcc1318150de66098bb886ef304c546437398262ef21b8cc1317250dbe6098c2086d3304c5ab436798262e821b1cc1317d10d7e6098be486b7304c60a435598262c0a1a7cc1313ed0d2e6098ad28693304c56d434798262bd21a2cc1316cd0d066098b8c8677304c53443379826285a195cc1315750c9e6098b10864b304c5ee4323982628fa190cc13150d0c7e6098aec862f304c5a5431581b647ea188cc132cee021a17fc1d5218d0bf660980b50e4e1cfa17cc31312263c3217ad6a522990bbe60985d91fb6417c82485d30b2e56320efc1df2d190bae21f80e085cf062486f404785fe0b9a021c047008613aa173c2fd2dd10a5e2ae8fa4852b09ac9d5423b852e0a52022d22b235e019201fc03f074e011201fc03f1b0e17ec2b583e480b708ec02d42e18a860afa02ec679061a0c2c02e42db8d661c0c34f8239134a50ba066c9c9019a1f12096c62b2afe04b216bc39309710b4e1c8839503ed0b3e31688e10c8d02be05795e1205d0b361ed8481287a5104326417f8d52003201ac17f018600d215fc6ab12190aee6098a4a8573190c988878c8563039caba853a839b07342ec42ad802e07da154c7010ee50a7e56d838316710a66301826f29ae0a9a14bc359078a0be214ac2f907763d9a147c4232b410a060b886e92a9509fe3729620836708e40d9427b8bfe5a8213bc7432391070e95d80b1038509ce34886cf0d66193c37840d581aa5c82106c36106c601220d8ce85063a3ee2046c1b1011900c613980311d2a0834004898884e704c44728c130712264a132c3ed014e00b2106d0d113262414b3b896d02d615144934145841a0514856828b051e0c345ef4235896a1b7a02dc05b13ce282a0a3c5f305b504e614182a90bee051a07ed01d078640fa05ac28728f6003e0cc800f031a02d2007c2870546517c11a8997239e04e400780fd0e7e07f60fe801081fb1c14a8586e70daa4efc370880506f20dfc2be838b02e612b425080fb01322dcc5b192ff094e2e3a007d1cf050e08d4a2f82a304ca09cca85837906fe0cec007819713861cfc8528f0d2132371c8508e991c9a054407e400f850e517c15182732a160de409c91cf067630fc007427384e6473c11a873f10dd09ce09c91cf050e08d439f845306fe560c0cb88b484cb0a1c4cb84a08273473c11a873b002204e40fec3c3208904e6143945f0546542c1bc8b970e0a0cf40fe816d02720daa0fec1fd035104e609c832484c755b45bc8bb5172504be0978e2c84c3457c1f9861f232a11bc21c93e8808b011434c425b85ce0bac8d142558d5a1dfa129c5ad2b62169a127c237004d0936438906b082a42020d1c0b1034508f60698cc6827b02c409e415b8756056a106c3ad0419000633a800084770e5c26642358e0a17f2045c08b02d5089e337876283fb05a4191416182c21a8a0fdc5230a4a01220f0cbe516ae0dd45dc41a38c4e013433992ba82b74bc40e4837a82af055c01884232e310186132806081671a440b1923a803f0d9445740078942304c893823b02b61cfc003801f01662c6c8de8b568167304c0d582af070a30845dc84850722426482982cb059e07540f08fe31c8208d47cb8f2f053626b47e0876f07061ea49af401f982609345c64007800e449c60981ab055e0b8c059825303462e4c5b383910fb6414c8c4909905960b3c0ea887f1fc608d47cb8819053607ec0fe801f0c9902ce588838900122a52003d1271826001c426884b0fd608f40598227163902ce3f384910c2a449c60981ab055e02cc72083a717124a3c2a38b39001201b211ecc13224e001c426824f092234fc6a18615047a414c12a843f06de430212ac391070a2ef2127c62d0c5e068c1c28b1e800f0b8cb6283a12c3a001a11ec4911a8a304c0d582af05c60b3c1688e41046a0e9c18a843d047a2134b628385034508f62488d3f0c2a1bf43f3845f0a8e068c86083731e5e06640f093d8834718b43178bbc82b708ec8938c13094206ac17a82e32c560ecc399823d02b62c445c68b6f16ce12240d180ff2bd202041c18aba83472e343178b770886212c3f5847707ee0ffc8568b8a82b70b8c0ad8b9b17722e84937881510325b141d0862b0b5e4f145d9415b8c860abc1718485087e056c5e68be5129a150493784af101e305440a918b058a1ad48e487e90fe220842b881a30bca1f941d3847907ee58d42d686e5059a34f20d1c43f090a0abc91f83a708be55f430c8c0a82b7121430a862f01fe213442587e70fd6056c0d1928e82b718bc0058615087e12145e085db247e22745f083a707ee472422e96350e860f6cb31815a847b449c127823d224e094e0048c2e849f08f4126c385161908f61c280168477449c11e9127182612841718b8117f22d0cb3c8ba72332185437e862f087e213442587eb049a34fc860836f04760ecc829424d97f22e0439f962b178a22741fb83ff215a2fd2059c0b301c508ee8938c13047608f45a18bff07220eb4829423d9826) (ReplayFast.packedGroup 6 0x290415c915f109a1fda023c61310fe21ec40c82b9068651245174037804e01a404c8047126e28cc01b968f063621ec3a682a10171011e2268027091218bc225843107ba0fe4b4786a9095e110c43f887b03261fc423e8477001202241fd834f1132355433182fb008d0266034919d09420262057c3dd066e5a3c30a843f271221fc84c881f079e1fc440c88cf0bde11dc323841707ee1e9a04cc0270912022e44c909880d3106c01ec08b00d200f41c48099015e04d40f840af871200f4034818101160b4404c81b3011e2abc55e86810d4243144144099807a04d4168808b00d20e241a681810712023c340926510d642ec034803d015e0264350965d250e294a057c1810712023c340926510d6462c01e90c302e645c2045c03d03c606141438833043e0c0c173802d044a022c300918d222e02bc31382f707d211aa0f1c16b007906060f1803d02d6078c034803d07120c9c0b9818104260a1c498834d05fa124c1148ab685fb0e2403481e3069a00f4193818105fa084a1a6c1f10a8a151c56a4327a18600f2109c1e305a201a401e838901322ba455e89f904262bf217ec90b15ae2b5404889ee845308a45a78ae285a3473c01e42138a86084a105c5d507ce34220f1cc51007906ce09a803c80d359dc01ec03d00d2042e098869f096e312ca1b8301025608e433c852680d301a41c2810a80d30e1401e8069001202040d98899167e2d1c2a186871aa217ac3b98b2883670e14034803d00122d62078c703025606ca034c20b05a200f41c28b3f140e0c9c1a682fd166a03c40a1862701624b4c0f181cb169a01a2078c2ad0a8e03c458d434d967e120458290e125a6128c5a34327855200f217ec1f90a8621b4193420b85a200f41c28b3f05fa050c58284a10a8e082c1a6855702620204639434d869a1554848434d89460c9e0408b4684172c6c59f830f058a082c6588b2885fb51cc8708b35168e150c251855702624294282830e80031304026800085a3002401ec38507122a741c28389152e0e141c4803d15450ae62a191670e9a5bec8da403d870a0e2401e8543212e184c55482b901fe21348b3874d236a195cb4f42b985c60ba40fb82ad2c82050a150c00902d50966723856b1c81092e373807504b2233a108c3350d9d07f6355821883f718e438b41998012023c1c48458823f047c59583850829047e8e78199131e047c20a8bbf0a86157446790a4823f06645df898f082a06048a095b9023d06668e7818d131e066443590bb17a255c49a48a7483331054adc87cb24ce05ac4b8411f8f96023c08f886b24ce25c41c3816b1655047e5e88543231642ec8698b988173009c933969f0a86002423980b9023e0e1c4f541898332087203bc07701ee092c4504167857208720afc009083100f601e8a9a82b7145427385730cae0f143644159809a11ba0a1cb0d023f002408dc32707122a5208ac0f327dd03f608a830e81eb512418b40b586c602641c28b3a8133026409a8adc815f022c168918e81330e241b1406f83120562014d42d119d0086014802102860f4a022c04501e6025c16f86e7015e01bc1db83b91fed01be022809705be02bc04c806f099e03b407a84690dce039c0798197040604c40af80fd063607c436c838907060bf419340af808a0b7c0cb820300ba156a037c045012e0b7c37384cf01e603b407a806f078602ba04cc1972a39025e02280f501ce080c0af8131032e03b42678469099203cc66280970ac2002c9898340812f14e404b90950bbe12aa04bc1f107120e0c05a832680c333ec6ac4045899e01140b380610a4e0f8c098836b033a047ca9795ab061e331404b83110ab2084204bc00b18aa4aac0ad8c2f093d01860ce952f008a133c093852303f60264373811b001631546dd8061012e18ec0db406182ce06740228061069a197415c82a08237226404cc16709a2067404c81fb0a4607f4359811a8133059c022819d09a204c404c83110ab1026629186ad0e5e046c10e4045aa5e075402288990e4a58f204bc46901322dcc1a08b7f0a8603f2022d52f03a207540228167033a133c0fe804916aa10dc21d80970ada331407d8b6283fb2e5c0fe404582ce067408e952f008a025404b8006808b0bdc1f186b30089070e31788311032161c3239611042a120417181c2894f10ec0b8804882cb1bbc0b286ea89470da458d8b2909462cd2252c37714f2128e343861728c9127e205835f06820df41bc894d06b512666098c44853f304c14f40bd982602f213bcc1304ed078660981e08147304c05140c79826031a043cc13010d01b6609806c892f304c4d3448f9826239a245cc132d55121e60987da8907304c2e9447998261eba23acc1323d911ce609871888c7304cb3c44619826175a22fcc132cad083e609820e888f304c22341ad982606b2020cc130081098e609826281cb304c07241f1982607c218dcc1306351176609916888b7304c5c344599826494a22bcc132bc5114e6099232889b304c921444b982622da218cc13116510be60989d4885b304c608442998262742213cc1314f510966098a8a8843304c52c441f982629da20ecc131639106e6098a208833304c56644179826279220acc13179d10366098b5a8817304c5fc440998262f5a203cc13165910166098aa68807304c48d4401982624621fecc1317cd))) (q (q (ReplayFast.packedGroup 6 0x122412e881d10cd018e35689bb00be07dc02980550016018c9948a5080cf4a0c8244063870e0e8a02fc0530d5a017c8a0968680bf063499b40558d5a26ec8e48a81151229bc02f8055137e07da02fc37714f212942a18a85057e134c347933280ab1ab44dd838506ed014e35689bb239e018c0fb80532c9a4c242ab871300ce017c04c80bb083a033424480b7019639046dd805480bf1ab44dd872f2612155cb2691cf00a6018c03386290c26017c01380691402110c24482b90fda015c17a4067940e0da459f8b35019a150c06583d880c74c242ab871300be0e1404c405f80a64c242ab86ad1376033406581bb032e141202ac16511fe19a2029d3090aae1c04059405181124d241b4401d801e0074028805300aa066c86c805f2cf60a6c197405f83363a1418980f11dd658549bf89c880ab01440d481310039014e00e81311d0a003c0288f7b078a40a4138905b035203bc029806b0f821464775823d1c5a567482e4053a0b600740d5800f00a23dec1e2902904e20c4c03e80531dd6076c0eb805b1c5a034c6e2405382a626cc5d887790f3a043c82984370856415c271904880a3014c007801d032e03cc86384712326441a00ec01d032e4364028808700a6171a00ec00f1ef60f14814805500a2066c08281691b5a469403786b300be053407b801d08bd017e00791a520b601e40d191af015e046422a905280ab51f422f80550a32416a02ad47d08be003c7bd83c5205204a400e405383924172028ce85001e014c0d8831904d60a74116902900a2013ca4f86b30b190146007805300a206c2029d0d9010e00f402980b100c6416a029d0d91d0a36b40d480532052021c007803d009e05b48d8905b00c605f40d14053801e34641e281551ef6416c029844f0c4e04843be87672abe0ef47169053038a266c92582c880a7021c017c03d00c5003e033801100be36b406d802f00aa1b2c7bd800f20ae05b48638cbf01ce414c0298e2d01aa1d943b0876923d61dac3f1905d00e604bc03a8157051e3a1477581032acd01d668c825704be09447dc905f1fb616242cf93e7066a13e2039c4230022036c017938705d20b94450849b051e0cfc22a8f0a80cf017c02a86cb1ef6080c82e81ab1b5a00bc007905702da00440e481d3039e3cac0298e2d0dba3bac1d3815105ca228418a841314c1017e02a86cb1ef605b403d81ab033a41740e7805e80ab01548144065870607da031c32b069215041f24061892212241a2405f9dd652fc742405b80be04949ec400f9b76003a022c55d01f5003e032806325de1b846a9806102de081403c952d00f6003c033804500b646c40398db306ca1b5437096012c420cd412385f30c06181caa282a680e754d40b791b100e601141eb4073802215842b68096801f01946a9816f00c646c400792ef0daa5a1c39784b70c02062429e406780c60194977836502de018c8d8800f00f604e2032c16f00c646c4007953500ca019c13d877280cf05bc03191b11aa6019434f831300b6003c033816f23620044a9a952d00f60ee4008816f1a32417c6d68e2d010a0354178803d0eca24cc1d2877b01be06ec775819713663a12033c01107720682032c0630a420e62031cd5300ca018c02d888880c7354c032800f00b605bc033854f06d6018c1368267007a05bc10186bf06a20c3418581b500e60a4cb2581b7043604f40ce80a726060324177848303b2426a033c0650406147c106406580b6354c0d5804500ce01940b783e305be2d5407681dd0216002428881f300ea00f405e837d095e0d7a076c1dd0216580419f855905f102f601e834108160dbc1af84530a8215ba03ac06503ba00249ef843302de0f8c16f8b55008a016caec86950b4a01d2032c6d51aa6016c8d7820300c902e623a81f7072a0e0203ac06700e902261b7839506ed01d61ce8d5303de1564843803d06fa0ffc1bc40679aa6003c8e4800b00ce1b54661956b0c0601d4aec8433009e463203ac03d093d019e6a9800f2c8a1ae49fb81cf03ba019c180835680cf011463d81dc80b70224007919b239209d425380e705020474179877311e2346413d820300b5003e033816f00ea081417f800f13860d8410683ad16aa10dc2b693c70022025e01e848e80eb080c00780f30d3e270c1b28333067a0ce497780750cda197c11a85ff0c164bf2007c067001e025c0798010812f05bc1028067001e0eb49f6801080cf1b9c125952f0762233a007c2e31386025c07694a10dc21b541998339040602e432d8521267219e4033855d001d02e6043821d26d20ed438092730b66156a04bc2e3138605bc17f8cc1040a06ac05c809706723a647268f0d1fd6052c3e840b985fe33040b782050a4206ac0b781dd06d6138413682a3033a3a647868fc5063a2ec2057c0bd0706046a037d47d00de053a04cc04707b9022613a824b094d011e1d291cf07b600241c1834e806f5ae443f839a803301a40138561091200645148a2b0dee184c9038a23233a25c425085471a6e08ac118401980d2009c01b86530caa011c8ce84a101121a2400c800913f100662448019001227aa044c027091218bc0574047806e01a40138489008e0f741fc84431632514c18d83cf00120d3c34586850646456415d4047806e194401380690d0e1a24023800913de27e443089ea808f184c023925b1466) (ReplayFast.packedGroup 6 0xddc31e804306d209f41c683b106fa12bc35c87010d3e0c043078365285e45dc2db8133045e00ac1ad89df048e058402782c10f7e459c937834102625964025404f85c608ea021c00f239e0dba014c00f06de473c014805506d100a617683a503f214a4007836f10a64cdc0f08376801f102c1be86a906f2014431c9145001e0ddc01d804310fe1fc423b804f074a0eb4389848711321aec82e400f8e260de4028804f00ce0da41c183eb0052018c15783a51b32016c10182f70022003c15a81d503a2393202dc37900ce0da41c183eb021601441bc806706d20e0c1f58d9902561c4c014840b00be156402d4067809e45f41d240518e260e44028406386fa1aa431c914510fe1c7489d82e300bf18e41be86a9228a0e0c1f5830110fe020c1bd945b068202c409881a6809f0df41cb90c300720ddc027822f0492275c1ad404fa1860da4027805587060faa029c05d0589013e1be86390d520e5c8a2887b22ce430c1b4887d0ffe00e41bb803b00864cac1af870310fe20e4027874106b6219c2d785030905013e18086b30dae0d94256874506a5010e21f8443068242cc1af403b86fa0fdc1ff90ad06b500e61b4863906fa1aa41cb914510f61f348b3887f10721c740d58713055e0e0c05b8661076a0fac16382c306be0c0411782e301061c0c194917706f6327c162962706b500c61be849706b60de41af849f095e11e4653402b87fe18d408b4027a7924aea002c00500a61ab44dd91c9004e00449e3934b2792103c0158115006200e411b8b9514e64504097838d164500e612780cd26820232015c00500a6002c0154027800a014c013802b807a0df2013c00500a61ab44dd82e9007a107a002c02b004e015435689bb000a0ba4008803181d24fba002c6ad13761cbc02a802700560014018826f0c0617cc01c8115054900e604f93c9046d00c6013800500aa1ab44dd88a12792045401d809b057a010a015c0270062001402a80530d5a1cbc4dd9309239200ac027805f0072415c84083ff173e0e4c2aa806880bf18042948543093e1a4405882611272343c375404f809e00e6018803907fe00f41bc40398d5a26ec029805500564124002802700aa014c356872f137647240158039002204549e48f8d0ad641f2015d1c929c61044207802b00fe4f1c27f88a0809f427c013c6ad0e5e180c01391310d5a009cab58053001600c400280550e5e26ec8e48701009e19141808c5b06ca45dc264832d04463f7a027c511009e128424f805f071a414c1c385e280bf2cd41708b1a809f18042f980b10e6202fc49c85c9061601da013d1cf2392014c0f7800b00620154013804f00d20e34054404f8d5a01540188053001647240f780272d0e0e4c82483ff05b60e0c56440279636281c1ff8026806347240298031001600f41ad4031800a1ab44dd86910dd600c400888eb022a08da01dc2591c1100c601886ad0d221bac3dd800500aa26ec98491c90e02013c03382b3056e00ec02f404f82c60cfc0f284648077018c2718de51d96013ca45803b0046563a031ce47009e0f0494d405f8d5a26ec39791c90071013e0e980ca80873f947f1856b1ea500c602a80530d5a26ec8e494e30822103c9f3802b0de6573c9e388a0804f0e4c8244005800a014c8e48bf300160f84994838915c1001602a80530d5a1cbc31485f313764724389800508160ecc00583ff004e412401885af10ce20d441d913d22ce1fcc42780390022192432685e70c22123423f899f016e0af4347858d01323f74377804f2ad60cfc7c684091dea539ca3840398be60acc15b8fdd1c6e528c14c4031a11209542d8899e804f014c205800b0d5a1cbc2f989bb2392538c208840f27ce00ac10586f32b9e267c2d8870a800b014c35691c9000a4f9c0394005800a2e94004806e800b014c356806300be1cbc0028075004e5a1c0d586910dd61aac02a86010be61c0436083ff10ce4124840883b227a200c4278079095a19ec275804302a200e4840803109960934831851d101620243cf807b087241f423384510da62dfc12d961080f706ac13a811301ae033c0ff8f8c80f309d434886d109aa22d419a843502d23f7415982bd0022312471b40278d5a1a44375872f0c0226ec98487010aaa1704a9b80270792065c06640758d5a1eea02fc00500a61ab43978601261214440058ba507fe329c84484af05022f548ed85552ae603e2002c05500a61ab439791c90b5e017c1ff807320920014915800b0e021ab42d780730be61b840b891af00ea3f7419a826f0c0e164c7de858320c501d615982bd0022125471b40058b5e0012039d1af081d018e02a80530d5a1cbc31486031376472482d80630b5e017c1ff908529c610440f78e4b00561bcc15e95cf1fd1018e35590a727ce42141ff8ba50016184c031859b05664ca48a88689158501be1c48ac280c720d489e874d109e4b1c362864917462b0c171944280bf16bc5d2800b0b6209545d1405580a6015400586ad00be26ec39785f30c020eac8e48a7f14d6018c4338835105a0ffc41d87f3113a299c3148613227a213c323848100de098453e406f8d0e575ca1940638b5e16c412a8a7c80bf014c02a800b0d5a26ec8e4805f03ee018c0378073100201aa039c425070e2952037c0630d5a26ec02980550016472434f86eb0b5e01ac01e842480d7)) (q (ReplayFast.packedGroup 6 0x5acb3b80470d4218b40c2838b228a5114167887f0b5e2064b6282e300761504192869b2906517ca058264807718b40b59677008e1a841c5914510fe2064b6288810e9e124402682e9078e00ea026d12707a20062023d1cf077e0ff44e0898f0c5a11042a0861509224a7c068811f0fd22064947944b2d8a02742d782e30332517c10e80470272039416a9302805700f40b5832b050e44c494380190842040420c402782d6009c34086850655009e013816b009a00ac1ae85a1065501360138b0b005716ec2d7816b0056116c1c48ab28057061434d83092906502c1738186804f473c0b58abd07120dc2011c109107a082200dc6910162048c287882b01560fa43058177009608ca001c01b0d6605ac00d802b00461a44013804d05c6184400e80b100061e3414a8605009d000e3138051096e43a48ce8179000501460b5801b0d2200ac3088023004e0b8c026804f91321bac06385af007a18b400a84050692212c85d871a809b18442ba85250a46025418880c7007a0b4c94984050692108443f89c70831009e0588997027a0a1414491b9024e05740d381a902fa50ea011c691003a02c435680570046009c15187fb04da1bc2011c02300ae02b4356870102d61a44058862701e6059c02681a7105e19c40e381c92de9013605880f302ce1c0400e8627024e065c0bb82ab066209ac14a82f7099611a46a481ca8047015c05686ad0e0205ac348801d0162189c0d481a5022204f40bb82ab26f60cc414a80230c0a132c0ca83d508d24f240ef962c8057007401e831e803700740b5801b153e0e1418f401b803a023c015816b0b761844026801b042a161c3ee884f009e023c06382d31245013e0b580b10c4e4c941718015018d006e308808f0b76007401580b1009a085419885870fba213c00d8481257611a411f93a905c657d48b19611158d006e04785bb0c2208542c387dd109e0cc4075801b0c9a18a431882e3039a5904afa8a54809b16ec05882a32be630dc17182cc803b02c4313801d0f8e0fcc093822102b1012614190ad278a167c0608a432831011e99282a32d0a051a021cf971c823bfc79785ab1359009e31380b111ae489a00cc03d003100861d3928e80031874013855b08921114026800101421b3c01040198132012415d86a100a6006402791448033003c02383db00320a340214019882e011c1ed80190132012415d943115ee0c8a023c051003212d40248047069e08e40d788cf031d014e04c863900d1010e184887d101a026402482bb0d42111c9a9834f1876010a028c36d06261182024c019009250b41b68460809f02641c5839121b20f6a024c57907b500660238019001d010e06e83228077083c2b84039879a109c20f8879067500c6244847c804f0a2c013402b8d02028a014c03d0081008635f8020804f008cb3f40258aae0a4422e400f807a003a00ec7c7044204ec062400f805600741c58027074a00941af802906d2102c1a08caf07060fac00788170bda0aa41b7402b804e0e940148369081600941af802b06de00c41bb884306f100c61d7801c805700a41b4800f096a00ac1bb86bf07060fac05896410c8a4bb46cc812b024a1822015c01d0052009c38982af0769009e013889900520da41c183eb0356003c2708990804f00a41b4838307d6102c00787010d6e155cb158379010204c432f8307060a009c250848718e60c3c84c4027827a0134013401d803a00ac0148369001e0c3c1c1803107d634643b9401d80520da41d2838f00560c3c012835f00520da41d28175003a3caa018c02906d2003c1c8838d06de58ac1bb402b80520da400784b50a424bb402a4029a39e00ac8618173081600a41d2802506be0dbc1cb85ed102e31840b583408057430c01483a50e0a003c34f830300560dbc44c8397003a12d4333931480570c0c34f8235001d00a6149800e804b003c012823907d60e0c0154025801e0de42058029004a0e9401894270682121c1b7934905d60dda018c00f06d208e402a402b831a0da2014c40b06f2003c2a884bd005249c41a04029804a0e940fc800f0aa212f4227848509423e4c1588e3d016e0ddc07e926c804b59bc007c00f02e60df41bc802906de009434b835e804b00940c6800e8053473c012c379001e05cc1be8369004a00a41af844328e2204c40b888103f60dbc02a83b1001e0df4307822706b6277c4c282768053060c007402586d20e941c7837906fa003c0b9802906ee00ac1af8025095e110cad9932b06b6205435584c306de190c1d782830f5900ae014837706f200ec1b4800f0056158444c908708da56cc208402b801e57ac299860f00a900a61b483a506f20df401c836f18ba0d7c205805900d9003e205837d00520d7c007835b0d560de41ff90b30682121c2ed87ef0fe21ffc406882702b6014a007c02906be00ac1878741001d00ae014805d06bd003e1f5800f06de4cdc1c18368805314a4007836f00520ec40158005239200c2015c02900560c3c294800f06de0ec4021849f278a06fc2e88241027e03040244043809e003c1b795eb061e0ec402881e500850146007836f0c8609141d8870103d605040bd404f801e0dbcaf58529061e0ec40e781bf093e010e02186db03d9010e007836f0c86091435c870102f6041c25d955c805700a40218369061e0154007836f06f2) (q (ReplayFast.packedGroup 6 0x17a40c88014800300240028001018e00f4002801902d6005c8e79287112a04041b94005807a0084004803d000a0f941c1803d00a60016002803d004a450c1c08025000a001c02580110075001e0058025000e002401e801b2286042400e8633062e06b443f861100a1002e012803d002e10fc009804b0016009400b843f0026012c01580170c2a001c89383b9004500ae0128017087e004c0258005113200f41d6804e804b12240028899000e002401e81ab0dfa0e0c1aa8003068e0e4400b84a10aee1a9c319808b009e185421f803710fe010c017822a800b002401e91cf18aa0014221829e800f001c01e8021801210641c18020800f001c2218009007a10f462983490706450c1fa4021a2861072005d1270041001e012800b000a004c0038899007a113c8928559005a022c01590a5035605241008fa527b21274087402d8dfe00ae1d68048800f128401e802b11320a0c00380390116013c0218558804b0514005401ba24e1012005c03d00260024210838300950016005875b0016004c012803d239e0014429802c8017004c012800b007a473c002830f015a006c0168035008d00b61d183ab083e1094244806b03fa16bc8af8320803700f48e7800500260094005830f015a1c0400481ab0c7e4564ad9802d07560cc412186270162006c9e393c90126035c01f401380260094009804d0023010417482af001200f444c801126964f2402c805d109600c414990bb0702461420e4059801a0164202835d0819017601e88890b5e1734aea82930c220c5a02cc899001a469420e96e3017501561ac835d24760034206404d801200f41c1838d06aa017420c4041acde002401e8293009a01541c08109008201c400b801d062d013615780b905d218c413e8059009a462202cc37306fe008405a83df003a0364308842c8027002401e801300be0164030838d08a6122c026c383009a106202fc013007a473c0028063007a473c02f800480c7107420380bb02121224355821901ea097202fc00900bd004e009805906da0024014801300b2002401e836d093201340fd806187060d5202ed185009b21fc40c86930706013202cc03d2286107401d8055807a014e8a180ba80770ba4157803d09122264008914327920e04203808b02fe156430a9125002d004e35e82e90c62002401e8701239e001462a800b0c7e0ec4b2382770d2245640568253045e091c009841d01760fd418b84890aea1844b1880a5109609e43f584770c4e0fdc13f826880270ba400987c30ea21fcc42b8383083200ec1f2404d8006005a025d14303ed010e0c1852903d2079c0ea8042808f58ac00586430e020914b2380a1009609cc18740398716572a018c145052602e2010c0050012031a002c00100aa005c01584a100c2155402c800500120e0c1f24005802e015401584a1009a01842aa80530d72185401080050072109c031803100ba011c40a4021802e015401584a100c2155402c80530c2a0082031c41f24de109a02ec41f129a1092010c38d00b9001600b80550056128402680610aaa06ac0108853061e005c8cc82e3000900861578615109a212c8b387e70fd6227407183f7215a018c01083f080c749bc2ed83ee80c30ec485595eb13be18a403083b30752315420e83a304fa1bf430a8053091e04b2030c9df00c2018c203810918aa25341fa4063887e277c30a8063083e0e842bb8cac80c7277c69b904f00c6109462a894d084d018e37e843f0c2a09f436385f10fe6038a030c43f0c2a02ec62183ab07c21bf413e857707fe18dcb0290c10fe6212c41a847b23320ad4572405d995a34fc68987271a6d016605d804105590156012800080a710fc22083668083100c20083f50a8204da002c4a10056091401883b1000a1c04141932305b2010406182170096084200bc017007a0dc400791cf001202ba00bc03d002d013e250802b20a5005e00b80af009e0c240298019072e0eec0fc839f11021e6486f8173038202dc1a2405380a6450c0a14053802e0e0c195404fa50e0cea013c579004d01060e981d505b900c6391872b000900ae0308462803f158c82e40018002005e004800e8003003c00f800100320c3c015885306da00f40208017009d00ae1c1838507c9007e00c8001001e473c187803d01761074429801703ed000601e8000802f081c2f385e50bd20ba405b96192da200c2000c02b001e473c02a95eb003e005c0008142803f006402a95eb003e014c00095ea80ab473c00c845700b201541c1815e80ab473c02c805d0012015202ed1cf00b201741d5819f00120cec02fc383000501768e7837503f2016e004845e80b302ec1fa841d03ee1224174820725e617a43fa875125f5007e2ad87010c1e007c276877526510006380864310a60ebc000405780060caa029c0550706014a02ac3830691014e195819f07c9014634581c2809f0e0c210404da39e00240204047891218bc3f8881908ee4ad4b6a403b891218bc07f864d0bce16bcafc8476805b1ad4129402b80b20c42013c135001b003c0158389239e05acb3b800d04c60dc48e783df085e0d8c214836d250e04dc44a400d82d659dc023802702d600acb3b80470d4218b430a803b21b20e2c8a2887d101a4d4c35081850b5e16ec4cf869b2906502c1f6802d08c6029c00682e328bd00ee86c84910c2a) (ReplayFast.packedGroup 4 0x3c01e80010016002400180870691000e1c180010016002404383f48003003400b8001000a006431695c511061f4c005800700120e5c389889900b607e4008800307060152008c2d7079606f4008400d8002001400c800b00b61504048400b804e001e0048005003200041cb800b000e0c24943967502d6437c00b8173001a04041b3862d231221ec8b386b3088214c425686910cb5003620f8033084d001e004800b000e16bc000862d000a00641cb8087231221fc40c87131132117c00681f928960ed414b801700265902003c00b0012000438980050032021c00380110506226422f800d03f20a5c009918d0e1e0112009c2cb26ee11c40dc810c8023019421040078012021c00080050032001c202834b06923174014400785d218b400c83972312220c3e9887d0ffe21fc40c87f10e3a0e0c200840707ea1aa4257818b000e00a2006c005003200041cb87131132007a005c009000200340028019072e18b4043918910fa203400580110b5e317c202834b069205d40198056802300040048713001a0c3c0028019072e021c00893c5076a007a008c001000a00641cb8009001a002c3168087231221f4406801106960d241a38957005100461c1835d03e9002e04783830819001e22192fb01c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33062 : (runProg 6 (evenMask 217) (s33062,get4 s33062 0) p33062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h47 h64 h78 h86 h91 h96 h103 h106 h110 h112 h120
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33062 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3721,Z7660,(R u1 Z8 1)⟩,⟨(R u78 Z785 78),Z4971,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1787,(R Z5853 u120 120),Z1787,Z1787⟩,⟨(R u117 Z2744 117),Z6941,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3885,(R Z7826 u64 64),(R u68 Z174 68)⟩,⟨(R Z1044 u22 22),(R (R Z5294 u112 112) u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2030,Z6146,Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z7139,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4388,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5416,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2233,(R Z6492 u64 64),Z2233,Z2233⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7284 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4652 u112 112),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1499,(R Z5691 u112 112),Z1499,Z1499⟩,⟨Z2560,Z6786,Z2560,Z2560⟩,⟨Z3420,(R Z7464 u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,(R (R Z7686 u47 47) u64 64),(R u65 Z28 65)⟩,⟨(R u86 Z897 86),(R Z5010 u103 103),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1834 4),(R Z5871 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6989 u47 47),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4094 u112 112),(R (R Z7847 u47 47) u64 64),(R Z250 u14 14)⟩,⟨(R u86 Z1121 86),Z5335,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z6218 u110 110),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z3000 57),Z7179,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4472 u103 103),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1322,Z5551,Z1322,Z1322⟩,⟨(R u106 Z2271 106),(R Z6614 u110 110),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3244,Z7337,Z3244,Z3244⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4676,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u91 Z1590 91),(R Z5730 u103 103),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2658,Z6831,Z2658,Z2658⟩,⟨Z3472,(R Z7484 u110 110),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3801,(R Z7728 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨Z950,Z5046,Z950,Z950⟩,⟨(R u53 Z1879 53),(R Z6014 u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2845 117),(R Z7026 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z315,Z4208,Z315,Z315⟩,⟨Z1151,(R Z5365 u103 103),Z1151,Z1151⟩,⟨(R u121 Z2125 121),Z6318,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3052,(R Z7201 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z531 91),(R Z4520 u103 103),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1377 91),(R Z5569 u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2350,(R Z6670 u64 64),Z2350,Z2350⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7405,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z729 u47 47),(R Z4712 u120 120),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u32 Z1614 32),Z5794,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2680,Z6876,Z2680,Z2680⟩,⟨Z3540,(R Z7556 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3860,Z7801,(R u4 Z157 4)⟩,⟨(R u4 Z990 4),Z5234,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1951,Z6078,Z1951,Z1951⟩,⟨(R u57 Z2928 57),Z7076,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4282,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1181,(R Z5398 u112 112),Z1181,Z1181⟩,⟨Z2189,Z6402,Z2189,Z2189⟩,⟨Z3094,Z7246,Z3094,Z3094⟩⟩,⟨⟨(R u68 Z577 68),Z4604,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1422 91),(R Z5657 u103 103),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2452 u103 103) u112 112),Z6719,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3372,(R Z7431 u47 47),Z3372,Z3372⟩⟩,⟨⟨Z747,(R Z4930 u112 112),Z747,Z747⟩,⟨(R Z1736 u42 42),Z5830,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2717 u120 120),(R Z6913 u110 110),(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3647,Z7621,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3727,(R Z7666 u64 64),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z4977,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u103 103),(R Z5857 u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2749 117),(R Z6945 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3954,(R Z7832 u64 64),(R u1 Z186 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5303 u120 120),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2038,Z6164,Z2038,Z2038⟩,⟨(R u57 Z2953 57),(R Z7157 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4396 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5525 u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2238,Z6510,Z2238,Z2238⟩,⟨(R Z3179 u64 64),(R Z7288 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4657 u112 112) u120 120),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5698 u120 120),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2601,Z6791,Z2601,Z2601⟩,⟨Z3427,(R Z7471 u47 47),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R Z7704 u64 64),(R u65 Z32 65)⟩,⟨Z905,Z5027,Z905,Z905⟩,⟨(R u68 Z1848 68),Z5962,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2806,(R Z7005 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z263 78),Z4104,(R (R Z7852 u47 47) u64 64),(R u78 Z263 78)⟩,⟨(R (R u86 Z1126 86) u94 94),Z5339,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z6246,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z3011 57),Z7188,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4488 u112 112),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1336 u94 94),(R Z5555 u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2295,Z6630,Z2295,Z2295⟩,⟨Z3256,(R Z7367 u47 47),Z3256,Z3256⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4686,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1594,(R (R Z5737 u103 103) u112 112),Z1594,Z1594⟩,⟨Z2662,Z6837,Z2662,Z2662⟩,⟨Z3491,Z7501,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3823,(R Z7781 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z961 91),(R Z5052 u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1907 117),Z6030,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2881 u64 64),(R (R Z7031 u47 47) u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4228 u112 112),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1158,(R (R Z5369 u103 103) u120 120),Z1158,Z1158⟩,⟨(R u106 Z2166 106),(R Z6334 u110 110),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3075 u64 64),(R Z7223 u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z546,(R Z4530 u103 103),Z546,Z546⟩,⟨(R u91 Z1384 91),Z5574,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z6686 u64 64),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3323,Z7412,Z3323,Z3323⟩⟩,⟨⟨Z735,(R Z4720 u120 120),Z735,Z735⟩,⟨(R u32 Z1623 32),(R Z5807 u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2691,(R Z6883 u64 64),Z2691,Z2691⟩,⟨Z3585,Z7567,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3868,(R Z7807 u64 64),(R u68 Z162 68)⟩,⟨(R u68 Z1006 68),Z5256,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1972 u110 110),Z6094,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2933 121),Z7089,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4288 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1191 32),(R Z5402 u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2212 u47 47),Z6426,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3098,(R Z7262 u47 47),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z586 68),Z4618,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1430 91),(R Z5662 u103 103),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2469,Z6740,Z2469,Z2469⟩,⟨Z3380,Z7436,Z3380,Z3380⟩⟩,⟨⟨Z751,Z4938,Z751,Z751⟩,⟨(R u106 Z1743 106),Z5837,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2725 53),Z6923,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3675,(R (R Z7629 u64 64) u110 110),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z7672 u64 64),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z4995 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u103 103),Z5862,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2754 53),Z6964,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4068,(R (R Z7837 u47 47) u110 110),(R u65 Z212 65)⟩,⟨(R u117 Z1067 117),Z5311,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2044,Z6174,Z2044,Z2044⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7165,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4404,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5530,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z6570,Z2242,Z2242⟩,⟨(R (R Z3209 u94 94) u110 110),Z7293,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z639,(R Z4664 u112 112),Z639,Z639⟩,⟨(R u32 Z1557 32),Z5705,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2610,Z6804,Z2610,Z2610⟩,⟨Z3443,(R Z7475 u110 110),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3780,Z7710,(R u4 (R u1 Z37 1) 4)⟩,⟨Z924,Z5034,Z924,Z924⟩,⟨(R u68 Z1857 68),Z5978,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2810 53),(R Z7015 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4112,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1132,(R Z5356 u112 112),Z1132,Z1132⟩,⟨(R u57 Z2100 57),Z6270,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3028 121),Z7193,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4496,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R Z1340 u94 94),Z5560,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2321 u47 47),(R Z6650 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3260,(R (R Z7394 u64 64) u110 110),Z3260,Z3260⟩⟩,⟨⟨Z708,Z4692,Z708,Z708⟩,⟨(R u91 Z1598 91),(R Z5744 u103 103),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2667,(R Z6862 u64 64),Z2667,Z2667⟩,⟨Z3500,Z7516,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3829,Z7785,(R u4 Z144 4)⟩,⟨(R u4 Z976 4),(R Z5197 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1935,Z6046,Z1935,Z1935⟩,⟨(R u57 Z2914 57),Z7038,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4244,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1164,Z5387,Z1164,Z1164⟩,⟨(R u106 Z2178 106),Z6350,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3086,Z7232,Z3086,Z3086⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4538 u103 103) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1390 91),Z5579,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2439,(R (R Z6700 u64 64) u110 110),Z2439,Z2439⟩,⟨Z3339,Z7421,Z3339,Z3339⟩⟩,⟨⟨Z739,Z4729,Z739,Z739⟩,⟨(R u65 Z1689 65),Z5815,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2700,(R Z6900 u64 64),Z2700,Z2700⟩,⟨Z3613,Z7582,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3876,(R (R Z7816 u47 47) u64 64),(R u68 Z166 68)⟩,⟨(R u68 Z1013 68),(R Z5266 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1976 u110 110),Z6110,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2938 121),Z7112,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4303,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1205 u22 22),(R Z5408 u120 120),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2220,(R Z6446 u64 64),Z2220,Z2220⟩,⟨Z3102,Z7272,Z3102,Z3102⟩⟩,⟨⟨(R u68 Z592 68),Z4632,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u30 Z1450 30),Z5682,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6752,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3386,(R Z7443 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z757,(R Z4945 u112 112),Z757,Z757⟩,⟨(R u106 Z1752 106),(R Z5842 u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2736 53),Z6932,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3684,Z7635,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3743,(R Z7677 u64 64),(R u65 Z24 65)⟩,⟨(R Z885 u22 22),(R (R Z5005 u103 103) u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1827 4),Z5866,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2759 53),(R Z6979 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4086,(R (R Z7841 u47 47) u64 64),(R u65 Z219 65)⟩,⟨(R u86 Z1108 86),Z5331,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2052,Z6190,Z2052,Z2052⟩,⟨(R u121 Z2979 121),(R (R Z7171 u47 47) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4413,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u30 Z1300 30),(R Z5537 u103 103),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2264 u42 42),(R Z6600 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7304 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4668 u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1567,(R Z5722 u103 103),Z1567,Z1567⟩,⟨Z2634,Z6823,Z2634,Z2634⟩,⟨Z3465,(R Z7480 u47 47),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3789,(R Z7720 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z941 u27 27),(R Z5040 u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1863 68),Z5998,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2820 53),Z7022,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z302,Z4116,Z302,Z302⟩,⟨Z1141,Z5360,Z1141,Z1141⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6298,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7197,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z514 u27 27),Z4506,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1372 91),Z5564,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2344 u110 110),(R Z6662 u47 47),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R Z3311 u112 112) u120 120),Z7399,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z716,Z4704,Z716,Z716⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z5748 u103 103) u120 120),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2674,(R Z6871 u47 47),Z2674,Z2674⟩,⟨Z3506,(R Z7538 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3835,(R (R Z7791 u47 47) u110 110),(R u4 Z153 4)⟩,⟨(R u4 Z984 4),Z5206,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1942,Z6066,Z1942,Z1942⟩,⟨(R u57 Z2920 57),Z7068,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4260,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1177,Z5394,Z1177,Z1177⟩,⟨(R (R u106 Z2185 106) u110 110),Z6378,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z3090,Z7240,Z3090,Z3090⟩⟩,⟨⟨(R u4 Z563 4),(R Z4548 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1394,(R Z5583 u120 120),Z1394,Z1394⟩,⟨(R (R Z2448 u103 103) u112 112),(R (R Z6708 u47 47) u64 64),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3353,Z7426,Z3353,Z3353⟩⟩,⟨⟨Z743,Z4923,Z743,Z743⟩,⟨Z1706,(R Z5822 u112 112),Z1706,Z1706⟩,⟨(R Z2713 u120 120),Z6908,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3637,Z7599,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3881,(R Z7820 u47 47),(R u68 Z170 68)⟩,⟨Z1023,(R Z5288 u120 120),Z1023,Z1023⟩,⟨(R Z1999 u47 47),Z6126,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u121 Z2943 121),Z7122,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z384,Z4376,Z384,Z384⟩,⟨Z1235,(R Z5412 u120 120),Z1235,Z1235⟩,⟨Z2226,Z6470,Z2226,Z2226⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7279 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4646,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1495 u94 94),Z5686,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6779,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3413,(R Z7457 u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u32 Z768 32),Z4951,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1770,(R (R Z5848 u112 112) u120 120),Z1770,Z1770⟩,⟨(R u117 Z2740 117),Z6937,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3690,Z7641,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3722,Z7661,(R u1 Z9 1)⟩,⟨(R u78 Z786 78),(R Z4972 u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1788,Z5854,Z1788,Z1788⟩,⟨(R u117 Z2745 117),(R Z6942 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z175,Z3886,(R (R Z7827 u47 47) u110 110),Z175⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5296 u112 112),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2031,(R Z6154 u110 110),Z2031,Z2031⟩,⟨(R u57 Z2948 57),Z7143,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4392,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),Z5417,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2235,Z6498,Z2235,Z2235⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7285,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4654 u112 112),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5692 u112 112),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2576,Z6787,Z2576,Z2576⟩,⟨Z3422,Z7466,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R Z7687 u64 64),(R u65 Z29 65)⟩,⟨Z899,Z5021,Z899,Z899⟩,⟨(R u4 Z1836 4),Z5872,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2787 117),Z6990,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R Z4096 u112 112),(R Z7848 u64 64),(R (R Z253 u14 14) u22 22)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z5336 u120 120),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6226,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z3001 57),Z7182,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4480,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1328,(R Z5552 u112 112),Z1328,Z1328⟩,⟨(R u106 Z2282 106),(R Z6618 u47 47),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3245,(R Z7342 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R Z4679 u120 120),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u91 Z1591 91),(R (R Z5732 u103 103) u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2659,Z6832,Z2659,Z2659⟩,⟨Z3475,(R (R Z7485 u64 64) u110 110),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3803,(R Z7730 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u91 Z952 91),(R Z5047 u120 120),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u53 Z1885 53),(R Z6018 u47 47),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2847 117),(R Z7027 u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z321,(R Z4212 u103 103),Z321,Z321⟩,⟨Z1153,(R (R Z5366 u103 103) u112 112),Z1153,Z1153⟩,⟨(R u121 Z2126 121),Z6322,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3072,Z7204,Z3072,Z3072⟩⟩,⟨⟨(R u91 Z535 91),(R Z4524 u103 103),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1378 91),(R Z5570 u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2351,(R Z6671 u64 64),Z2351,Z2351⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7407 u110 110),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z732,(R Z4714 u120 120),Z732,Z732⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5797 u112 112),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2683,(R (R Z6878 u47 47) u110 110),Z2683,Z2683⟩,⟨Z3542,(R Z7562 u110 110),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3861,(R Z7802 u64 64),(R u4 Z158 4)⟩,⟨(R u68 Z999 68),(R Z5247 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1962,Z6082,Z1962,Z1962⟩,⟨(R u57 Z2929 57),Z7080,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4284,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1182,(R (R Z5399 u112 112) u120 120),Z1182,Z1182⟩,⟨Z2198,Z6414,Z2198,Z2198⟩,⟨Z3095,(R Z7247 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u68 Z580 68),(R Z4608 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1423 91),(R (R Z5659 u103 103) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2453 u103 103),Z6725,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3373,Z7432,Z3373,Z3373⟩⟩,⟨⟨Z748,Z4932,Z748,Z748⟩,⟨(R Z1738 u42 42),(R Z5832 u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2718 u120 120),(R Z6914 u47 47),(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3651,(R Z7622 u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,Z7667,(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z4978,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1814 u103 103),(R Z5858 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2750 117),Z6948,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z187 1),(R Z3958 u120 120),(R Z7833 u110 110),(R u1 Z187 1)⟩,⟨(R u117 Z1062 117),Z5305,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2039,(R Z6166 u64 64),Z2039,Z2039⟩,⟨(R u57 Z2955 57),Z7158,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4398,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5527,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2239,(R Z6518 u110 110),Z2239,Z2239⟩,⟨(R Z3205 u110 110),(R (R Z7289 u64 64) u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4659 u112 112) u120 120),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1553,Z5700,Z1553,Z1553⟩,⟨Z2602,(R Z6792 u64 64),Z2602,Z2602⟩,⟨Z3428,Z7472,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,Z7705,(R u65 Z33 65)⟩,⟨(R u86 Z908 86),Z5028,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1851 68),Z5966,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2807 53),(R Z7006 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4106 u120 120),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5352 u103 103),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6250,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z3013 57),Z7189,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4490,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1337 u94 94),Z5556,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2316 u47 47),(R Z6638 u110 110),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3257,(R Z7369 u64 64),Z3257,Z3257⟩⟩,⟨⟨Z705,Z4688,Z705,Z705⟩,⟨Z1595,(R Z5740 u103 103),Z1595,Z1595⟩,⟨Z2663,(R Z6838 u64 64),Z2663,Z2663⟩,⟨Z3493,Z7510,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3826,Z7782,(R u68 (R u65 Z116 65) 68)⟩,⟨Z966,Z5054,Z966,Z966⟩,⟨(R u117 Z1914 117),Z6034,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2883 u64 64),(R (R Z7033 u64 64) u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z332 u103 103),Z4236,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1160,(R Z5370 u103 103),Z1160,Z1160⟩,⟨(R u106 Z2171 106),(R Z6338 u47 47),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3083,(R Z7226 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u4 Z548 4),(R Z4532 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1387 91),Z5575,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2372 u14 14),(R (R Z6690 u47 47) u110 110),(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨Z3325,Z7416,Z3325,Z3325⟩⟩,⟨⟨Z736,Z4724,Z736,Z736⟩,⟨(R (R u32 Z1631 32) u64 64),Z5809,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2692,Z6886,Z2692,Z2692⟩,⟨Z3586,Z7576,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3873,(R Z7811 u64 64),(R u68 Z163 68)⟩,⟨(R u68 Z1008 68),(R (R Z5261 u103 103) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1973,(R Z6098 u64 64),Z1973,Z1973⟩,⟨(R u121 Z2934 121),Z7093,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4291,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1192,Z5403,Z1192,Z1192⟩,⟨(R Z2215 u47 47),(R Z6434 u110 110),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3099,(R Z7264 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u68 Z587 68),Z4620,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1446 u96 96),(R Z5673 u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2472,Z6742,Z2472,Z2472⟩,⟨Z3382,Z7438,Z3382,Z3382⟩⟩,⟨⟨Z752,Z4940,Z752,Z752⟩,⟨Z1744,(R Z5838 u112 112),Z1744,Z1744⟩,⟨(R u53 Z2728 53),Z6926,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3680,(R (R Z7631 u47 47) u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R Z7674 u110 110),(R u65 Z20 65)⟩,⟨Z859,Z4996,Z859,Z859⟩,⟨Z1818,(R Z5863 u120 120),Z1818,Z1818⟩,⟨(R u53 Z2755 53),Z6965,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4076,(R Z7838 u110 110),(R u65 Z213 65)⟩,⟨(R u117 Z1069 117),Z5312,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2046,Z6178,Z2046,Z2046⟩,⟨(R u121 Z2976 121),(R Z7168 u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4406 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,(R Z5533 u103 103),Z1288,Z1288⟩,⟨Z2247,Z6577,Z2247,Z2247⟩,⟨Z3211,Z7296,Z3211,Z3211⟩⟩,⟨⟨Z641,(R Z4665 u112 112),Z641,Z641⟩,⟨(R u32 Z1561 32),Z5707,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2611,Z6818,Z2611,Z2611⟩,⟨Z3445,(R Z7476 u47 47),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3784,Z7712,(R u4 (R u1 Z38 1) 4)⟩,⟨Z930,Z5035,Z930,Z930⟩,⟨(R u68 Z1859 68),Z5982,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2817 53),Z7016,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z281,Z4113,Z281,Z281⟩,⟨Z1134,Z5357,Z1134,Z1134⟩,⟨(R u57 Z2102 57),(R Z6278 u110 110),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7194,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z493,(R Z4500 u120 120),Z493,Z493⟩,⟨(R u91 Z1368 91),Z5561,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2334,Z6654,Z2334,Z2334⟩,⟨Z3261,(R (R Z7396 u47 47) u64 64),Z3261,Z3261⟩⟩,⟨⟨Z710,(R Z4695 u120 120),Z710,Z710⟩,⟨Z1599,(R Z5745 u103 103),Z1599,Z1599⟩,⟨Z2668,(R Z6868 u64 64),Z2668,Z2668⟩,⟨Z3501,(R Z7518 u110 110),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3830,(R Z7786 u64 64),(R u4 Z145 4)⟩,⟨(R u4 Z978 4),Z5200,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,Z6050,Z1937,Z1937⟩,⟨(R u57 Z2915 57),Z7042,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4248,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1165,Z5388,Z1165,Z1165⟩,⟨(R u106 Z2182 106),Z6358,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3087,(R Z7235 u47 47),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4540 u103 103) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1391 91),Z5580,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2440,(R Z6702 u47 47),Z2440,Z2440⟩,⟨Z3341,(R Z7422 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z740,Z4730,Z740,Z740⟩,⟨(R u65 Z1692 65),(R Z5817 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2701,Z6901,Z2701,Z2701⟩,⟨Z3619,(R Z7584 u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3877,(R Z7817 u64 64),(R u68 Z167 68)⟩,⟨(R u68 Z1015 68),(R Z5278 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1984,Z6114,Z1984,Z1984⟩,⟨(R u121 Z2939 121),(R Z7115 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4304,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u86 Z1209 86),Z5409,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2221,Z6450,Z2221,Z2221⟩,⟨Z3103,(R Z7275 u47 47),Z3103,Z3103⟩⟩,⟨⟨Z599,(R Z4636 u120 120),Z599,Z599⟩,⟨(R u30 Z1455 30),(R Z5683 u120 120),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6753,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3388,Z7454,Z3388,Z3388⟩⟩,⟨⟨Z758,Z4946,Z758,Z758⟩,⟨(R u106 Z1755 106),(R (R Z5843 u112 112) u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2737 117),Z6933,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3686,Z7637,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3745,(R Z7681 u64 64),(R u65 Z25 65)⟩,⟨(R Z887 u22 22),(R Z5007 u103 103),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1828 4),Z5867,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2761 53),(R Z6981 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z225,Z4088,(R Z7842 u64 64),Z225⟩,⟨(R u86 Z1114 86),Z5332,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2053,Z6202,Z2053,Z2053⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7172 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4415,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1302,(R (R Z5538 u103 103) u120 120),Z1302,Z1302⟩,⟨(R Z2266 u42 42),Z6602,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7306 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4670 u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1568,(R Z5723 u103 103),Z1568,Z1568⟩,⟨Z2635,(R Z6825 u110 110),Z2635,Z2635⟩,⟨Z3469,Z7481,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3791,Z7721,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z942 u27 27),Z5042,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1864 68),Z6002,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2821 53),(R Z7023 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z303,Z4118,Z303,Z303⟩,⟨Z1143,Z5361,Z1143,Z1143⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6302,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z3039 121),(R Z7198 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z515,Z4508,Z515,Z515⟩,⟨(R u91 Z1373 91),Z5565,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2345 u110 110),Z6666,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7400,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z717,Z4706,Z717,Z717⟩,⟨(R u32 (R u30 Z1609 30) 32),(R (R Z5749 u103 103) u120 120),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2677,Z6872,Z2677,Z2677⟩,⟨Z3521,Z7544,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3837,(R (R Z7793 u64 64) u110 110),(R u4 Z154 4)⟩,⟨(R u4 Z986 4),Z5230,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1945,Z6070,Z1945,Z1945⟩,⟨(R u57 Z2921 57),Z7070,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4268,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1178,Z5395,Z1178,Z1178⟩,⟨(R u106 Z2186 106),(R Z6386 u110 110),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3091,Z7242,Z3091,Z3091⟩⟩,⟨⟨(R u4 Z564 4),(R Z4552 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1406 32),Z5584,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z6710 u64 64),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3355,Z7427,Z3355,Z3355⟩⟩,⟨⟨Z744,Z4925,Z744,Z744⟩,⟨Z1712,Z5823,Z1712,Z1712⟩,⟨(R Z2714 u120 120),Z6909,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3639,(R Z7604 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3882,Z7821,(R u68 Z171 68)⟩,⟨(R u53 Z1036 53),Z5290,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2000,Z6134,Z2000,Z2000⟩,⟨(R u121 Z2944 121),(R Z7124 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z387,(R Z4378 u103 103),Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z5413 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2228,(R Z6478 u110 110),Z2228,Z2228⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7280 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4648,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1496 u94 94),(R Z5687 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6781,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3415,(R Z7460 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u32 Z777 32),Z4967,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1776,(R (R Z5849 u112 112) u120 120),Z1776,Z1776⟩,⟨(R u117 Z2741 117),Z6938,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3691,(R Z7642 u64 64),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3725,(R Z7663 u110 110),(R u1 Z11 1)⟩,⟨(R (R Z809 u96 96) u112 112),Z4974,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1789,Z5855,Z1789,Z1789⟩,⟨(R u117 Z2747 117),(R Z6943 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3910,(R (R Z7829 u64 64) u110 110),(R u1 Z176 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5299 u120 120),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2032,(R Z6158 u47 47),Z2032,Z2032⟩,⟨(R u57 Z2950 57),(R Z7144 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4393 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R Z5521 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2236,Z6502,Z2236,Z2236⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7286 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4655 u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5693,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2581,Z6788,Z2581,Z2581⟩,⟨Z3424,Z7468,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,Z7699,(R u65 Z30 65)⟩,⟨(R u86 Z901 86),Z5023,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1837 4),Z5954,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6991 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4098,(R (R (R Z7850 u47 47) u64 64) u110 110),(R (R Z254 u14 14) u22 22)⟩,⟨(R (R u86 Z1124 86) u94 94),Z5337,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6232 u64 64),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z3002 57),(R Z7185 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4484,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1329,Z5553,Z1329,Z1329⟩,⟨(R u106 Z2284 106),Z6622,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3246,Z7347,Z3246,Z3246⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4682,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u91 Z1592 91),(R (R (R Z5734 u103 103) u112 112) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2660,Z6833,Z2660,Z2660⟩,⟨Z3488,(R (R Z7487 u47 47) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3806,(R (R Z7731 u47 47) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u91 Z954 91),Z5048,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1903 117),Z6022,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2878,(R Z7028 u47 47),Z2878,Z2878⟩⟩,⟨⟨Z328,Z4220,Z328,Z328⟩,⟨Z1154,(R Z5367 u103 103),Z1154,Z1154⟩,⟨(R u121 Z2128 121),Z6326,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3073 u64 64),Z7213,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4526 u103 103) u112 112),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1379 91),Z5572,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2356,(R Z6672 u64 64),Z2356,Z2356⟩,⟨Z3317,Z7409,Z3317,Z3317⟩⟩,⟨⟨Z733,(R Z4716 u120 120),Z733,Z733⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z5800 u112 112),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2684,(R (R Z6880 u64 64) u110 110),Z2684,Z2684⟩,⟨Z3543,(R (R Z7565 u47 47) u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3863,(R Z7805 u47 47),(R u68 Z160 68)⟩,⟨(R u68 Z1002 68),Z5250,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1963,(R Z6086 u110 110),Z1963,Z1963⟩,⟨(R u121 Z2930 121),(R Z7081 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4285 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1187 32),(R Z5400 u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2204,Z6418,Z2204,Z2204⟩,⟨Z3096,Z7259,Z3096,Z3096⟩⟩,⟨⟨(R u68 Z581 68),Z4614,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1424 91),(R Z5660 u103 103),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2465,(R Z6730 u64 64),Z2465,Z2465⟩,⟨Z3375,(R Z7433 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z749,Z4935,Z749,Z749⟩,⟨(R u106 Z1740 106),(R Z5833 u120 120),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2721 53),(R Z6916 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3671,(R Z7626 u64 64),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3732,(R Z7670 u47 47),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z4991 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,Z5860,Z1815,Z1815⟩,⟨(R u117 Z2751 117),Z6957,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4056,(R Z7834 u47 47),(R u65 Z202 65)⟩,⟨(R u117 Z1064 117),(R Z5308 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2040,(R Z6168 u64 64),Z2040,Z2040⟩,⟨(R u121 Z2973 121),Z7161,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4400,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5528 u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2240,Z6526,Z2240,Z2240⟩,⟨(R Z3206 u94 94),(R (R Z7291 u47 47) u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4660 u112 112) u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1555 32),(R Z5703 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2607,Z6795,Z2607,Z2607⟩,⟨Z3430,(R Z7473 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,Z7706,(R u65 Z34 65)⟩,⟨Z914,(R Z5029 u112 112),Z914,Z914⟩,⟨(R u68 Z1853 68),Z5970,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2808 53),(R Z7008 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4108 u120 120),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R (R u86 Z1128 86) u94 94),Z5354,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2083,Z6262,Z2083,Z2083⟩,⟨(R u121 Z3026 121),Z7190,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4492,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1338,Z5557,Z1338,Z1338⟩,⟨(R Z2318 u47 47),(R Z6642 u47 47),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3258,(R Z7385 u47 47),Z3258,Z3258⟩⟩,⟨⟨Z706,Z4690,Z706,Z706⟩,⟨(R u91 Z1596 91),(R Z5741 u103 103),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2665,(R Z6855 u64 64),Z2665,Z2665⟩,⟨Z3495,(R Z7511 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3827,(R Z7783 u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨Z970,Z5056,Z970,Z970⟩,⟨(R u117 Z1917 117),Z6038,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2884 u64 64),(R (R Z7035 u47 47) u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4240 u120 120),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1161,(R Z5371 u103 103),Z1161,Z1161⟩,⟨(R u106 Z2176 106),Z6342,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3084,Z7227,Z3084,Z3084⟩⟩,⟨⟨(R u4 Z551 4),(R Z4534 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1388 91),(R Z5577 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2373 u14 14) u42 42),(R Z6694 u110 110),(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨Z3331,Z7417,Z3331,Z3331⟩⟩,⟨⟨Z737,Z4726,Z737,Z737⟩,⟨Z1659,(R Z5812 u120 120),Z1659,Z1659⟩,⟨Z2694,Z6890,Z2694,Z2694⟩,⟨Z3591,(R Z7577 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3874,(R (R Z7812 u47 47) u110 110),(R u68 Z164 68)⟩,⟨(R u68 Z1010 68),(R Z5263 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1974 u110 110),(R Z6100 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2936 121),Z7107,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4296,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1200 32),Z5406,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2216,(R Z6438 u47 47),Z2216,Z2216⟩,⟨Z3100,Z7266,Z3100,Z3100⟩⟩,⟨⟨(R u68 Z589 68),(R Z4621 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1447,(R Z5676 u120 120),Z1447,Z1447⟩,⟨(R (R Z2475 u47 47) u64 64),Z6746,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3384,(R Z7440 u110 110),Z3384,Z3384⟩⟩,⟨⟨Z753,(R Z4941 u103 103),Z753,Z753⟩,⟨(R u106 Z1746 106),(R (R Z5839 u112 112) u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2729 53),(R Z6929 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3682,(R Z7632 u64 64),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R Z7675 u47 47),(R u65 Z21 65)⟩,⟨Z864,(R Z4998 u120 120),Z864,Z864⟩,⟨(R u4 Z1822 4),(R Z5864 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2756 53),(R Z6970 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4078 u103 103),(R (R Z7839 u64 64) u110 110),(R u65 Z214 65)⟩,⟨(R u86 Z1103 86),Z5328,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2047,Z6182,Z2047,Z2047⟩,⟨(R u121 Z2977 121),(R (R Z7169 u64 64) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z436,(R Z4408 u120 120),Z436,Z436⟩,⟨Z1296,(R Z5534 u103 103),Z1296,Z1296⟩,⟨Z2248,Z6578,Z2248,Z2248⟩,⟨(R (R Z3232 u47 47) u64 64),Z7298,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z651,(R Z4666 u112 112),Z651,Z651⟩,⟨(R u32 Z1562 32),(R (R Z5718 u103 103) u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2613,Z6821,Z2613,Z2613⟩,⟨Z3446,Z7477,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3786,(R Z7715 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z938 u27 27),(R Z5036 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1860 68),Z5986,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2818 53),(R Z7019 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z295,Z4114,Z295,Z295⟩,⟨Z1135,Z5358,Z1135,Z1135⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6286,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z3036 121),Z7195,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z500,Z4502,Z500,Z500⟩,⟨(R u91 Z1369 91),(R Z5562 u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2336,(R Z6658 u110 110),Z2336,Z2336⟩,⟨Z3263,(R Z7397 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z711,(R Z4696 u120 120),Z711,Z711⟩,⟨(R Z1603 u96 96),(R Z5746 u103 103),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2671,Z6869,Z2671,Z2671⟩,⟨Z3503,Z7520,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3831,(R Z7787 u110 110),(R u4 Z146 4)⟩,⟨(R u4 Z980 4),Z5203,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1939,Z6054,Z1939,Z1939⟩,⟨(R u57 Z2916 57),Z7047,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4252,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1172,(R Z5390 u112 112),Z1172,Z1172⟩,⟨(R (R u106 Z2183 106) u110 110),Z6366,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3088,(R Z7237 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z560 4),(R Z4544 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1392 91),(R Z5581 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2443,(R (R Z6705 u47 47) u64 64),Z2443,Z2443⟩,⟨Z3351,Z7423,Z3351,Z3351⟩⟩,⟨⟨Z741,Z4731,Z741,Z741⟩,⟨(R u65 Z1698 65),(R (R Z5819 u112 112) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2706,Z6902,Z2706,Z2706⟩,⟨Z3633,Z7586,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3878,Z7818,(R u68 Z168 68)⟩,⟨(R u68 Z1016 68),Z5282,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1990,Z6118,Z1990,Z1990⟩,⟨(R u121 Z2940 121),(R Z7117 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4308,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u86 Z1211 86),Z5410,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2222,Z6462,Z2222,Z2222⟩,⟨Z3104,(R Z7277 u64 64),Z3104,Z3104⟩⟩,⟨⟨Z615,Z4642,Z615,Z615⟩,⟨Z1473,Z5684,Z1473,Z1473⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6758,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3390,Z7455,Z3390,Z3390⟩⟩,⟨⟨(R u32 Z764 32),Z4949,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1761,(R Z5845 u112 112),Z1761,Z1761⟩,⟨(R u117 Z2738 117),Z6934,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3688,(R Z7639 u110 110),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3746,(R (R Z7682 u47 47) u110 110),(R u65 Z26 65)⟩,⟨Z888,(R (R Z5008 u103 103) u120 120),Z888,Z888⟩,⟨(R u4 Z1831 4),Z5868,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2784 117),Z6984,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z228,Z4090,(R (R Z7843 u47 47) u110 110),Z228⟩,⟨(R u86 Z1115 86),(R Z5333 u112 112),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2055,Z6206,Z2055,Z2055⟩,⟨(R u121 Z2981 121),Z7173,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4416,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u30 Z1305 30),(R Z5540 u103 103),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2268 u42 42),Z6606,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3237 u47 47),Z7309,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4672 u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1569,(R (R Z5725 u103 103) u112 112),Z1569,Z1569⟩,⟨Z2639,Z6827,Z2639,Z2639⟩,⟨Z3470,(R Z7482 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3794,(R Z7722 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z943 u27 27),Z5044,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1871,Z6006,Z1871,Z1871⟩,⟨(R u53 Z2822 53),(R Z7024 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z304,Z4120,Z304,Z304⟩,⟨Z1146,Z5362,Z1146,Z1146⟩,⟨(R u121 Z2121 121),Z6306,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7199 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4510,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1374 91),(R Z5567 u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2346 u110 110),Z6668,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7403,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z719,Z4708,Z719,Z719⟩,⟨(R u32 Z1611 32),(R Z5752 u103 103),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2678,(R Z6873 u64 64),Z2678,Z2678⟩,⟨Z3536,(R Z7551 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3854,(R (R Z7795 u47 47) u64 64),(R u4 Z155 4)⟩,⟨(R u4 Z987 4),(R Z5231 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1947,Z6074,Z1947,Z1947⟩,⟨(R u57 Z2922 57),Z7071,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4272 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1179,Z5396,Z1179,Z1179⟩,⟨(R (R u106 Z2187 106) u110 110),Z6394,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3092,(R Z7244 u110 110),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z566 4),Z4592,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1407 32),Z5586,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2450 u112 112),(R Z6712 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3357,Z7428,Z3357,Z3357⟩⟩,⟨⟨Z745,(R Z4926 u103 103),Z745,Z745⟩,⟨(R Z1734 u42 42),Z5826,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2715 u120 120),Z6911,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3641,(R Z7617 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3883,(R Z7822 u64 64),(R u68 Z172 68)⟩,⟨(R u53 Z1038 53),(R Z5292 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2001 u47 47),Z6138,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2945 121),Z7126,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4380 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),(R Z5414 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2230,Z6486,Z2230,Z2230⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7281,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4650 u112 112),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1497 u94 94),(R Z5688 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6782,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3417,Z7461,Z3417,Z3417⟩⟩,⟨⟨(R u32 Z778 32),(R Z4968 u103 103),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1779,(R Z5850 u112 112),Z1779,Z1779⟩,⟨(R u117 Z2742 117),Z6939,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3696,Z7654,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3726,Z7665,(R u1 Z12 1)⟩,⟨Z811,(R Z4975 u120 120),Z811,Z811⟩,⟨Z1805,Z5856,Z1805,Z1805⟩,⟨(R u117 Z2748 117),Z6944,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3930 u103 103),(R (R Z7831 u47 47) u64 64),(R u1 Z180 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5301,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2033,Z6162,Z2033,Z2033⟩,⟨(R u57 Z2951 57),Z7156,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4394 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z5524,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2237,Z6506,Z2237,Z2237⟩,⟨Z3158,(R (R Z7287 u47 47) u110 110),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z632 78),(R Z4656 u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u30 Z1507 30),Z5696,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2582,(R Z6789 u110 110),Z2582,Z2582⟩,⟨Z3425,(R Z7470 u110 110),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,Z7703,(R u65 Z31 65)⟩,⟨(R u86 Z903 86),Z5026,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1838 4),Z5958,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7003,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4100,(R (R Z7851 u64 64) u110 110),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1125 86),Z5338,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z6234,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z3010 57),(R Z7187 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4485 u112 112),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R Z1335 u94 94),Z5554,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2293 u112 112),(R Z6626 u64 64),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3247,Z7364,Z3247,Z3247⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4683,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1593,(R (R Z5736 u103 103) u112 112),Z1593,Z1593⟩,⟨Z2661,(R Z6835 u110 110),Z2661,Z2661⟩,⟨Z3489,(R Z7488 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3808,(R Z7732 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z958 91),Z5049,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1905 117),(R Z6026 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2880 u64 64),(R Z7030 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z329 u103 103),Z4224,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1155,(R Z5368 u103 103),Z1155,Z1155⟩,⟨(R u106 Z2164 106),Z6330,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3074 u64 64),Z7220,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z541,(R (R Z4528 u103 103) u112 112),Z541,Z541⟩,⟨(R u91 Z1381 91),(R Z5573 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2362,(R Z6674 u110 110),Z2362,Z2362⟩,⟨Z3319,(R Z7410 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z734,(R Z4718 u120 120),Z734,Z734⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5804,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2690,(R (R Z6882 u47 47) u64 64),Z2690,Z2690⟩,⟨Z3546,(R Z7566 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3866,Z7806,(R u68 Z161 68)⟩,⟨(R u68 Z1004 68),(R Z5251 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1971 u110 110),(R Z6090 u47 47),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2932 121),Z7084,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4287 u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1189,(R Z5401 u112 112),Z1189,Z1189⟩,⟨(R Z2210 u47 47),Z6422,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3097,(R Z7261 u110 110),Z3097,Z3097⟩⟩,⟨⟨(R u68 Z583 68),Z4616,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1429 91),(R Z5661 u103 103),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2467,Z6736,Z2467,Z2467⟩,⟨Z3376,Z7435,Z3376,Z3376⟩⟩,⟨⟨Z750,Z4936,Z750,Z750⟩,⟨Z1741,Z5835,Z1741,Z1741⟩,⟨(R u53 Z2724 53),Z6917,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3672,(R Z7628 u110 110),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,Z7671,(R u1 Z17 1)⟩,⟨(R u65 Z843 65),Z4994,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u103 103),Z5861,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2752 117),(R Z6958 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4060,(R Z7836 u64 64),(R u65 Z206 65)⟩,⟨(R u117 Z1065 117),Z5310,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2042,Z6170,Z2042,Z2042⟩,⟨(R u121 Z2974 121),(R Z7162 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4402,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5529,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,(R Z6530 u64 64),Z2241,Z2241⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7292 u64 64),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨Z637,(R Z4662 u112 112),Z637,Z637⟩,⟨(R u32 Z1556 32),(R Z5704 u120 120),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2608,Z6798,Z2608,Z2608⟩,⟨Z3441,Z7474,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3778,(R Z7708 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,Z5030,Z917,Z917⟩,⟨(R u68 Z1854 68),Z5974,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2809 53),Z7010,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4110,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1129,Z5355,Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z6266,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3027 121),Z7191,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4494,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1339 u94 94),(R Z5559 u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2319 u47 47),Z6646,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3259,(R Z7387 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z707,Z4691,Z707,Z707⟩,⟨(R u91 Z1597 91),(R (R Z5743 u103 103) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2666,(R Z6860 u47 47),Z2666,Z2666⟩,⟨Z3498,Z7514,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3828,(R Z7784 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z973 4),Z5194,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,Z6042,Z1924,Z1924⟩,⟨(R Z2885 u64 64),(R Z7036 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z334,Z4243,Z334,Z334⟩,⟨Z1163,(R Z5383 u112 112),Z1163,Z1163⟩,⟨(R u106 Z2177 106),(R Z6346 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3085,Z7230,Z3085,Z3085⟩⟩,⟨⟨(R u4 Z554 4),(R Z4536 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1389 91),Z5578,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2374 u14 14) u42 42),(R (R Z6698 u64 64) u110 110),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3337,(R Z7420 u47 47),Z3337,Z3337⟩⟩,⟨⟨Z738,Z4727,Z738,Z738⟩,⟨(R u1 Z1663 1),Z5814,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2696,Z6895,Z2696,Z2696⟩,⟨Z3595,Z7580,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3875,(R (R Z7814 u64 64) u110 110),(R u68 Z165 68)⟩,⟨(R u68 Z1012 68),(R (R Z5264 u103 103) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1975 u110 110),Z6102,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2937 121),Z7109,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4300 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1202 32),Z5407,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2219,Z6442,Z2219,Z2219⟩,⟨Z3101,Z7270,Z3101,Z3101⟩⟩,⟨⟨(R u68 Z590 68),(R Z4624 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u30 Z1449 30),Z5678,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6749,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3385,Z7442,Z3385,Z3385⟩⟩,⟨⟨Z755,Z4944,Z755,Z755⟩,⟨(R u106 Z1749 106),(R Z5841 u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2735 53),(R Z6931 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3683,Z7634,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,Z7676,(R u65 Z23 65)⟩,⟨Z879,Z5000,Z879,Z879⟩,⟨(R u4 Z1825 4),(R Z5865 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2758 53),Z6976,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4080 u103 103),(R Z7840 u47 47),(R u65 Z218 65)⟩,⟨(R u86 Z1105 86),(R Z5329 u103 103),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2050,Z6186,Z2050,Z2050⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7170 u47 47),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z440,Z4412,Z440,Z440⟩,⟨(R u30 Z1299 30),(R (R Z5535 u103 103) u112 112),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2249,Z6594,Z2249,Z2249⟩,⟨(R Z3233 u64 64),Z7301,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4667 u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1563 32),(R (R Z5721 u103 103) u120 120),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2623,Z6822,Z2623,Z2623⟩,⟨Z3462,(R Z7478 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3787,(R Z7719 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨Z940,(R (R Z5038 u112 112) u120 120),Z940,Z940⟩,⟨(R u68 Z1862 68),Z5994,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2819 53),(R Z7021 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z301,Z4115,Z301,Z301⟩,⟨Z1137,(R Z5359 u120 120),Z1137,Z1137⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6294,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z3037 121),Z7196,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z506,Z4504,Z506,Z506⟩,⟨(R u91 Z1370 91),Z5563,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2342 u110 110),(R Z6661 u47 47),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3291,Z7398,Z3291,Z3291⟩⟩,⟨⟨Z713,Z4702,Z713,Z713⟩,⟨(R u32 (R u30 Z1607 30) 32),(R (R Z5747 u103 103) u120 120),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2672,(R Z6870 u110 110),Z2672,Z2672⟩,⟨Z3505,Z7537,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3832,(R Z7790 u64 64),(R u4 Z152 4)⟩,⟨(R u4 Z982 4),Z5205,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1941,Z6058,Z1941,Z1941⟩,⟨(R u57 Z2917 57),Z7051,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4258,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1176,(R Z5393 u120 120),Z1176,Z1176⟩,⟨(R (R u106 Z2184 106) u110 110),Z6374,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z3089,Z7239,Z3089,Z3089⟩⟩,⟨⟨(R u4 Z561 4),(R Z4546 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1393 91),(R Z5582 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2446,(R (R Z6706 u47 47) u64 64),Z2446,Z2446⟩,⟨Z3352,Z7425,Z3352,Z3352⟩⟩,⟨⟨Z742,Z4732,Z742,Z742⟩,⟨(R u65 Z1700 65),(R Z5821 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2707,Z6906,Z2707,Z2707⟩,⟨Z3635,(R Z7587 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3880,(R Z7819 u110 110),(R u68 Z169 68)⟩,⟨Z1018,Z5283,Z1018,Z1018⟩,⟨(R Z1998 u47 47),Z6122,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2942 121),Z7119,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4310,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5411,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2224,Z6466,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7278,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z619,Z4644,Z619,Z619⟩,⟨Z1485,Z5685,Z1485,Z1485⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6762,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3412,Z7456,Z3412,Z3412⟩⟩,⟨⟨Z765,Z4950,Z765,Z765⟩,⟨Z1765,(R Z5846 u112 112),Z1765,Z1765⟩,⟨(R u117 Z2739 117),Z6935,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3689,(R Z7640 u47 47),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R (R Z7684 u64 64) u110 110),(R u65 Z27 65)⟩,⟨(R u86 Z895 86),(R Z5009 u103 103),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1833 4),(R Z5869 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2785 117),Z6986,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4092,(R (R Z7845 u64 64) u110 110),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1118 86),Z5334,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2056,Z6210,Z2056,Z2056⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7177,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4420,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1316,(R Z5541 u103 103),Z1316,Z1316⟩,⟨(R u106 Z2270 106),Z6610,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3243,Z7332,Z3243,Z3243⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4674,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1573,(R (R Z5728 u103 103) u120 120),Z1573,Z1573⟩,⟨Z2649,(R Z6828 u64 64),Z2649,Z2649⟩,⟨Z3471,(R (R Z7483 u47 47) u110 110),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z88,Z3799,(R (R Z7727 u47 47) u110 110),Z88⟩,⟨(R u91 Z945 91),Z5045,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u53 Z1874 53),Z6010,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2843 117),Z7025,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z307,Z4200,Z307,Z307⟩,⟨Z1150,(R Z5364 u103 103),Z1150,Z1150⟩,⟨(R u121 Z2123 121),Z6314,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7200,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z525 91),Z4512,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1375 91),(R (R Z5568 u112 112) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2347,(R Z6669 u64 64),Z2347,Z2347⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7404,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z722,(R Z4710 u120 120),Z722,Z722⟩,⟨(R u32 Z1612 32),Z5793,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2679,(R Z6874 u110 110),Z2679,Z2679⟩,⟨Z3538,Z7555,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3859,(R Z7796 u64 64),(R u4 Z156 4)⟩,⟨(R u4 Z989 4),Z5233,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1948,Z6077,Z1948,Z1948⟩,⟨(R u57 Z2926 57),Z7073,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4280,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1180,(R Z5397 u112 112),Z1180,Z1180⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6398 u64 64),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z3093,(R Z7245 u47 47),Z3093,Z3093⟩⟩,⟨⟨(R u68 Z574 68),(R Z4596 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1418 u27 27),(R Z5655 u103 103),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2451 u103 103) u112 112),Z6716,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3359,(R Z7430 u110 110),Z3359,Z3359⟩⟩,⟨⟨Z746,Z4928,Z746,Z746⟩,⟨Z1735,(R Z5828 u120 120),Z1735,Z1735⟩,⟨Z2716,Z6912,Z2716,Z2716⟩,⟨Z3642,(R Z7620 u47 47),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3884,(R Z7824 u47 47),(R u68 Z173 68)⟩,⟨(R u53 Z1039 53),(R Z5293 u112 112),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z2003 u47 47),Z6142,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2946,(R Z7127 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z392 1),Z4386,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),Z5415,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2232,(R Z6490 u64 64),Z2232,Z2232⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7282 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4651 u112 112),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1498 u94 94),(R (R Z5689 u112 112) u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6785,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3418,Z7462,Z3418,Z3418⟩⟩,⟨⟨(R Z780 u14 14),Z4970,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1782,(R Z5852 u112 112),Z1782,Z1782⟩,⟨(R u117 Z2743 117),Z6940,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3719,(R Z7659 u64 64),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33062 ok33062)
