import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s33098 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539291) (lf 1859804) (lf 90117)) (node (lf 11476983971) (lf 1135009369605242938) (lf 101166210285606) (lf 11476983971)) (node (lf 1646789) (lf 7896044219945569435678) (lf 1646789) (lf 1646789)) (node (lf 1958091) (lf 125351037190198) (lf 1958091) (lf 1958091))) (node (node (lf 1384593) (lf 138547391594503) (lf 990899679556829196) (lf 1384593)) (node (lf 33538124849165) (lf 136348368306266) (lf 33538124849165) (lf 33538124849165)) (node (lf 1008919579920498832) (lf 138546787024940) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 811059) (lf 9150548943038434689100) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 1134993975837704197) (lf 1044916484389994516) (lf 1812111379)) (node (lf 93091568025198314593222676) (lf 95661135872028) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564384969) (lf 927837185984856110) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 1135039055815114842) (lf 2072701) (lf 2072701))) (node (node (lf 102815008776331) (lf 102258474123269) (lf 990882088310046746) (lf 102815008776331)) (node (lf 4228243487) (lf 1080981565829988380) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 6040240180) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 15234973722) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335431) (lf 3260777) (lf 7231790286609372577804) (lf 1335431)) (node (lf 56628540203047) (lf 1135019265209892940) (lf 8560145030894435418160) (lf 56628540203047)) (node (lf 1679437) (lf 7896134291938117009438) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 7600977394952135344186) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624270987) (lf 102263641554972) (lf 6789077437138304417806) (lf 13624270987)) (node (lf 97318524510351) (lf 1035953267547095140) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564352197) (lf 1026922976333217836) (lf 14564352197) (lf 14564352197)) (node (lf 1728691) (lf 9150666036628746534988) (lf 1728691) (lf 1728691))) (node (node (lf 29139004497941) (lf 6040158213) (lf 7010609506107596963860) (lf 29139004497941)) (node (lf 11511025036863824265240) (lf 6040223772) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 50033349713947) (lf 7527109347266800336942) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195139) (lf 9298240003512342544486) (lf 3195139) (lf 3195139))) (node (node (lf 33537050976269) (lf 125351036878855) (lf 855775192826560544) (lf 33537050976269)) (node (lf 1597507) (lf 1117018059967332380) (lf 1597507) (lf 1597507)) (node (lf 57731273498697) (lf 1117004865827602484) (lf 57731273498697) (lf 57731273498697)) (node (lf 3260721) (lf 1022418281489170468) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1613957) (lf 3391859) (lf 792710503452639244) (lf 1613957)) (node (lf 3825541157) (lf 1117005966212005966) (lf 104466221613116) (lf 3825541157)) (node (lf 130306960629957) (lf 1080950779504443422) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927759) (lf 9150548933142830039098) (lf 7449927759) (lf 7449927759))) (node (node (lf 1171471) (lf 138546786828293) (lf 90169483231246) (lf 1171471)) (node (lf 26941189365777) (lf 1135039055815114757) (lf 26941189365777) (lf 26941189365777)) (node (lf 1098999269451923604) (lf 1008919572671741996) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 991351) (lf 9150666037728258162766) (lf 991351) (lf 991351))) (node (node (lf 963853893275631750) (lf 138547391594540) (lf 127553281785876) (lf 963853893275631750)) (node (lf 105016045559963) (lf 136347495350300) (lf 105016045559963) (lf 105016045559963)) (node (lf 745551) (lf 7896134300734210031662) (lf 745551) (lf 745551)) (node (lf 3260685) (lf 9396051980) (lf 3260685) (lf 3260685))) (node (node (lf 34636696870935) (lf 8926216246) (lf 13153894432) (lf 34636696870935)) (node (lf 13758963909) (lf 1116979577059901470) (lf 13758963909) (lf 13758963909)) (node (lf 136904835915977) (lf 1026943867054456884) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391803) (lf 1022420481317765168) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598021) (lf 3473789) (lf 6789194529629104635916) (lf 598021)) (node (lf 3154485291) (lf 1080981567373705302) (lf 15571058792) (lf 3154485291)) (node (lf 15101190349) (lf 95661001654316) (lf 15101190349) (lf 15101190349)) (node (lf 13577312605488510992432) (lf 9298185936127558189114) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7600842263877932630150) (lf 963857190602063902) (lf 6124994653782087483412) (lf 7600842263877932630150)) (node (lf 3557187603) (lf 1134993975837704220) (lf 3557187603) (lf 3557187603)) (node (lf 135804250415255) (lf 138546787336236) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466164280) (lf 9298194958719975735382) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563877015) (lf 95666437832750) (lf 96767089967126) (lf 14563877015)) (node (lf 68723570860061) (lf 1035940071326973980) (lf 68723570860061) (lf 68723570860061)) (node (lf 1859779) (lf 1135002771931217966) (lf 1859779) (lf 1859779)) (node (lf 3293463) (lf 15234924564) (lf 3293463) (lf 3293463))) (node (node (lf 104464276209806) (lf 963872580610506757) (lf 7010591500505180471332) (lf 104464276209806)) (node (lf 127008023044291) (lf 1026907583170379806) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 963882476215304246) (lf 893003) (lf 893003)) (node (lf 3391821) (lf 138003474776124) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155659) (lf 3375461) (lf 639588115048153100) (lf 155659)) (node (lf 1351717) (lf 112156226453509) (lf 990896382766727206) (lf 1351717)) (node (lf 1908937) (lf 8855274911780210950174) (lf 1908937) (lf 1908937)) (node (lf 2056395) (lf 138546787336246) (lf 2056395) (lf 2056395))) (node (node (lf 1646761) (lf 8925839388) (lf 1044956069225103372) (lf 1646761)) (node (lf 90673421184014633310388236) (lf 1026943867054456837) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1080987069563076752) (lf 117653515976748) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 2056437) (lf 1035940071327088716) (lf 2056437) (lf 2056437))) (node (node (lf 5570224147) (lf 8925904940) (lf 7010501419716539875348) (lf 5570224147)) (node (lf 34638307680295) (lf 963865983540641820) (lf 34638307680295) (lf 34638307680295)) (node (lf 136903762043081) (lf 1080959575597154350) (lf 136903762043081) (lf 136903762043081)) (node (lf 208915598770236) (lf 9150612004428334268512) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 102265185853578) (lf 112159246352436) (lf 990895282449776666) (lf 102265185853578)) (node (lf 105015911243935) (lf 125351037190172) (lf 105015911243935) (lf 105015911243935)) (node (lf 108203214782563297027211302) (lf 918836583665713204) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375405) (lf 124806918242336) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3457387) (lf 81373255860236) (lf 1335443)) (node (lf 127005338427555) (lf 963883575726948359) (lf 118759067680816) (lf 127005338427555)) (node (lf 1495254455082893324) (lf 8855364983772758523934) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16980517101) (lf 8412634134196832010298) (lf 16980517101) (lf 16980517101))) (node (node (lf 24740957888523) (lf 6040027141) (lf 693632410088325134) (lf 24740957888523)) (node (lf 131404458762415) (lf 1117018060839911524) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832836805) (lf 1135009369000722476) (lf 14832836805) (lf 14832836805)) (node (lf 8121131109) (lf 8855401038958056620110) (lf 8121131109) (lf 8121131109))) (node (node (lf 83572884127876) (lf 123154228576300) (lf 7231979442191768993812) (lf 83572884127876)) (node (lf 16711622809) (lf 131948911951900) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218701) (lf 8264979110216524578862) (lf 139103322218701) (lf 139103322218701)) (node (lf 3416479) (lf 1022398488668962828) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 131948911951877) (lf 855785088431357984) (lf 1302559)) (node (lf 13624729795) (lf 1135033558256893980) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738633) (lf 117653784674356) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473717) (lf 1044959919126413348) (lf 3473717) (lf 3473717)))) (node (node (node (lf 581639) (lf 3252619) (lf 120955674558476) (lf 581639)) (node (lf 7046897705) (lf 117653784674309) (lf 1044956072446328892) (lf 7046897705)) (node (lf 5302214727) (lf 8486511167091189219358) (lf 5302214727) (lf 5302214727)) (node (lf 7449731119) (lf 1035930175722438714) (lf 7449731119) (lf 7449731119))) (node (node (lf 81605370723237347941498886) (lf 86870344433694) (lf 96766553096206) (lf 81605370723237347941498886)) (node (lf 11215841098488869093392) (lf 86864371630108) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106587159) (lf 1135020364117164076) (lf 48934106587159) (lf 48934106587159)) (node (lf 974951) (lf 1026938369496268886) (lf 974951) (lf 974951))) (node (node (lf 1677910037) (lf 95666571739182) (lf 738672804677025814) (lf 1677910037)) (node (lf 105015911211163) (lf 963872580610506780) (lf 105015911211163) (lf 105015911211163)) (node (lf 647199) (lf 963865983809404974) (lf 647199) (lf 647199)) (node (lf 3260687) (lf 1022401787338113038) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 123154362794038) (lf 127558113624096) (lf 4228112411)) (node (lf 1630279) (lf 7600842271570151194654) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 1135030259721961524) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522875) (lf 16845766704) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598057) (lf 3383707) (lf 7010591487311040937996) (lf 598057)) (node (lf 3959808043) (lf 1135024762163740677) (lf 3959808043) (lf 3959808043)) (node (lf 16174932169) (lf 95663551791148) (lf 16174932169) (lf 16174932169)) (node (lf 16175194289) (lf 9150666026733141884986) (lf 16175194289) (lf 16175194289))) (node (node (lf 2214731791) (lf 86870479028254) (lf 693635708623208468) (lf 2214731791)) (node (lf 12550824083) (lf 102258474057756) (lf 12550824083) (lf 12550824083)) (node (lf 972895731106496662) (lf 1135030259721961516) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905775325369) (lf 1026943867054456922) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 972878684850667668) (lf 1026916379263352837) (lf 104463671476246) (lf 972878684850667668)) (node (lf 68723570745373) (lf 963883575726948380) (lf 68723570745373) (lf 68723570745373)) (node (lf 107598678076773038304280644) (lf 8486529190285791756334) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375389) (lf 1130494776001740822) (lf 3375389) (lf 3375389))) (node (node (lf 53328528777233) (lf 102263641817146) (lf 103365099356196) (lf 53328528777233)) (node (lf 8486466154191170060422) (lf 837756396002263070) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 1035940071326974006) (lf 909355) (lf 909355)) (node (lf 3457359) (lf 12751495230) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548883) (lf 3506533) (lf 7969633027961332547596) (lf 548883)) (node (lf 55528894341157) (lf 1008918475643289676) (lf 118758396592166) (lf 55528894341157)) (node (lf 6107537483) (lf 7896125284738862252062) (lf 6107537483) (lf 6107537483)) (node (lf 1941613) (lf 1117015860944044086) (lf 1941613) (lf 1941613))) (node (node (lf 1812045835) (lf 3489890309) (lf 6124985643284297842702) (lf 1812045835)) (node (lf 1433647) (lf 1035951068658057312) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 126450682740780) (lf 6107586627) (lf 6107586627)) (node (lf 2056439) (lf 8412724216084984234060) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 102258474057733) (lf 7231871355800711905300) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 1035923578652311580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272217) (lf 927837185984872494) (lf 15101272217) (lf 15101272217)) (node (lf 1139548161054703836) (lf 9298194964217533874272) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 18143888236557) (lf 6040223749) (lf 108861986488346) (lf 18143888236557)) (node (lf 12819308721) (lf 138546787336220) (lf 12819308721) (lf 12819308721)) (node (lf 135805189808295) (lf 1035930175722176564) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506477) (lf 124809065988128) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1089541) (lf 3375473) (lf 990874390789013516) (lf 1089541)) (node (lf 1035923583082487942) (lf 113258758094926) (lf 7231979461982978293816) (lf 1035923583082487942)) (node (lf 13758980237) (lf 8265105202209998159902) (lf 13758980237) (lf 13758980237)) (node (lf 16980484301) (lf 9298077849736501100602) (lf 16980484301) (lf 16980484301))) (node (node (lf 80999653353768227677749252) (lf 125351036682245) (lf 792711602964267022) (lf 80999653353768227677749252)) (node (lf 105015105904783) (lf 1135032459483644004) (lf 105015105904783) (lf 105015105904783)) (node (lf 14564237461) (lf 1008918473160097836) (lf 14564237461) (lf 14564237461)) (node (lf 7852564533) (lf 1026933971449757774) (lf 7852564533) (lf 7852564533))) (node (node (lf 84023517438318590189256710) (lf 125353386082348) (lf 104463537258516) (lf 84023517438318590189256710)) (node (lf 34638710399003) (lf 112155286749212) (lf 34638710399003) (lf 34638710399003)) (node (lf 794715) (lf 9150422825756193669166) (lf 794715) (lf 794715)) (node (lf 3178761) (lf 1022407284762116108) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 136347495333895) (lf 120958896013344) (lf 2214846491)) (node (lf 11953832472922519257092) (lf 86864908615710) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108807751456828358694338600) (lf 1117010363385823284) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424567) (lf 1022420480646676518) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1630343) (lf 3449251) (lf 6789140486433576091660) (lf 1630343)) (node (lf 15637749927) (lf 1008923973335646294) (lf 127556100358206) (lf 15637749927)) (node (lf 13893198023) (lf 8486529181489698734110) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 8412724206189379584058) (lf 16040911055) (lf 16040911055))) (node (node (lf 113810124972175) (lf 86864908500997) (lf 104463134605326) (lf 113810124972175)) (node (lf 11879702673) (lf 927828389891653660) (lf 11879702673) (lf 11879702673)) (node (lf 5839151175) (lf 1035945568885194796) (lf 5839151175) (lf 5839151175)) (node (lf 7986798647) (lf 8412724221582542372950) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214797333) (lf 918829986595848197) (lf 10066591766) (lf 2214797333)) (node (lf 9224218816401005428890) (lf 1080966172666970140) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305049) (lf 8855401021365870575662) (lf 15101305049) (lf 15101305049)) (node (lf 3195157) (lf 1022425976594284558) (lf 3195157) (lf 3195157))) (node (node (lf 4228112399) (lf 131950321729590) (lf 7305658340891777351716) (lf 4228112399)) (node (lf 98531217785703672605851654) (lf 9297942726354516951070) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150666052579048063176) (lf 102260621656118) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195205) (lf 1044959920468590648) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253511) (lf 3506559) (lf 990895281510252556) (lf 1253511)) (node (lf 12550758563) (lf 125351037190149) (lf 12550758563) (lf 12550758563)) (node (lf 15101173961) (lf 102258474123308) (lf 15101173961) (lf 15101173961)) (node (lf 1085498367919587504) (lf 927853679464792140) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288604689) (lf 1035914784640122910) (lf 84672327663636) (lf 3288604689)) (node (lf 33538930286613) (lf 6040158236) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108003719927611542) (lf 1135032458745249836) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1121531563521933528) (lf 1035953265466703962) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 50031738724379) (lf 1080959577006932014) (lf 14765178902) (lf 50031738724379)) (node (lf 1564735) (lf 1035941170838618140) (lf 1564735) (lf 1564735)) (node (lf 130307766132933) (lf 8855473078959908634670) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522845) (lf 15234940950) (lf 3522845) (lf 3522845))) (node (node (lf 10625756950164884652048) (lf 1026922976333217797) (lf 107763145932836) (lf 10625756950164884652048)) (node (lf 7047028807) (lf 86867458834462) (lf 7047028807) (lf 7047028807)) (node (lf 13355938164704931299370) (lf 1008919572671742006) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3277145) (lf 16845930564) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 6051198665889813790732) (lf 1335429)) (node (lf 1026913085091496068) (lf 1035940073407561804) (lf 101166881374256) (lf 1026913085091496068)) (node (lf 13758980235) (lf 8486421095098641645598) (lf 13758980235) (lf 13758980235)) (node (lf 7584194605) (lf 1135032458745249846) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476770955) (lf 3624108037) (lf 5682272792713718054926) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 1117015861950873696) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728659) (lf 918836583665713196) (lf 1728659) (lf 1728659)) (node (lf 2056419) (lf 8486529206778466173004) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 112159246352428) (lf 7969822183543728963604) (lf 12013756563)) (node (lf 31339772813353) (lf 3624304668) (lf 31339772813353) (lf 31339772813353)) (node (lf 136904298930329) (lf 1026916379263418414) (lf 136904298930329) (lf 136904298930329)) (node (lf 9335178535360133824700) (lf 9298194966416557129828) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537051025421) (lf 123154228576308) (lf 747687700647411744) (lf 33537051025421)) (node (lf 12752224440) (lf 1117015860944044060) (lf 12752224440) (lf 12752224440)) (node (lf 9076870067985174806694) (lf 963882476215304244) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457327) (lf 1859616) (lf 3457327) (lf 3457327)))) (node (node (node (lf 565253) (lf 3482023) (lf 6493947545257412608012) (lf 565253)) (node (lf 3288670247) (lf 1026933973664432206) (lf 108863999754296) (lf 3288670247)) (node (lf 13758931085) (lf 9298122870339612098590) (lf 13758931085) (lf 13758931085)) (node (lf 925807) (lf 963872580879171642) (lf 925807) (lf 925807))) (node (node (lf 79174300680324) (lf 131948911755269) (lf 120955808776206) (lf 79174300680324)) (node (lf 8781505959783715651726) (lf 1135033558861054054) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098999269854691524) (lf 1117004865827602476) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16980549861) (lf 8855446074954330406990) (lf 16980549861) (lf 16980549861))) (node (node (lf 118208171548823) (lf 131950321729580) (lf 107762072190996) (lf 118208171548823)) (node (lf 11584834534455803985946) (lf 123151745204252) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6510207007) (lf 8265060175009817395246) (lf 6510207007) (lf 6510207007)) (node (lf 3293449) (lf 1130506869958737932) (lf 3293449) (lf 3293449))) (node (node (lf 34636831121423) (lf 112159112134710) (lf 972881979022753824) (lf 34636831121423)) (node (lf 13490495683) (lf 963857187447603230) (lf 13490495683) (lf 13490495683)) (node (lf 128108608659657) (lf 126450683035700) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227961) (lf 1044959919260631078) (lf 3227961) (lf 3227961)))) (node (node (node (lf 598023) (lf 3375485) (lf 90169349013516) (lf 598023)) (node (lf 12416589993) (lf 1035945570965700694) (lf 14765572166) (lf 12416589993)) (node (lf 16040714383) (lf 9298194927933650157598) (lf 16040714383) (lf 16040714383)) (node (lf 1974385) (lf 9298167921729048674362) (lf 1974385) (lf 1974385))) (node (node (lf 113811198697611) (lf 86870478733342) (lf 14765113358) (lf 113811198697611)) (node (lf 1080961229026295952) (lf 1026907583170199580) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441748167) (lf 125351037190188) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 9298167937122211463254) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972959257) (lf 963865986695086126) (lf 7010501420816051503126) (lf 5972959257)) (node (lf 33539064504349) (lf 963882476215304220) (lf 33539064504349) (lf 33539064504349)) (node (lf 811075) (lf 1026916379263713326) (lf 811075) (lf 811075)) (node (lf 3162391) (lf 124804502126612) (lf 3162391) (lf 3162391))) (node (node (lf 105014031999119) (lf 138547525812278) (lf 7010555471708161441828) (lf 105014031999119)) (node (lf 118211393167559) (lf 927828389891833886) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052579047833768) (lf 1080966172666970166) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3211591) (lf 1130511271226540092) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1253509) (lf 9060433925) (lf 7969849200743446724620) (lf 1253509)) (node (lf 33538393350181) (lf 126452763508826) (lf 33538393350181) (lf 33538393350181)) (node (lf 16174915729) (lf 6040223788) (lf 16174915729) (lf 16174915729)) (node (lf 958515) (lf 8265105227498765598796) (lf 958515) (lf 958515))) (node (node (lf 11879456909) (lf 1080950781048127518) (lf 846758097832902676) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 131948911886364) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691900403601495359512) (lf 1135039055815114796) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1121531562716496056) (lf 1080990361923141722) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 85231410240267290920763402) (lf 1135002772669693998) (lf 855768595756744730) (lf 85231410240267290920763402)) (node (lf 4228341791) (lf 117653784674332) (lf 4228341791) (lf 4228341791)) (node (lf 9003074085041039229092) (lf 9298276001523035996206) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277089) (lf 1022420479841370138) (lf 3277089) (lf 3277089))) (node (node (lf 2617548835) (lf 1035930177937129530) (lf 7010555472807673069606) (lf 2617548835)) (node (lf 13490512069) (lf 1116979577059983390) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 1080981565829988406) (lf 1941707) (lf 1941707)) (node (lf 3391835) (lf 1044959922616074328) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 2056412) (lf 155653)) (node (lf 12013854883) (lf 927853678659469317) (lf 7010609516003201613862) (lf 12013854883)) (node (lf 14564270277) (lf 837756398149779486) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 126450683035702) (lf 1958059) (lf 1958059))) (node (node (lf 1646737) (lf 86870344319004) (lf 107761535320076) (lf 1646737)) (node (lf 59927477723149) (lf 138546787336197) (lf 59927477723149) (lf 59927477723149)) (node (lf 1080977173958426768) (lf 102258474139692) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 679987) (lf 9298122895628379537484) (lf 679987) (lf 679987))) (node (node (lf 3422724115) (lf 1134993976576671774) (lf 9932374036) (lf 3422724115)) (node (lf 34638441930791) (lf 837765192095219740) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711885015) (lf 963865983540690990) (lf 16711885015) (lf 16711885015)) (node (lf 208915598835820) (lf 1135043453861691482) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 837756402512576650) (lf 102263507337268) (lf 90170288537626) (lf 837756402512576650)) (node (lf 12819325103) (lf 1117010363385823260) (lf 12819325103) (lf 12819325103)) (node (lf 57731273252903) (lf 123151745204276) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260711) (lf 16845586458) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3309929) (lf 7969660049559096819724) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 1135019265344110668) (lf 104465416306736) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 927828390697353246) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389500973) (lf 7896125300132025040954) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 112155286536197) (lf 7010438366023221690382) (lf 11476885643)) (node (lf 105015240155303) (lf 1080989262411497477) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564352149) (lf 1035930175722176556) (lf 14564352149) (lf 14564352149)) (node (lf 9224480056518695862450) (lf 963883575995449422) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83417800140907063963435012) (lf 8926216236) (lf 990895282047123476) (lf 83417800140907063963435012)) (node (lf 11511308765289750265880) (lf 123151745187868) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1558295504352788506) (lf 7600896323561772761134) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260675) (lf 9298276032309361573990) (lf 3260675) (lf 3260675))) (node (node (lf 10478020867438799962124) (lf 126450682724357) (lf 11140382752) (lf 10478020867438799962124)) (node (lf 4765294659) (lf 1135032458745249820) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642343) (lf 963883575726948404) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309873) (lf 1022420480512458788) (lf 3309873) (lf 3309873)))) (node (node (node (lf 122887) (lf 3424627) (lf 846753699786391564) (lf 122887)) (node (lf 7046766629) (lf 1135020364117164037) (lf 107764756545596) (lf 7046766629)) (node (lf 121509793800333) (lf 1116979577060278302) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 9298122885732774887482) (lf 7449927727) (lf 7449927727))) (node (node (lf 43433863667727) (lf 138547391594524) (lf 7010510423617259749390) (lf 43433863667727)) (node (lf 62125695688749) (lf 1135039056419192944) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098999269854576788) (lf 1026933971449659436) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8121147495) (lf 9298239990318203011150) (lf 8121147495) (lf 8121147495))) (node (node (lf 963857191877664902) (lf 138547525812268) (lf 693636808134836246) (lf 963857191877664902)) (node (lf 103916399648923) (lf 138546787041308) (lf 103916399648923) (lf 103916399648923)) (node (lf 745503) (lf 927837186790375470) (lf 745503) (lf 745503)) (node (lf 3162383) (lf 15234859020) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 9060433974) (lf 1044943972181000224) (lf 2080595991)) (node (lf 125907840344261) (lf 1134993975837818910) (lf 125907840344261) (lf 125907840344261)) (node (lf 136905372803301) (lf 1035951066443415604) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440955) (lf 124809335144496) (lf 3440955) (lf 3440955)))) (node (node (node (lf 204817) (lf 3506557) (lf 6936768482219049484300) (lf 204817)) (node (lf 3020251171) (lf 1117010363385823237) (lf 3020251171) (lf 3020251171)) (node (lf 16174932173) (lf 95661135872044) (lf 16174932173) (lf 16174932173)) (node (lf 1657386792662171696) (lf 8855473085556978401338) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7600842271574581174406) (lf 963857187447488519) (lf 6789077440436839301140) (lf 7600842271574581174406)) (node (lf 3959873587) (lf 95660598984732) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 1026943867054456876) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466033208) (lf 9150666042126304673878) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416393365) (lf 1008901980485435397) (lf 990893083158052886) (lf 12416393365)) (node (lf 33538661785629) (lf 1080976068271767580) (lf 33538661785629) (lf 33538661785629)) (node (lf 1859747) (lf 8855446057362144362542) (lf 1859747) (lf 1859747)) (node (lf 3326231) (lf 16845537300) (lf 3326231) (lf 3326231))) (node (node (lf 104464276177038) (lf 963872583764852794) (lf 7231952429390097743908) (lf 104464276177038)) (node (lf 127008023109831) (lf 1080950779504132126) (lf 127008023109831) (lf 127008023109831)) (node (lf 892971) (lf 112156226453558) (lf 892971) (lf 892971)) (node (lf 3440973) (lf 15235252284) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 286731) (lf 3391845) (lf 6124958620587021942796) (lf 286731)) (node (lf 29140078338083) (lf 112159112249420) (lf 8560145025396877279270) (lf 29140078338083)) (node (lf 15638143177) (lf 9150422816960100646942) (lf 15638143177) (lf 15638143177)) (node (lf 2056363) (lf 1026943867054456886) (lf 2056363) (lf 2056363))) (node (node (lf 7379454317793767374980) (lf 9060057116) (lf 14765096972) (lf 7379454317793767374980)) (node (lf 90673421238059478307651596) (lf 1026943869269082208) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728595) (lf 6040240172) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 1080976068271882316) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 9060122668) (lf 8560027921910960783380) (lf 10134659219)) (node (lf 34638307581975) (lf 95663551791132) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043033) (lf 1135002771930906670) (lf 136903762043033) (lf 136903762043033)) (node (lf 1711436585663037500) (lf 9298185957018279116896) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 102264984453258) (lf 113258623778868) (lf 103364428267546) (lf 102264984453258)) (node (lf 105015844126878) (lf 126450683035676) (lf 105015844126878) (lf 105015844126878)) (node (lf 131407277777095) (lf 102260621656116) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391789) (lf 124807186710560) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3506539) (lf 6051207673089068548108) (lf 1597587)) (node (lf 783718705347707014) (lf 963883579015348302) (lf 14765391920) (lf 783718705347707014)) (node (lf 12249124496039062568972) (lf 9150512888952648220702) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177933) (lf 8486421110491804434490) (lf 16175177933) (lf 16175177933))) (node (node (lf 42333143932939) (lf 8926216220) (lf 7010456380421731205134) (lf 42333143932939)) (node (lf 131403519221903) (lf 1117018059967332359) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443482329) (lf 927853678659469356) (lf 16443482329) (lf 16443482329)) (node (lf 8121131061) (lf 9150548944137946316878) (lf 8121131061) (lf 8121131061))) (node (node (lf 1237015) (lf 123154362794028) (lf 7969849205141493235732) (lf 1237015)) (node (lf 136351858360472) (lf 136347495333916) (lf 136351858360472) (lf 136351858360472)) (node (lf 16980353229) (lf 8412553062806469427246) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 1022399588180606988) (lf 3482023) (lf 3482023))) (node (node (lf 18144022454295) (lf 131950321729588) (lf 972878680487821344) (lf 18144022454295)) (node (lf 14161600707) (lf 1117024657037197340) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738601) (lf 1008923970718318644) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522869) (lf 15235055652) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1171591) (lf 3375481) (lf 1044912086343483404) (lf 1171591)) (node (lf 11342766245) (lf 117656670388310) (lf 14765490236) (lf 11342766245)) (node (lf 43435743043599) (lf 8855446048566051340318) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 1080966172667232314) (lf 16175194343) (lf 16175194343))) (node (node (lf 81605370723245044590043142) (lf 86870478651422) (lf 101164599672846) (lf 81605370723245044590043142)) (node (lf 11216124826914795094032) (lf 86864908501020) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5973401671) (lf 117653784674348) (lf 5973401671) (lf 5973401671)) (node (lf 974935) (lf 1080981565830021206) (lf 974935) (lf 974935))) (node (node (lf 2214797335) (lf 95666437537838) (lf 828744798566613014) (lf 2214797335)) (node (lf 9224227824150620029098) (lf 102260621656092) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 8265105211006091182126) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 1130488178395004942) (lf 3293455) (lf 3293455))) (node (node (lf 34636696838159) (lf 125353251864630) (lf 1802272) (lf 34636696838159)) (node (lf 56630687899719) (lf 783713202621235230) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835899561) (lf 1135032458745249844) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244349) (lf 1022420481854636088) (lf 3244349) (lf 3244349)))) (node (node (node (lf 79791760605869320014184452) (lf 3408255) (lf 7231952416195958210572) (lf 79791760605869320014184452)) (node (lf 11745452195) (lf 1135024762768031830) (lf 11745452195) (lf 11745452195)) (node (lf 16175079631) (lf 1008901980485435436) (lf 16175079631) (lf 16175079631)) (node (lf 16175177961) (lf 9298239979323086733370) (lf 16175177961) (lf 16175177961))) (node (node (lf 3288473615) (lf 1026907583170199557) (lf 6493947549655459119124) (lf 3288473615)) (node (lf 102266595197074) (lf 112155286667292) (lf 102266595197074) (lf 102266595197074)) (node (lf 1108004270019068054) (lf 1035953265466703916) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905641238745) (lf 1080987063388209242) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269787) (lf 1026916381478387758) (lf 107762206408726) (lf 1269787)) (node (lf 11658617006051033448476) (lf 113255738097692) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 107598678076773038304280612) (lf 8855464071760653877294) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440925) (lf 1022425977131155478) (lf 3440925) (lf 3440925))) (node (node (lf 10625473221738958618640) (lf 1008908577555300357) (lf 7231979450987862016036) (lf 10625473221738958618640)) (node (lf 1646665) (lf 918821190502891550) (lf 1646665) (lf 1646665)) (node (lf 811083) (lf 1080976068271767606) (lf 811083) (lf 811083)) (node (lf 3178841) (lf 16845881406) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 78074720927756) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 1026932871938015237) (lf 127554489745446) (lf 88253503491431971867082756)) (node (lf 6107553867) (lf 918821191442595870) (lf 6107553867) (lf 6107553867)) (node (lf 7584194661) (lf 1135030259721961526) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812062219) (lf 8925904924) (lf 7010429358823966933006) (lf 1812062219)) (node (lf 34637904994343) (lf 1080987063388209157) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107586579) (lf 131948911968300) (lf 6107586579) (lf 6107586579)) (node (lf 2023651) (lf 8486511192379956658252) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 102263507337260) (lf 91269397528596) (lf 10403111059)) (node (lf 93696104703966975552176150) (lf 1080959575597105180) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711885001) (lf 963865983540707374) (lf 16711885001) (lf 16711885001)) (node (lf 1139548161054703804) (lf 9150666047623862812768) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 33537319477275) (lf 8926216244) (lf 118757591285786) (lf 33537319477275)) (node (lf 12685090993) (lf 1026943867054456860) (lf 12685090993) (lf 12685090993)) (node (lf 9076870068535266394310) (lf 1080966172666970164) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522861) (lf 16846127136) (lf 3522861) (lf 3522861)))) (node (node (node (lf 106501) (lf 3408241) (lf 82472767504396) (lf 106501)) (node (lf 1035923583015338118) (lf 1008919575154917454) (lf 8560145035292481929272) (lf 1035923583015338118)) (node (lf 121509793849541) (lf 8412679154799943008286) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135039063399366860) (lf 7896134307331279798330) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 81000833945388945089052676) (lf 125353251864604) (lf 828740400520101902) (lf 81000833945388945089052676)) (node (lf 7010555477762724118670) (lf 1080990361923141637) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16443449493) (lf 1026932871938015276) (lf 16443449493) (lf 16443449493)) (node (lf 16980582645) (lf 1080977167783510094) (lf 16980582645) (lf 16980582645))) (node (node (lf 84023517546404981246148614) (lf 126450682658821) (lf 7305793440084505690132) (lf 84023517546404981246148614)) (node (lf 34638576050203) (lf 113254932594716) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510272591) (lf 9297996778346138517550) (lf 6510272591) (lf 6510272591)) (node (lf 3211529) (lf 1022408384273760268) (lf 3211529) (lf 3211529))) (node (node (lf 18144022421519) (lf 138546787024901) (lf 1044938474622779424) (lf 18144022421519)) (node (lf 97926681079912863791333380) (lf 86865042833438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205353373736) (lf 1135024762163740724) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473719) (lf 1130506871703568422) (lf 3473719) (lf 3473719)))) (node (node (node (lf 139271) (lf 3473785) (lf 6936714439023520940044) (lf 139271)) (node (lf 11879653541) (lf 1026938369496236037) (lf 108864805060676) (lf 11879653541)) (node (lf 13893197967) (lf 9150611968144450551838) (lf 13893197967) (lf 13893197967)) (node (lf 16040911023) (lf 8486511182484352008250) (lf 16040911023) (lf 16040911023))) (node (node (lf 113811198713999) (lf 86870344499230) (lf 107761669537806) (lf 113811198713999)) (node (lf 16174686383) (lf 963857187447488540) (lf 16174686383) (lf 16174686383)) (node (lf 5839151127) (lf 1080981565829988396) (lf 5839151127) (lf 5839151127)) (node (lf 7986667575) (lf 8486511197877514797142) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410069) (lf 918829990421299246) (lf 6125057705276382412822) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 1116994970222805020) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101296856) (lf 9150548926545760272430) (lf 15101296856) (lf 15101296856)) (node (lf 3227925) (lf 15234875406) (lf 3227925) (lf 3227925))) (node (node (lf 87421577519247) (lf 136348368306230) (lf 8560036937906308562980) (lf 87421577519247)) (node (lf 98531217821732469624815622) (lf 86865042898974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063144) (lf 1008908577555300406) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227973) (lf 12348842040) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384583) (lf 3539327) (lf 8560136003903971360780) (lf 1384583)) (node (lf 12550758539) (lf 125353251864666) (lf 12550758539) (lf 12550758539)) (node (lf 16174915785) (lf 112155286732844) (lf 16174915785) (lf 16174915785)) (node (lf 974965) (lf 8265069198701746569292) (lf 974965) (lf 974965))) (node (node (lf 9731956877) (lf 1080950779503951877) (lf 747678904554356756) (lf 9731956877)) (node (lf 31339638464533) (lf 123151745122332) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 1117019159478976556) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933496) (lf 1080989262411497562) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 50031738740763) (lf 1116988374025961518) (lf 127553416003606) (lf 50031738740763)) (node (lf 34638576148527) (lf 1080977167783411740) (lf 34638576148527) (lf 34638576148527)) (node (lf 130307766132901) (lf 9150620984139798331438) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178785) (lf 16845553686) (lf 3178785) (lf 3178785))) (node (node (lf 10625756950164884619280) (lf 1026922978548154426) (lf 108862657576996) (lf 10625756950164884619280)) (node (lf 5973286981) (lf 1008893184392478750) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 117653784674358) (lf 1958125) (lf 1958125)) (node (lf 3293529) (lf 1022435875957178438) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 6493920523659648335884) (lf 1597573)) (node (lf 125355399856260) (lf 1117004865827602437) (lf 8560136023695180660784) (lf 125355399856260)) (node (lf 13893198019) (lf 8855355976573503766558) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 1117019159478976566) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624254603) (lf 9060139036) (lf 675618011578810382) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 1135030259721961477) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134467) (lf 963872580610506796) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 8855464088253328293964) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 113258623778860) (lf 990893083023835156) (lf 14161240211)) (node (lf 31339772813337) (lf 102258474123292) (lf 31339772813337) (lf 31339772813337)) (node (lf 9150593986187843141784) (lf 1035923578652377134) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 909375) (lf 9150666049822886068324) (lf 909375) (lf 909375))) (node (node (lf 18143888187405) (lf 123154362794036) (lf 846766893925957664) (lf 18143888187405)) (node (lf 12752224432) (lf 1135030259721961500) (lf 12752224432) (lf 12752224432)) (node (lf 1908841) (lf 112156226453556) (lf 1908841) (lf 1908841)) (node (lf 3178801) (lf 2056224) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1155205) (lf 3506545) (lf 6936669403027247153164) (lf 1155205)) (node (lf 3825541159) (lf 1035941170838618117) (lf 118759604551736) (lf 3825541159)) (node (lf 15906611405) (lf 1008893184392773662) (lf 15906611405) (lf 15906611405)) (node (lf 7584211023) (lf 8265105217603160948794) (lf 7584211023) (lf 7584211023))) (node (node (lf 918813498284261508) (lf 131950321729564) (lf 9529720846) (lf 918813498284261508)) (node (lf 8781505959783715618958) (lf 1135033558995271782) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 990910679371776148) (lf 1135019264605519916) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2072821) (lf 9150593980134220103758) (lf 2072821) (lf 2072821))) (node (node (lf 118208171532435) (lf 136347495268357) (lf 108861583835156) (lf 118208171532435)) (node (lf 11584825526706189451290) (lf 125351036895260) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 794655) (lf 8412634127599762243630) (lf 794655) (lf 794655)) (node (lf 3326217) (lf 1022421578413490188) (lf 3326217) (lf 3326217))) (node (node (lf 2214846479) (lf 113258623778870) (lf 120959030247456) (lf 2214846479)) (node (lf 13758931139) (lf 86867458752542) (lf 13758931139) (lf 13758931139)) (node (lf 136905372803303) (lf 131948912263220) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277113) (lf 15235072038) (lf 3277113) (lf 3277113)))) (node (node (node (lf 139269) (lf 3391869) (lf 7010510422517748121612) (lf 139269)) (node (lf 15637815465) (lf 1035945571099918422) (lf 127556637229126) (lf 15637815465)) (node (lf 113813078204559) (lf 9150666011339979096094) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856913457) (lf 8486529196882861523002) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113811198828687) (lf 837756401035460638) (lf 127552879132686) (lf 113811198828687)) (node (lf 1466419) (lf 1035914782559158300) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 126450683035692) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 9150611998930776129622) (lf 2039929) (lf 2039929))) (node (node (lf 5973155865) (lf 963865983540641799) (lf 90170020102166) (lf 5973155865)) (node (lf 68723570860085) (lf 112156226453532) (lf 68723570860085) (lf 68723570860085)) (node (lf 811043) (lf 1035923578652672046) (lf 811043) (lf 811043)) (node (lf 3211543) (lf 1022407285298987028) (lf 3211543) (lf 3211543))) (node (node (lf 855771350710796430) (lf 918836583665713157) (lf 8560081973902582349860) (lf 855771350710796430)) (node (lf 127008023060679) (lf 963857187447668766) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052578913616040) (lf 1116994970222805046) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3227975) (lf 1022435875286089788) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1384581) (lf 8926216199) (lf 990896381021896716) (lf 1384581)) (node (lf 26941055082509) (lf 131948912263173) (lf 26941055082509) (lf 26941055082509)) (node (lf 16175079625) (lf 123151745187884) (lf 16175079625) (lf 16175079625)) (node (lf 974947) (lf 8412679180088710447180) (lf 974947) (lf 974947))) (node (node (lf 1187981) (lf 1116979577059786757) (lf 855765297221861396) (lf 1187981)) (node (lf 93091568025198314593337364) (lf 136347495268380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103972048137830297584074776) (lf 1135043453861691436) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1121530463204868280) (lf 1117019159478976602) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 85232590831888008332066826) (lf 3624304645) (lf 120956614082586) (lf 85232590831888008332066826)) (node (lf 34638307647519) (lf 1008923970718318620) (lf 34638307647519) (lf 34638307647519)) (node (lf 8707908163813707907236) (lf 102258474139700) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293473) (lf 1130506870898262042) (lf 3293473) (lf 3293473))) (node (node (lf 11208532131) (lf 1080966174076698682) (lf 96768163708966) (lf 11208532131)) (node (lf 1646791) (lf 1134993975837900830) (lf 1646791) (lf 1646791)) (node (lf 1941675) (lf 1117010363385823286) (lf 1941675) (lf 1941675)) (node (lf 3440987) (lf 15235481688) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 15571116136) (lf 548869)) (node (lf 12013887651) (lf 927853682350473292) (lf 103365233573926) (lf 12013887651)) (node (lf 15638012101) (lf 8264979101420431556638) (lf 15638012101) (lf 15638012101)) (node (lf 1859787) (lf 131948912263222) (lf 1859787) (lf 1859787))) (node (node (lf 1384601) (lf 86870478536732) (lf 108861046964236) (lf 1384601)) (node (lf 90671650296583557193433100) (lf 138547391594586) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1080987069697327248) (lf 112155286749228) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 13651122103079349665842) (lf 1008918473160212556) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1812127763) (lf 95666437472300) (lf 6125057704176870785044) (lf 1812127763)) (node (lf 34638441930775) (lf 918829986595848220) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384921) (lf 95663551840302) (lf 14564384921) (lf 14564384921)) (node (lf 1711436585663037500) (lf 8486529217773582450784) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 86871821664394) (lf 112155286732805) (lf 96767358402586) (lf 86871821664394)) (node (lf 12819325087) (lf 1135024762163740700) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563847118798918) (lf 126450682740788) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309863) (lf 124805710135328) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3359083) (lf 990873291277369356) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 963883575726948357) (lf 107763951239216) (lf 88859811084653856798556166)) (node (lf 1495254455082893380) (lf 8265069173412979130398) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 7315497005) (lf 918836584605384762) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624369291) (lf 113258623778844) (lf 990874390923231246) (lf 13624369291)) (node (lf 97318524477583) (lf 1080989263820882020) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832787653) (lf 1080966172666970156) (lf 14832787653) (lf 14832787653)) (node (lf 2007157) (lf 8265105228598277226574) (lf 2007157) (lf 2007157))) (node (node (lf 10182728842672787832836) (lf 9060433964) (lf 8560136008302017871892) (lf 10182728842672787832836)) (node (lf 11511308765289616048152) (lf 125351036878876) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101305037) (lf 7896044228741662457902) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 9298276037806919712880) (lf 3293443) (lf 3293443))) (node (node (lf 10478020865789331144716) (lf 126452763508788) (lf 846773490995822624) (lf 10478020865789331144716)) (node (lf 13356277955) (lf 1080990361923141660) (lf 13356277955) (lf 13356277955)) (node (lf 66527500754985) (lf 113255738097716) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375413) (lf 1022421580024102948) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3473779) (lf 855760899175350284) (lf 188423)) (node (lf 3825606697) (lf 1135020364721520718) (lf 108864268189756) (lf 3825606697)) (node (lf 8707854107422429315212) (lf 1134993975838195742) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909391) (lf 1008908577555562554) (lf 909391) (lf 909391))) (node (node (lf 81604190059559036492267526) (lf 138546786828295) (lf 7969741115451901263886) (lf 81604190059559036492267526)) (node (lf 62125695688745) (lf 1135043453861691397) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 1035941170838618156) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 9298276019115222040654) (lf 8121147479) (lf 8121147479))) (node (node (lf 963857191810515078) (lf 95661001654277) (lf 7010456384819777716246) (lf 963857191810515078)) (node (lf 103916399583387) (lf 918836583665713180) (lf 103916399583387) (lf 103916399583387)) (node (lf 712783) (lf 8265069182209072152622) (lf 712783) (lf 712783)) (node (lf 3211535) (lf 16845471756) (lf 3211535) (lf 3211535))) (node (node (lf 34636696870927) (lf 123151745204229) (lf 13288128544) (lf 34636696870927)) (node (lf 15369609413) (lf 783713200071098398) (lf 15369609413) (lf 15369609413)) (node (lf 132506789388489) (lf 1080987063388209204) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473723) (lf 11811971120) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598033) (lf 3539325) (lf 8560081960708442816524) (lf 598033)) (node (lf 3959791659) (lf 1117010364258517078) (lf 3959791659) (lf 3959791659)) (node (lf 13893214353) (lf 837765192095219756) (lf 13893214353) (lf 13893214353)) (node (lf 1657386792527921200) (lf 9150620990736868098106) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1187857) (lf 963857190736281630) (lf 990874391325884436) (lf 1187857)) (node (lf 3691405347) (lf 3490021404) (lf 3691405347) (lf 3691405347)) (node (lf 135804116066455) (lf 1080987063388209196) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775456473) (lf 9298239994716249522262) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563877013) (lf 1008901982968873006) (lf 101165136543766) (lf 14563877013)) (node (lf 68723570810925) (lf 1117004865827602460) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 9150593962542034059310) (lf 1876069) (lf 1876069)) (node (lf 3162395) (lf 1022401787874983958) (lf 3162395) (lf 3162395))) (node (node (lf 855771350710796430) (lf 102260621656069) (lf 101166076067876) (lf 855771350710796430)) (node (lf 7896134315035445444742) (lf 1116979577059967006) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909411) (lf 1008918473160097846) (lf 909411) (lf 909411)) (node (lf 3457357) (lf 16845865020) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548875) (lf 3424613) (lf 6493893502061884063756) (lf 548875)) (node (lf 29140078370853) (lf 112156226453511) (lf 104464745218086) (lf 29140078370853)) (node (lf 1663051) (lf 9297996769550045495326) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 1035951066443415606) (lf 1663147) (lf 1663147))) (node (node (lf 1138699) (lf 95666437472284) (lf 127552744914956) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 1035951066443415557) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107619411) (lf 123151745204268) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 1117004865827717196) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 3624239109) (lf 90169885884436) (lf 10403094675)) (node (lf 65424633159703) (lf 1008901980485435420) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272265) (lf 837765192095285294) (lf 15101272265) (lf 15101272265)) (node (lf 139104664395965) (lf 8855473106447699329120) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 837756402512576650) (lf 117656670355508) (lf 104463939911706) (lf 837756402512576650)) (node (lf 12819341497) (lf 131948912263196) (lf 12819341497) (lf 12819341497)) (node (lf 128108608413863) (lf 1008908577555300404) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440941) (lf 138001326243872) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597603) (lf 3539307) (lf 6124994649384040972300) (lf 1597603)) (node (lf 8486285992611741450374) (lf 113255738097669) (lf 127555160834096) (lf 8486285992611741450374)) (node (lf 1495254455082844172) (lf 9298086841542593069086) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16980484325) (lf 8855355991966666555450) (lf 16980484325) (lf 16980484325))) (node (node (lf 42333143965709) (lf 9060433948) (lf 84671925010446) (lf 42333143965709)) (node (lf 105015105904807) (lf 1135032458745249797) (lf 105015105904807) (lf 105015105904807)) (node (lf 14832836757) (lf 963882476215304236) (lf 14832836757) (lf 14832836757)) (node (lf 8389566565) (lf 9298122896727891165262) (lf 8389566565) (lf 8389566565))) (node (node (lf 47832447049751) (lf 125351036813317) (lf 990896381558767636) (lf 47832447049751)) (node (lf 1531963) (lf 138546787024924) (lf 1531963) (lf 1531963)) (node (lf 138553499295948) (lf 8486340039101441851438) (lf 138553499295948) (lf 138553499295948)) (node (lf 3514795) (lf 1022401787203895308) (lf 3514795) (lf 3514795))) (node (node (lf 18144022454287) (lf 136347495333893) (lf 12348489760) (lf 18144022454287)) (node (lf 8338874188302428700867) (lf 1135039055815114780) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642313) (lf 1035945568885194804) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359031) (lf 16845668388) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1237127) (lf 3408249) (lf 9395503116) (lf 1237127)) (node (lf 11879653543) (lf 117656804606038) (lf 127555966140476) (lf 11879653543)) (node (lf 5302181903) (lf 9150593953745941037086) (lf 5302181903) (lf 5302181903)) (node (lf 16175194319) (lf 1116994970223067194) (lf 16175194319) (lf 16175194319))) (node (node (lf 96216999387275) (lf 783713205506916382) (lf 103363622961166) (lf 96216999387275)) (node (lf 11216124826914660876304) (lf 86865042718748) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5973401623) (lf 1008923970718318636) (lf 5973401623) (lf 5973401623)) (node (lf 974903) (lf 1117010363385856086) (lf 974903) (lf 974903))) (node (node (lf 3825410071) (lf 95666571755566) (lf 855766396733489174) (lf 3825410071)) (node (lf 9224227824150620029082) (lf 1008908577555300380) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288929) (lf 8412679163596036030510) (lf 6510288929) (lf 6510288929)) (node (lf 3326223) (lf 124804099473422) (lf 3326223) (lf 3326223))) (node (node (lf 2080563215) (lf 126452763508790) (lf 15570108448) (lf 2080563215)) (node (lf 56630687948871) (lf 8264925058224903012382) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803273) (lf 1117024657037197364) (lf 136905372803273) (lf 136905372803273)) (node (lf 3350935) (lf 1130506872911527992) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1106053) (lf 3441023) (lf 101164465455116) (lf 1106053)) (node (lf 12550791339) (lf 1135024762902249558) (lf 12550791339) (lf 12550791339)) (node (lf 15101190289) (lf 1135002771930857516) (lf 15101190289) (lf 15101190289)) (node (lf 16175177905) (lf 9298276008120105762874) (lf 16175177905) (lf 16175177905))) (node (node (lf 2214731789) (lf 1026907585385365534) (lf 6936669407425293664276) (lf 2214731789)) (node (lf 31339638579237) (lf 113254932512796) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076770979996205891734) (lf 1080989262411497516) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641107641) (lf 1117015860944044122) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 32437673631771) (lf 1035923578652311557) (lf 108861718052886) (lf 32437673631771)) (node (lf 16980091067) (lf 1008919572671741980) (lf 16980091067) (lf 16980091067)) (node (lf 107598382910851810972958756) (lf 9150611976940543574062) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3473693) (lf 1022435872735952918) (lf 3473693) (lf 3473693))) (node (node (lf 87046200935750735069642768) (lf 1008908580038639674) (lf 8560145024297365651492) (lf 87046200935750735069642768)) (node (lf 4899528773) (lf 927828389891850270) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 963883575726948406) (lf 811051) (lf 811051)) (node (lf 3211609) (lf 124809335308356) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1138821) (lf 3359079) (lf 5682263784414951669772) (lf 1138821)) (node (lf 92370051022980) (lf 1026932874152804428) (lf 6936804530807277813808) (lf 92370051022980)) (node (lf 13893214411) (lf 8265060166213724373022) (lf 13893214411) (lf 13893214411)) (node (lf 8389533805) (lf 1035953265466703926) (lf 8389533805) (lf 8389533805))) (node (node (lf 9597722763) (lf 3489890311) (lf 7969660050658608447502) (lf 9597722763)) (node (lf 26941189316623) (lf 1080987064797626464) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761491) (lf 136347495350316) (lf 1761491) (lf 1761491)) (node (lf 2023635) (lf 8855446073854818779212) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 112155286667269) (lf 6936768486617095995412) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 1116988373152940060) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711884953) (lf 95663551856686) (lf 16711884953) (lf 16711884953)) (node (lf 1139548161054572732) (lf 9298240000213807661152) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15944730714125) (lf 9060433972) (lf 14765211674) (lf 15944730714125)) (node (lf 104466222612656) (lf 1035951066443415580) (lf 104466222612656) (lf 104466222612656)) (node (lf 9076870068535266394278) (lf 1135009369000722484) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408175) (lf 127558583386144) (lf 3408175) (lf 3408175)))) (node (node (node (lf 172037) (lf 3441009) (lf 693631310576697356) (lf 172037)) (node (lf 1384489) (lf 1008919575289135182) (lf 104465953177656) (lf 1384489)) (node (lf 14832738501) (lf 8855401012569777553438) (lf 14832738501) (lf 14832738501)) (node (lf 1957999) (lf 927843783860142138) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 126450682527749) (lf 855761998686978062) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 1117019160351539302) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832672917) (lf 1035940071326973996) (lf 14832672917) (lf 14832672917)) (node (lf 16712114405) (lf 1117005965339344974) (lf 16712114405) (lf 16712114405))) (node (node (lf 84023517546408279848181766) (lf 126452763508780) (lf 990899680093700116) (lf 84023517546408279848181766)) (node (lf 11584834534455804051498) (lf 117653515976732) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 794711) (lf 7896125293534955274286) (lf 794711) (lf 794711)) (node (lf 3227913) (lf 1022418279878557708) (lf 3227913) (lf 3227913))) (node (node (lf 34636831121431) (lf 138547391594548) (lf 12616957984) (lf 34636831121431)) (node (lf 11953940559313576148996) (lf 837756396002181150) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789404901) (lf 123151745499188) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522871) (lf 1022425978204897318) (lf 3522871) (lf 3522871)))) (node (node (node (lf 204807) (lf 3187075) (lf 7010501415318493364236) (lf 204807)) (node (lf 12416524453) (lf 1026938371710943318) (lf 14765555780) (lf 12416524453)) (node (lf 16040714439) (lf 9298185920734395400222) (lf 16040714439) (lf 16040714439)) (node (lf 16040714415) (lf 8855446063959214129210) (lf 16040714415) (lf 16040714415))) (node (node (lf 96217938911371) (lf 86865042718725) (lf 108861181181966) (lf 96217938911371)) (node (lf 16174686377) (lf 86867458637852) (lf 16174686377) (lf 16174686377)) (node (lf 47834326425623) (lf 1135024762163740716) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 8855446079352376918102) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972893717) (lf 927837189676056622) (lf 6493992586751244533782) (lf 5972893717)) (node (lf 1548349) (lf 1135009369000722460) (lf 1548349) (lf 1548349)) (node (lf 827491) (lf 9298122879135705120814) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 16845488142) (lf 3277077) (lf 3277077))) (node (node (lf 105014032031895) (lf 138546787041285) (lf 91270471270436) (lf 105014032031895)) (node (lf 98531217821735768226848774) (lf 837756396002246686) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8855486620552901755048) (lf 1026922976333217846) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342661) (lf 15235219512) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646727) (lf 9060122629) (lf 103363488743436) (lf 1646727)) (node (lf 837765199679471754) (lf 125353386082394) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16175079629) (lf 113254932578348) (lf 16175079629) (lf 16175079629)) (node (lf 958563) (lf 8855365009061525962828) (lf 958563) (lf 958563))) (node (node (lf 11879456911) (lf 1080950780913909790) (lf 792714901499150356) (lf 11879456911)) (node (lf 33538661720085) (lf 125351036813340) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 1135033558256893996) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521802424) (lf 1117018059967332442) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 50031738707987) (lf 1135002771930857477) (lf 792718200034033690) (lf 50031738707987)) (node (lf 4228341815) (lf 1117005965339246620) (lf 4228341815) (lf 4228341815)) (node (lf 128108474179749) (lf 9298194936729743179822) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211553) (lf 124804904779802) (lf 3211553) (lf 3211553))) (node (node (lf 10625756950164750401552) (lf 1026922978682372154) (lf 14765293604) (lf 10625756950164750401552)) (node (lf 7047028805) (lf 1026907583170396190) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 1008923970718318646) (lf 1941731) (lf 1941731)) (node (lf 3342681) (lf 15235334214) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138823) (lf 3539303) (lf 6936642381429482881036) (lf 1138823)) (node (lf 125355601207428) (lf 1117004866700378188) (lf 103365904662576) (lf 125355601207428)) (node (lf 13893197963) (lf 9150503881753393463326) (lf 13893197963) (lf 13893197963)) (node (lf 7315693645) (lf 1117024657037197366) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403045515) (lf 102258473926661) (lf 6051207674188580175886) (lf 10403045515)) (node (lf 91277957943849737030778894) (lf 1135030260326170720) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 102260621656108) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 9150611993433217990732) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 117656670355500) (lf 8560117993903508357140) (lf 1220629)) (node (lf 66524279136309) (lf 113254932578332) (lf 66524279136309) (lf 66524279136309)) (node (lf 6107586635) (lf 1080959575597170734) (lf 6107586635) (lf 6107586635)) (node (lf 210014640652350) (lf 9298240002412830916708) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 33537319477269) (lf 125351036878853) (lf 855774093314916384) (lf 33537319477269)) (node (lf 12752191664) (lf 1035953265466703900) (lf 12752191664) (lf 12752191664)) (node (lf 62129454243941) (lf 1008918473160097844) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211569) (lf 1022408385884373028) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1220741) (lf 3539313) (lf 990876589812301836) (lf 1220741)) (node (lf 7046766631) (lf 1080977169192976462) (lf 14765457464) (lf 7046766631)) (node (lf 14832738445) (lf 1026907583170691102) (lf 14832738445) (lf 14832738445)) (node (lf 7584210991) (lf 8486466146488078221370) (lf 7584210991) (lf 7584210991))) (node (node (lf 112159649513604) (lf 136347495137285) (lf 6125057700878335901710) (lf 112159649513604)) (node (lf 8781505959233624260750) (lf 1117024657909678192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269854691476) (lf 963883575726948396) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2007269) (lf 9298167932724164952142) (lf 2007269) (lf 2007269))) (node (node (lf 711652314142883974) (lf 136348368306220) (lf 118757188632596) (lf 711652314142883974)) (node (lf 11584834533905444192282) (lf 126450682740764) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6107619407) (lf 8486421103894734667822) (lf 6107619407) (lf 6107619407)) (node (lf 3195149) (lf 1022425976460066828) (lf 3195149) (lf 3195149))) (node (node (lf 4228128799) (lf 117653515976709) (lf 1044939574134423584) (lf 4228128799)) (node (lf 125907840311491) (lf 1008893184392396830) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789404873) (lf 136347495645236) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309881) (lf 16845684774) (lf 3309881) (lf 3309881)))) (node (node (node (lf 204805) (lf 3416479) (lf 7231871351402665394188) (lf 204805)) (node (lf 15637881001) (lf 1080981565829988357) (lf 14765719640) (lf 15637881001)) (node (lf 131405532684431) (lf 9298239963929923944478) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657386792662171752) (lf 8855464078357723643962) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 6420178585566483398790) (lf 837756401169678366) (lf 675621310113693716) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 1080950779503951900) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 131948912263212) (lf 135804250415303) (lf 135804250415303)) (node (lf 66527500640313) (lf 8855473100950141190230) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268893333) (lf 963865986829303854) (lf 990883187553255446) (lf 10268893333)) (node (lf 33539064438813) (lf 1008918473160097820) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876195) (lf 1080959575597465646) (lf 1876195) (lf 1876195)) (node (lf 3227927) (lf 1022418280415428628) (lf 3227927) (lf 3227927))) (node (node (lf 87421510402190) (lf 918836587491065914) (lf 96768029491236) (lf 87421510402190)) (node (lf 118211393151171) (lf 86867458818078) (lf 118211393151171) (lf 118211393151171)) (node (lf 909421) (lf 1135009369000722486) (lf 909421) (lf 909421)) (node (lf 3260743) (lf 1130522266342981692) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646725) (lf 125353386082309) (lf 8560145011103226118156) (lf 1646725)) (node (lf 33538393350157) (lf 131950321729626) (lf 33538393350157) (lf 33538393350157)) (node (lf 16175079569) (lf 125351036878892) (lf 16175079569) (lf 16175079569)) (node (lf 974899) (lf 8486466156383682871372) (lf 974899) (lf 974899))) (node (node (lf 1450129) (lf 1116979577932939294) (lf 972858889278324756) (lf 1450129)) (node (lf 93091568007182266614972436) (lf 138546786959388) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12691900407449987383320) (lf 95661135921198) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2072827) (lf 1135033558256894042) (lf 2072827) (lf 2072827))) (node (node (lf 85232590957989897410068490) (lf 8925921332) (lf 10335027226) (lf 85232590957989897410068490)) (node (lf 4228309039) (lf 1026938369496236060) (lf 4228309039) (lf 4228309039)) (node (lf 9003056068993060733092) (lf 112155286749236) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195173) (lf 1022435873004388378) (lf 3195173) (lf 3195173))) (node (node (lf 11476967587) (lf 1116994970222804997) (lf 7010591501604692099110) (lf 11476967587)) (node (lf 14564270279) (lf 7527109338470707314718) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 1135024762163740726) (lf 1958115) (lf 1958115)) (node (lf 3473755) (lf 16846094424) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 16846225512) (lf 90119)) (node (lf 8338730055520019054755) (lf 963882479369502796) (lf 7231979452087373643814) (lf 8338730055520019054755)) (node (lf 1777865) (lf 8486340030305348829214) (lf 1777865) (lf 1777865)) (node (lf 1859755) (lf 136347495645238) (lf 1859755) (lf 1859755))) (node (node (lf 1646745) (lf 2953019397) (lf 118756651761676) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 138547525812314) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1080987069697294480) (lf 113254932594732) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2023669) (lf 1026932871938129996) (lf 2023669) (lf 2023669))) (node (node (lf 3422740499) (lf 3490021381) (lf 6936714443421567451156) (lf 3422740499)) (node (lf 31339772698647) (lf 927837185984806940) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930391) (lf 1008901980485484590) (lf 136904298930391) (lf 136904298930391)) (node (lf 208915598835772) (lf 8855464099248444571744) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 102265185853586) (lf 112159112134708) (lf 101165404979226) (lf 102265185853586)) (node (lf 12819226783) (lf 123151745499164) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563847118798886) (lf 138546787041332) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326247) (lf 124806381305888) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3391851) (lf 8559955859918876213260) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 963883578881130574) (lf 108863462883376) (lf 88859811120682653817520134)) (node (lf 1495237412451287052) (lf 8412643126002923978782) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177957) (lf 8265060181606887161914) (lf 16175177957) (lf 16175177957))) (node (node (lf 7453250302387237781643) (lf 117656804573212) (lf 82472901722126) (lf 7453250302387237781643)) (node (lf 105015240155279) (lf 1117018059967332357) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832787605) (lf 1116994970222805036) (lf 14832787605) (lf 14832787605)) (node (lf 8389599349) (lf 8412679181188222074958) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182836931263069331460) (lf 123151745122309) (lf 103364025614356) (lf 10182836931263069331460)) (node (lf 16711622825) (lf 126450682724380) (lf 16711622825) (lf 16711622825)) (node (lf 16980386013) (lf 837765194242801710) (lf 16980386013) (lf 16980386013)) (node (lf 3326211) (lf 1022395190134030348) (lf 3326211) (lf 3326211))) (node (node (lf 10478020867438799912972) (lf 126452897726516) (lf 11811553312) (lf 10478020867438799912972)) (node (lf 13624713411) (lf 1117019159478976540) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642341) (lf 1035941170838618164) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 124809335046180) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3539315) (lf 972854491231813644) (lf 319495)) (node (lf 7046832169) (lf 1135020364855738446) (lf 118759872987196) (lf 7046832169)) (node (lf 1695823) (lf 8412724190796216795166) (lf 1695823) (lf 1695823)) (node (lf 909359) (lf 1026922976333479994) (lf 909359) (lf 909359))) (node (node (lf 81605370651179753903570950) (lf 138547525812252) (lf 91268994875406) (lf 81605370651179753903570950)) (node (lf 62125695672361) (lf 1135043454465704056) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973401683) (lf 1080977167783411756) (lf 5973401683) (lf 5973401683)) (node (lf 8121147447) (lf 1008923970718351446) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253401) (lf 95666437521454) (lf 84672461881366) (lf 1253401)) (node (lf 105015911276699) (lf 927843783054671900) (lf 105015911276699) (lf 105015911276699)) (node (lf 712735) (lf 9298086850338686091310) (lf 712735) (lf 712735)) (node (lf 3244303) (lf 1022399588314824718) (lf 3244303) (lf 3244303))) (node (node (lf 2080595983) (lf 123154228576310) (lf 14496235552) (lf 2080595983)) (node (lf 8412634141899923931268) (lf 6862972508620426952734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789388457) (lf 1117015860944044084) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506491) (lf 15235153968) (lf 3506491) (lf 3506491)))) (node (node (node (lf 335897) (lf 3359103) (lf 96766418878476) (lf 335897)) (node (lf 3020251147) (lf 1117010364392734806) (lf 3020251147) (lf 3020251147)) (node (lf 15101190345) (lf 918829986595848236) (lf 15101190345) (lf 15101190345)) (node (lf 16175194345) (lf 9298194943326812946490) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140973581) (lf 86870344810526) (lf 82473304375316) (lf 1140973581)) (node (lf 12550824099) (lf 3624239132) (lf 12550824099) (lf 12550824099)) (node (lf 1108004270019068102) (lf 1117015860944044076) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905775456441) (lf 9298276023513268551766) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14564139161) (lf 1008901983103090734) (lf 103364159832086) (lf 14564139161)) (node (lf 68723570810909) (lf 1135019264605519900) (lf 68723570810909) (lf 68723570810909)) (node (lf 57731139018789) (lf 9298167915131978907694) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277083) (lf 124804636344342) (lf 3277083) (lf 3277083))) (node (node (lf 53328528793629) (lf 102263507599418) (lf 7010609514903689986084) (lf 53328528793629)) (node (lf 8486430125394151096454) (lf 1134993975837884446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909387) (lf 1026932871938015286) (lf 909387) (lf 909387)) (node (lf 3490125) (lf 1044959920871243838) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286739) (lf 3457381) (lf 7010402336126691033100) (lf 286739)) (node (lf 55528894308389) (lf 1008918473160097797) (lf 108862791794726) (lf 55528894308389)) (node (lf 5302231115) (lf 7600977379558972555294) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023323630321834) (lf 1080987063388209206) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1006739467) (lf 95666571690012) (lf 666610812324053006) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 1035951068523839584) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5839151171) (lf 125351036895276) (lf 5839151171) (lf 5839151171)) (node (lf 2007219) (lf 1135019264605634636) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 8925921324) (lf 7010510426915794632724) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 1026916379263352860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711950553) (lf 918829986595913774) (lf 16711950553) (lf 16711950553)) (node (lf 139104127525053) (lf 9150621011627589025888) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 18143888236565) (lf 117656804573236) (lf 990899680496353306) (lf 18143888236565)) (node (lf 12819341489) (lf 136347495645212) (lf 12819341489) (lf 12819341489)) (node (lf 131407143297191) (lf 1026922976333217844) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457325) (lf 124807857881120) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7010438364923710062604) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 113258623877198) (lf 103366441533496) (lf 1035920284480454790)) (node (lf 14832738507) (lf 963857187716382750) (lf 14832738507) (lf 14832738507)) (node (lf 15906676941) (lf 9150503897146556252218) (lf 15906676941) (lf 15906676941))) (node (node (lf 42334217805837) (lf 123151744991237) (lf 747675606019473422) (lf 42334217805837)) (node (lf 96218744414351) (lf 1135032459349426276) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443449541) (lf 112156226453548) (lf 16443449541) (lf 16443449541)) (node (lf 8389566517) (lf 1008919572671840334) (lf 8389566517) (lf 8389566517))) (node (node (lf 84022336846697872777953286) (lf 125353251864620) (lf 8560145015501272629268) (lf 84022336846697872777953286)) (node (lf 34638710399019) (lf 102258474139676) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510305367) (lf 8855274920576303972398) (lf 6510305367) (lf 6510305367)) (node (lf 3383707) (lf 124803965255692) (lf 3383707) (lf 3383707))) (node (node (lf 34636831121435) (lf 136348368306228) (lf 855787287454646304) (lf 34636831121435)) (node (lf 1613893) (lf 1135043453861691420) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 1080981565829988404) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408183) (lf 1022418281623388198) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1368199) (lf 3424633) (lf 6125057699778824273932) (lf 1368199)) (node (lf 12416524455) (lf 1008923973201428566) (lf 14765506622) (lf 12416524455)) (node (lf 12322920480632667160590) (lf 9298167906335885885470) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194287) (lf 1135009369000984634) (lf 16175194287) (lf 16175194287))) (node (node (lf 96217938927759) (lf 783713205641134110) (lf 8560145012202737745934) (lf 96217938927759)) (node (lf 11879702697) (lf 837756396002066460) (lf 11879702697) (lf 11879702697)) (node (lf 48934106488855) (lf 1026938369496236076) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 1135024762163773526) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893719) (lf 837765197128482862) (lf 120956345647126) (lf 5972893719)) (node (lf 9224227824150619963546) (lf 1026922976333217820) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 193520556769312) (lf 8486466139891008454702) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178773) (lf 137998239006734) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 126452897726518) (lf 7010510435711887654948) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 9150368773764572102686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803241) (lf 918836583665713206) (lf 136905372803241) (lf 136905372803241)) (node (lf 3547567) (lf 1022435875017654328) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187975) (lf 3473791) (lf 7010609501709550452748) (lf 1187975)) (node (lf 11745452171) (lf 123154228576346) (lf 11745452171) (lf 11745452171)) (node (lf 16174932113) (lf 3624304684) (lf 16174932113) (lf 16174932113)) (node (lf 16175145137) (lf 7896134317226884448332) (lf 16175145137) (lf 16175145137))) (node (node (lf 3288473613) (lf 1035914782559158277) (lf 990876590349172756) (lf 3288473613)) (node (lf 33538930286629) (lf 117653515894812) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108004270018969750) (lf 1117018059967332396) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136904835801273) (lf 1135030259721961562) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 50029859676187) (lf 1035923580733145134) (lf 118757322850326) (lf 50029859676187)) (node (lf 16912982202) (lf 1026933971449659420) (lf 16912982202) (lf 16912982202)) (node (lf 107598678076771388835266596) (lf 9298185929530488422446) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490077) (lf 10067140630) (lf 3490077) (lf 3490077))) (node (node (lf 10625756950164884652056) (lf 1008908580172857402) (lf 104464611000356) (lf 10625756950164884652056)) (node (lf 5973286983) (lf 963857187447685150) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 113255738097718) (lf 614443) (lf 614443)) (node (lf 3227993) (lf 15235317828) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 666609712812425228) (lf 1204357)) (node (lf 1026913085091496068) (lf 1035940071326973957) (lf 7231952435987167510576) (lf 1026913085091496068)) (node (lf 13758980291) (lf 8412634118803669221406) (lf 13758980291) (lf 13758980291)) (node (lf 7584194637) (lf 1117018059967332406) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403029131) (lf 9060122652) (lf 81373390077966) (lf 10403029131)) (node (lf 34637904994319) (lf 1117015861816655968) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728707) (lf 138546787041324) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 9150593979034708475980) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 112159112134700) (lf 96766955749396) (lf 14161207443)) (node (lf 1515577) (lf 1135002771930857500) (lf 1515577) (lf 1515577)) (node (lf 136904298930377) (lf 1008901980485500974) (lf 136904298930377) (lf 136904298930377)) (node (lf 1139548160517701820) (lf 9298276029010826690656) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 33537051025429) (lf 123151745187845) (lf 127553684439066) (lf 33537051025429)) (node (lf 104466222612656) (lf 1080987063388209180) (lf 104466222612656) (lf 104466222612656)) (node (lf 9076843046387410583718) (lf 927853678659469364) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440943) (lf 811040) (lf 3440943) (lf 3440943)))) (node (node (node (lf 303109) (lf 3457393) (lf 6125012663782550487052) (lf 303109)) (node (lf 2751782949) (lf 1026933971449659397) (lf 107764488110136) (lf 2751782949)) (node (lf 15906480325) (lf 9150548917749667250206) (lf 15906480325) (lf 15906480325)) (node (lf 7584211047) (lf 8486430117691059191866) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000834017453136398098436) (lf 126452897726492) (lf 972855590743441422) (lf 81000834017453136398098436)) (node (lf 8781442908838841073806) (lf 1135033558256893957) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443285653) (lf 1080976068271767596) (lf 16443285653) (lf 16443285653)) (node (lf 2040053) (lf 1135020364117262414) (lf 2040053) (lf 2040053))) (node (node (lf 118207768879251) (lf 126452897726508) (lf 8560172037099036901396) (lf 118207768879251)) (node (lf 11584834534455804051482) (lf 6040240156) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 794703) (lf 918829987535618094) (lf 794703) (lf 794703)) (node (lf 3260681) (lf 1022420478901846028) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 102263507337270) (lf 882809985133166624) (lf 2214846487)) (node (lf 11953940561512800755716) (lf 918821190502809630) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136904835916005) (lf 125351037190196) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178809) (lf 1022435873809694758) (lf 3178809) (lf 3178809)))) (node (node (node (lf 335879) (lf 3219847) (lf 990882087370522636) (lf 335879)) (node (lf 15637749925) (lf 1026938371845161046) (lf 127556503011396) (lf 15637749925)) (node (lf 13893165199) (lf 9150620975343705309214) (lf 13893165199) (lf 13893165199)) (node (lf 1080995317645164718) (lf 9150593969139103825978) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 113810124955787) (lf 86870344515614) (lf 118756785979406) (lf 113810124955787)) (node (lf 16174686353) (lf 1008893184392282140) (lf 16174686353) (lf 16174686353)) (node (lf 5839052823) (lf 123151745499180) (lf 5839052823) (lf 5839052823)) (node (lf 16712130775) (lf 9150593984532266614870) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825475609) (lf 963865983540641797) (lf 6936714444521079078934) (lf 3825475609)) (node (lf 33539064504365) (lf 927853678659469340) (lf 33539064504365) (lf 33539064504365)) (node (lf 843875) (lf 1008901980485795886) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 1022401787740766228) (lf 3293461) (lf 3293461))) (node (node (lf 105014032031887) (lf 138547391594550) (lf 6789194542823244169252) (lf 105014032031887)) (node (lf 118210990497987) (lf 918821190502875166) (lf 118210990497987) (lf 118210990497987)) (node (lf 9150634525732254580904) (lf 1035930175722176566) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162439) (lf 16845832248) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1187973) (lf 113258757996549) (lf 7231979437793722482700) (lf 1187973)) (node (lf 26941055131685) (lf 126450683035653) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101173905) (lf 117653515960364) (lf 15101173905) (lf 15101173905)) (node (lf 958547) (lf 963882476483821644) (lf 958547) (lf 958547))) (node (node (lf 1187983) (lf 1080950779503951879) (lf 828743699054985236) (lf 1187983)) (node (lf 93089501971846011145191444) (lf 126450682658844) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12691792317210438467608) (lf 1117024657037197356) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9187586568371679461560) (lf 1135032458745249882) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 50031738707979) (lf 1135002772535476270) (lf 846761396367786010) (lf 50031738707979)) (node (lf 4228341807) (lf 1135020364117164060) (lf 4228341807) (lf 4228341807)) (node (lf 9003074085041039229124) (lf 9150666020136072118318) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244321) (lf 137999044313114) (lf 3244321) (lf 3244321))) (node (node (lf 1335331) (lf 1035930177802911802) (lf 127554355527716) (lf 1335331)) (node (lf 7047159881) (lf 1080950779504148510) (lf 7047159881) (lf 7047159881)) (node (lf 2056429) (lf 1035945568885194806) (lf 2056429) (lf 2056429)) (node (lf 3359067) (lf 16845946950) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 7010429357724455305228) (lf 1204359)) (node (lf 1368103) (lf 1135019264605519877) (lf 7231979457584931782704) (lf 1368103)) (node (lf 927853687049044106) (lf 9298077834343338311710) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693613) (lf 1135043453861691446) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476787339) (lf 102263507337244) (lf 6124994650483552600078) (lf 11476787339)) (node (lf 105015240155307) (lf 1035953265466703877) (lf 105015240155307) (lf 105015240155307)) (node (lf 14832836819) (lf 1008908577555300396) (lf 14832836819) (lf 14832836819)) (node (lf 1859763) (lf 8855473095452583051340) (lf 1859763) (lf 1859763))) (node (node (lf 29139004465171) (lf 117656804573228) (lf 101165002326036) (lf 29139004465171)) (node (lf 66524279119913) (lf 117653515960348) (lf 66524279119913) (lf 66524279119913)) (node (lf 6107586587) (lf 1116988373153005614) (lf 6107586587) (lf 6107586587)) (node (lf 3162371) (lf 9298276031209849946212) (lf 3162371) (lf 3162371))) (node (node (lf 33537319477261) (lf 125353251864628) (lf 11006148640) (lf 33537319477261)) (node (lf 12617973936) (lf 1080989262411497500) (lf 12617973936) (lf 12617973936)) (node (lf 66527500755045) (lf 1080976068271767604) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244337) (lf 1022413883442593828) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1351813) (lf 3359091) (lf 84671790792716) (lf 1351813)) (node (lf 3288670245) (lf 1080977169327194190) (lf 127555697705016) (lf 3288670245)) (node (lf 15906480269) (lf 1035914782559649822) (lf 15906480269) (lf 15906480269)) (node (lf 909415) (lf 8855401027962940342330) (lf 909415) (lf 909415))) (node (node (lf 112159850864772) (lf 136348368306204) (lf 7010501416418004992014) (lf 112159850864772)) (node (lf 1450033) (lf 1117024658043895920) (lf 1450033) (lf 1450033)) (node (lf 1098997070428668052) (lf 113255738097708) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023543) (lf 9298194954321929224270) (lf 2023543) (lf 2023543))) (node (node (lf 7895918115861830975622) (lf 138546786959365) (lf 14765162516) (lf 7895918115861830975622)) (node (lf 105016045559979) (lf 131948911968284) (lf 105016045559979) (lf 105016045559979)) (node (lf 745559) (lf 8855355985369596788782) (lf 745559) (lf 745559)) (node (lf 3244301) (lf 1044959917515800588) (lf 3244301) (lf 3244301))) (node (node (lf 17044242358287) (lf 117656670355510) (lf 12751192096) (lf 17044242358287)) (node (lf 15369543875) (lf 1035914782559272990) (lf 15369543875) (lf 15369543875)) (node (lf 132506789404841) (lf 138546787336244) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359035) (lf 1022418282294476848) (lf 3359035) (lf 3359035)))) (node (node (node (lf 335877) (lf 3441021) (lf 91268860657676) (lf 335877)) (node (lf 1400875) (lf 1080981567239487574) (lf 127557845188696) (lf 1400875)) (node (lf 1071970524325265550) (lf 9298275992726942973982) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488510992432) (lf 9150611983537613340730) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7600770206283894702214) (lf 963857187447488517) (lf 6051207677487115059220) (lf 7600770206283894702214)) (node (lf 3959857203) (lf 1116979577059786780) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 136347495645228) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164312) (lf 9150621006130030886998) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416393367) (lf 95663551791109) (lf 91269531746326) (lf 12416393367)) (node (lf 68723570860077) (lf 1026932871938015260) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892579) (lf 1116988373153300526) (lf 1892579) (lf 1892579)) (node (lf 3277079) (lf 1022420479438716948) (lf 3277079) (lf 3277079))) (node (node (lf 104464276209814) (lf 927843786745823290) (lf 6936804524210208047140) (lf 104464276209814)) (node (lf 127007486173379) (lf 1008893184392462366) (lf 127007486173379) (lf 127007486173379)) (node (lf 893027) (lf 927853678659469366) (lf 893027) (lf 893027)) (node (lf 3342663) (lf 124809335242812) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1253521) (lf 138547525812229) (lf 104463000387596) (lf 1253521)) (node (lf 59926672416781) (lf 136347495645189) (lf 59926672416781) (lf 59926672416781)) (node (lf 1080987069697327304) (lf 131948911951916) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 811091) (lf 8855401037858544992332) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 1116979577059786759) (lf 120956211429396) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 95661001654300) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101272279) (lf 837765192095268910) (lf 15101272279) (lf 15101272279)) (node (lf 2056379) (lf 1117024657037197402) (lf 2056379) (lf 2056379))) (node (node (lf 102815008776339) (lf 9060139060) (lf 6936714446720102334490) (lf 102815008776339)) (node (lf 4228309023) (lf 1035945568885194780) (lf 4228309023) (lf 4228309023)) (node (lf 9003074083391570215076) (lf 117653515976756) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227941) (lf 138003474497562) (lf 3227941) (lf 3227941))) (node (node (lf 12013838499) (lf 1135009369000722437) (lf 990893084231794726) (lf 12013838499)) (node (lf 15638012103) (lf 7600896314765679738910) (lf 15638012103) (lf 15638012103)) (node (lf 2056431) (lf 123151745499190) (lf 2056431) (lf 2056431)) (node (lf 3490139) (lf 127558584336488) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p33098 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dcc1838fbc856f273c6e593830d221a244a686f50cde0adc94f495da69e1d7215bcffd1f921a6c348860b0bfe0134025804f00a23dcc7aa8fbd056e3fdc2768295099e25729c3c7ed0ea3215c3a8538388fa11e49c1538586b6327a9c1c52d20054e0677b8732929b253423e846f0a064dda9bfc2cb018a1d2e3d188030e952536377866f0b9e2532526ca2b0a8229324a6c515011617fc025860b009e0adc0268fd71f923dcc7aa8fbd060e0a544a6537d81fe04c29bbd37726f714c429f85411d494dde9bb93799d5e151476353778a6a14dc75152c982c204f24fac9f51ddd1cf6964873ca6eb0fa422f53738a324dc623e808aa6df33842a08cc8a6db0b7c1718d86a6d721b49b4c8510f61210e42888430d091fbe42487eea6cf1dcc3a1c8550e854d663f7934f90921dda7f8cff1269e3b3a7f8c53f0a8a3ada77bc8570e7927d629f8ed8939f27d46e586990d2217fc34486710de64da412c80fd139e3fc404592bb00a2165477b8aba939f273c7f8c03f0082401c7d685671fe12ac61af835b1211273e07e86890d221bcc12c93690d3217fc37f808b25760084028859507260e445588ef713f2269c4e7893704220d6c1ba91e69def401c7de85831fed27d66e586990d2217fc344936b13ea170c33885770de615e412c80fd0082022c0108ab184b208524facdcb0bfe27d455882590b9e19c26e5c6910d12173463ec4070de12ac69b593590dfe2ac47f28c7d26ce363a63ec35b18f92ac677b8aaf1562022c23e85311e1527d69b593590d221a2437985cd1fca27d463e835706b633c24fac6ff13ea0e7a63ecc7d1b954dae9ac86910dfe1a249b485c31fca0ca437a8fd702ca3d8c1788dcb1b1e31f61af8c7ca6d31a4434486f102ce1bca9b3c36519414d9677493638a7e3b429b0c73d10ae1d6a9afc5311d914d7628a86f4a6b729d4539808a93eb27d44f9934c8f5f49cc3d753598dfe0dba39bc06b0e6e1fc29abc3930ce14d5602582bc8eff21243bf535381ee022a0c4c1670115061e0c48023030d4d4628384eaa69f1504756534d85ae0b5404544c38c9e0ae225dc4bb0d1a130a9a5c2e905ce105a3e4c7c90f9e200299cc6d326714b6e37e92daa5db17c432e92ed10494d2607e808aa68f05c495153458f9e1f229a1c7b3268320e440d52e18be24b843e252df86ea4b7a99fc3e30b25219e43387bf267b1c7433e8334a6774a2c42c480590ba201299cc12d06290f361e685848e2718a43895337880a022a3b2c8550ec94cd63bc93338e6e01aa998c7770f7321243dc532f84ae17623dec8030f794c9e27f93268e5f1cbc3c44829905217c2996c64f05691ca6394885aa6571bfc1368383069d4ca6136860ea64f125427553258d1e1a8425e47f790d21fda991c11303094c860898144a63f1aec25e4395862e0afc1ca44ef892e126401744e989de1a54274531d8c8e1b341be871ca637107420d802ea6331c0c98bc72b262b1b2431f871ca627155c2c453118abe19441f186d90b314c3e128824b0af14c362af856304594c2e39788250be14c2638593078be2216443488248fff1f9c40387908e5b1cb43ff47f990ba1fe220cc54317c9105e20c8417005d4c160158184a607206443653018ac2158c01752ff90c21f9641c87e4a5fb14a43188716a5f7186420792f9815e10a297bc72f10ce1c7297ac6ad0e094bce32f92f190b6217441952ef8ba620c2976c86910614bae31c871ca5d318bc30752e78aba1ae431685788f8346fc898819b20fd1e5606d826d07120ae2395d2d910cd112e2ab87c10f8a1ca43958795102e20a414e8589089617c2972c7971033214440c52e384c20b0c14c4827904e17c296ad2d505314b8641c8828a5bf0b8c19a52dd84d20b8c19e52db8a4e1aec38852d990d2216296bc8390f314b563cc883910dd4b4e1158653045d4b46191806b0f761cde4178736a59f0e941f34217807e092c10b52cd809e0934151822aa5971d44964c8570ee94b1e07681ea8223044408786a2a58b0fec22a8482a5871a5c35084e6a58300f40b1808a8b1f157c2c7860e842f07ec10b52bf80a20ea420a83e4a57b194420a860ea567013c95952bb809e093c04552b9821a04a295bc00b0002090410952b5821a058c09452b3845e00b41f452b180a20ffc04552af8722469a05cc03b01711df642b877ca557013c95552ad8496013c0fd822ea55708bc00c808aa553013c1268230800f0034003800100d60f3c39887d790aa1f5a953c47101154a9639788590e154a8e19d86830a454a8637e862d0d721c4a94fc3270652022a94ec40901154a6e94d870b10b21cbc3df883f066a17b4342529b8bbe178c34283352533210c42887c2a52f143c2a952958f1a1f8c949d2710bde10aa948c7e70be21cb4415528f8a623be2946c65508bd4a2e43487bea5130b8c366833d090b49d438e447f88fe020c24252878dae1bd2942c3dd005d49c63129270a4d71554358861f24d54a0e37f836d070a1c4c2fd834aa50315742bb527f8eba21243a3527d88061bc293dc17306791c5637e8714a4f315741e2857ea4ef1abc31183650e0949d6435927390ba1f02938c0af051949be16f8334a4db1bf4389526b842215ba934c64704c21c74933c5f110d6209e42e8826a4cb0b8c19d526385ce08ba2e9c86910cd17462e880890ba5) (ReplayFast.packedGroup 6 0x4e2c22485f08f631ab4311938f0b76193c1b883870f62206e46d881b08d615244ef481b91b614ec4f6470b8c461ab438587b184ca1ec44d288058c7e219a3d8c26504220b7c9d093c48e1700fc38589828f3301f403d807700f201b49c785bb0b12203c484893512261abc4878375262e01044e793cb125d1626169864f04da0e0c95582b48897243c4828373122504b62ab86430da22962036c80f025a01044e788cd00da251c4cf89830c361ab4134844a80db203c09688cd0082273c35785890c4601b44b589f304c2112e1bb88c880db203c09688cd00da1624108844b0f32253c1ba87b08f330df43cc444b901e04b4466806d0b12252c2258799807e1c2e10891ee8b131c2c482837d0b111c2e385894a8a9f153c402885a8e1704b42c4844b86ee26da036c80f025a233402089cf00da006403d83710e1608ac9dc881b128e267c4c189a50aaa186c13482e3066a088436886430f8a112c41c87991315206e036807b0032203c09688cd0e1608ac9dc83710082273c5588623205625ac4f98aa104c249bc2ab82210da2190c3e2844b107228e43ccc7991036193414c93c30b0d40ae407812d119a1c2c558862305ba1abc1b8902b129e09949d5502b901e04b4466870b1562006431186af00da01ec1158371275a08449dc803f274a27da558c3710b1304b42c44a598442161a466cab113060d9448948c98c8e219a3dfc03d00824efa397c72f0f7d1c2e096870a8b131abc02089cf120a244c2c4892e91071a3426d86f48e1725f41b88041139e1abc4db89cb12961626937861b254904b6036807b003208ac9dc803f007601044e7812d110616243858365128e26941be8221239e0a0482d470b807a00fc4828909126a0df411091cf05ea443a2c4c06d00f60064115803b007e01042c486cd0e16251c4cf89a50c8e09841be85550442481c8e7905b0ace09ec2c392e505311c2e036807b003208ac01e803b007e1c2c4b58aa106fa08848e7920320b6443c13d82f323f20e4c8fe470b8c46084416e86af00da01ec00c822b007e1ec438582f906064752385c7ab0f9e21943854589807e2414484892f126a191c1be86cd0d5e186c1108589239d220e4e5897d1296243c30d821104c20d944418287129601b403d8019045600fc3d8829323a9220e3c987cf10ca49da3d8c03f23dd04b6036807b003201e411593b9007e00ec03b8017002a0e1406e813d279204b43d88365128e234c4d28221217a0a0481681cd20151ec600a807700da037401e803f120a242446489350442475417a909121c206cc879412d8082273c03d801900da08ac9dc838506e204b44b5899f125e23b4550826105ba088493b86470d9a218442f883910a21e643d8829d039a0c52096c07b003201b403c803f04564ee41c286cd002e04f400a807701ba0dc430d86ad222204b44a388d3134a191c11090bd110620e44308704910709842aa803b00821e6440d82990b0e09ec2b3905c825b1b3400a807700da0e1406e803f05ba084444190bd119a25bc81586d714b204b48ab909d071e0a548aa502b8d5a186c2aa86b711e221a441f86850916151c29d8a5926a22a3a466c2dd0d9a00f401d803f0442233436b8959025a40ac86f917722912336356861b0aaa1adc4788869107e1a142458547119923c62aa88090f4a15ac17c859b062e1bca466c53b12b24d444b24883870a00f401d803f119a23c41109105209e46640cd8882a2231ab430d86cd002a01dc03680dd06e24ee401f89051212232449a8647044242f42c4c70505ba1554430885f1072214440d87b10b12161c18783c90b36159c1799110a79b1ab49e5c61b0e094f261c288d70a8627029dcc55f277142f68a990bd036646629e3c8510f620c429e2c55510121e242b582872787166c15f8670a7831ea43c7c8390f1d4efe28784baa77b06547ba5175a2ea43d40ca9040a4df09a493753bba206065482653b98b761b549cf53b7a762087c15f8298a76b440c9d9d04d032a45f29d8c5bb275f192c33852d9842247728bbc19b1119219e38292d910cd1fa641c87e8a08740ec821819522ed40ee0c7819b20754eb613482df27570cd4952d2a50f7d136626c86a2a7470bac351539b84d20dcc19a480fa73616ec55c859b0082273c55785552746193c4a0861f05a61b2431f89b50d6208442b58809101e21a441c87bf102a1ea42c3821f27560e6c1ce82b506aa0c5c13682f926da28029d5c38313ae2804132835725bd4ea617c93a7901e20e43d453a3a74601ec036939b0b7600641168977157200fc4eb93a5844247529d1c9b50082273c557821112814e0696b87c4a46344a41799230a5334a643425137846e3ee2899d38100d5444601e8041222244cc2c19136a74321a43df8334a7371adc9cd539f8c9616529cdd39b148a11ac9ceca9d0a622a129cdc5370a8a2a7453593998dae4e5e28386f0a71f193c1698670939f157435a85c30aed0ade15b938f139d4e5648d854112454e3e337938ea727140c273538f807a010434d8689271a4e3c491853112514e3e01d803f271d4e4641c880ea71f3f247d6827b1e892846505853114214e3628784bea71718fc2c2473590921cd403553898ad61c149c1c80d10a2217a9a7c15f01153ff6151822c9fef1fac3acc8550eb1372e28c808a908321744208684929b)) (q (ReplayFast.packedGroup 6 0x4fe60ff8214a7ef07ec2bc53f5874a0f929bec52926f94fce12885daa7e3125425c426f835645a2066c26f019a0ae29f7c13d09d94fb6128822a97ef2fdc2a18e04a7d70d9c38247cd87621f3403553e98c5a1ae4388484b902a212a2bbc5c90aed4f8636b85090112021c04186b7092a1124958840527c10f0e31783c325014f9e13682bca71318b49c453e5813a03729f1c6b325ba102c37a53e1897e13b4085813ca7bf1ca442652e5881e4b929eed3d70de14f6e08993d982be04f29ebc25d0ba94f56354859f0dc14f4e29384bca7a30ae415d826b045d4f3e0b18128a79709b41a553c98422216a9a3c62f268d4f162ae83c5097e4f0e0888128a77f47348e386dd23594eb639987a305954e963118704a743092411d8844a73f0f1425c538d8eb21c9a9c5c6bd25014e2635c9280a17b1b5c042850b0df242f437a537f8a4a0f1424a84ff0d7a12e29bec6310e214dd604e80dea6e70b44167808aa6bb188438153518c5e1af49a3c3c525014cfe1b692a0a64318b496d5317a6760ce2987c0f701c54c36318926ca61318c42958710a5fb166c1e48584a5cb09a41b09308a5c7094c10e52dd8d661bca969c25b0ba94a2608a813ca25b044c09e42cd8e661e8c16650bd8d6a175281dc4f50dbd3ff6134833c91e3096c2ec488381ea038a434c3a507d121760ab92d089a71b2c269485b8d6223c242bc0eb26fd2156025912c90a3007442d484f88f64dca424c411268d15de2ae8576879b1b3c1e6484786ea4a22422c557217920fe34a88829073067481d4837808a4df2417c557271520b60278ffc904318f4971481f86e64b722b4c5550ad1048e01a81228b0b155c2c24213806e084a1d9c03907650ec601c83b0876b00e41da40b5806602d2058c033016102ce01980b2816f00cc05b4133808a04ca098c045026104d60228134825f011409740c580860312064c0430191031e02180c68197010c0654225808e0892113c047044d088e0238222824f00d409343b780720eda092c03502490f4602483d087a701241e943cf80920f3a1eac04907a9161e2ab85868f1721743c547e190ba1f82405c85d10151cee434873a902b21a440a4723905e1c8a3c1c82f0f051d064178740900f20bc41047a1905e1e823a4c82f0e911f7641787dc8fb7212440f47d390921f4a3c0c8490f011d76424875c8ea721243a947cf90921f6a3dac7cf0f691eae3e787aa8f271f3c3c947718f9e1dc23f3c8070fcd1dbe403876e905320e44144823907220da406c851109d1e9e42887a68fab214440647cd8f9a1f523fac7cd0fe91f7e3e687de9007200c41147a390061e8a3c2c8030f091c8642b87208fa3215c3e8471f90aa1c7a342c8470d0920ae42286848e7720fc34245f1905a17c239cc82b0be101ae39d806a8e671ce403547318e6601aa393c73100d5004e39380128e471c8c00947258e4a004a390c721002515ae2aa856a8adb15542b6456f8aaa15ba84ec05121394b2602692c8a59f157c9cf42b78dfa0ada389c6fd0e254ae602792d2a56b03e405c52ab8aba4c3a93ec051259d1e5632a8794a4c7013499051fd8dfa4bf28fcc03d256946ee01e92b8a2ef025c05c422b809e08aa116c04f045908be027822e8467013c11943e980a20fa21f3c05107cd0f9602883e48463013c1185157809e498a1a9c6ff06a502f601d80bc840f158c10343ad8ac20eb2094c03d0251038602580e08b33157c2cc413f809a04fa0a0c04d028105160268144828701340a140e38096038a06ec04b01b9037e02580de817700ec05d40bf807602fa09ec04d027915e62ae85788afb15742be45978abe165a2cac55f0b29164e2af8592842b00fc10a421d807e087210cc03f0431086e01f821a878f01041e3434b8dfe0d2a1a6c6ff06990d3e37f834e86a31bfc1a8457b8aba15ea2bfc55d0afd1c6637e87188e2f1bf438b47118dfa1c423d6c04b0f59273e31389cea2ab013c986514984fa09e482c471f8e3e004a896c0dd013e0286050860ea22312a491550f3a1b606b48cb43ab87d215841d586a2a1c3181c13982710d46127624d849d005d029e3038605014e4c0286fc02b0046107a85ec63f0b0d1eb607b84530f59427622883a907cd1eb605080de89a70b74358821105f21eac3d287cf10d2211c3d6868509a60c4283dd07b0a8a152461c507b985a151c756505d8d6a40ae2e186f09b97187c10882869aeb35d429d8531188935d67778543189d2ac636b864d0abe16ec99f4a5980a213a24f6c6b726b9277e36486cb1dc126de8688295241915de35a927d0aed201640d8804929746140c8906691b71b5c275868d0de9233636b86b70a061bd2464c6470c7e35d242dc027083a4dd2412c495097d206e29b880f8a623ada402cebd0a823bba37dc6b727191be637c86870df51ec683d912d033646ea3ccc5171b951c2e0c7819b2079129635b84a50d45162600e801f0309112635b8c7c80db01f403d807700f2203c036938f0b761624466807d00f601dc03c806d271e16ec2c4880f0082273c3cc8623089227cc4cf89cb1542099435783751009112603b807b00f24e3c2dd807d25560b4c32785890b361ec415d82b504be112440d897d06ea1c2a40dc6ad0aaa188c108938888931ab42aa86230c9e260c4fb881b04221b2431f80db278a277c4348815104a) (ReplayFast.packedGroup 6 0x1c72aa6c2550439110e25f844309790f362ab83ccaa971acc38955478e064f7c36f54f5aa6a19729cbc15f02852c4643088230cb92c1627984ea86132c2ca7b8b0d16062c5c30a951b0e062c14a7b8b0d10c2217c42c93410ba614fc584954709161a54a7a8b110d924c54184859b0b464e5c58a54f58c7253dc5868b03162e14fc58494f510c2208c30a94532a93166c32e5547a9ee2c34a7a853f1612217c406886126822c14a8d84ff2a862c443648b0115fe551c36b8b150b460c7437055478d92139c1e4882f0b36168c3788b14aa870f8c36c84e6a9eb54245834b05a9ea1a3434394f7161a2c0c58b86b70d7a2c5458785a72a8654245838b0b0a7e2c2427f84e707920f8c58255438c2a546c40b934110161ca442995430e090c26a8d8557108a210c1848b00aa8b169c36f5543aa361adc35e8b1515fe2c3c2d386e105de15aaaa0c6bb24d91c5e2958716aa7f025c1a752bd8abe4af2a9ec6b7261149e635e9278aa7753f42b54b038d762c0aa9cc71d0bd20cd2a9bc6e12a6b203441a55338db2164a581cb031626548e31492da96072c0c2938714960b20bc5884b03a6fa2c1430b9523162a546c1aa92db0c5a2b8c58785a706da2c0c1328aff05be08442b5880910264a2c3c987ab066a0a1c17c8371057e54c618b839caa5f084441593910ad554b6414882aaa57095c10e552985ba1ceaa91d37d0a4e143c96d87150c2218b41aa8ae3161e2bfc10895232a4f12e425d8695093254969e786f4aa472c3ca8d83af2a4215bc25e8813023a1eac17f82dd1601546ea8d8b0f0d622bfaa90c695092e1bc4a8fc405078d546ea8d8b170c5a53dc96d8b0caa3b16dc37b551b8d5e2bfa41dc7e71075546631c86170cb9545e1328334aa2b099457155138b360afc32f5511878a273aa87c59b26a1542e31c86c10b4e542aa86c6bb0e29542e947871caa13150458555078c2a1c22a7dd4fb10dd54161aa8708aa071854384942906d23182a80c80b1065522ea45886ca9ff169c2b586e129fb202c426483d8f2620f22b4c59d0ad153ee411865ea9f314c463454f78a622c2aa7ac6cd160153ce30a8702a9e31abc1ad8704a9df18543578702a9db14c469354eb878a1302947d2ef0cb920769478f0c8f6b04b4110881d0f6a0c52a74c47f091203dc22f4117822a045ca41c6eb0dca1a8a09bc029004604dca41547181d206b40f552bf87d20f9495f94708ddb057c37686e929cf0504a72c117022a1a8aa71c09501e602e23a6c7df0e99538613582290ca60ad2a6fc2e704e20d42a6ec12306421d5e3de87568f0f057c127832a8ae3160c11283d50fbe1e1a21bc571086e0f1aa6dc0ed0066011407f873129b31d44a6a54d7805200940c5466b833602da333c66b0cce183aa6ac19b024901a6080818f0249019e3e8875100d2019c09281270022083c1da54d38fbe1d8aa68c0850a35533e913844d2191533607e8488a99701fc28d54c9887a1222a63c0fb090d5316097800f0445530e3438695097953062ce8edea97f02240408486a97b16741d954bb8dde1762a5cc1132591523630a948ca96f0fc439a54b5886210fc30754b384ba102c37785da895f128425786a2a963115c07054afa68220aaa56d3f509fe120208cc1190d4552ae07f8124a95307fc10c54a7849608aaa52c4df0281528e377832aa943141c0a0549f812e02eaa4ec08f018e02cc77b8744a937048ca3981308193023c06454998146062aa4bc09501e6037a99ec5d325164cf2a4ac67b0d02524e38e9491a4ea0cd2942c49d2906139c09d9284a91f094c10c548da5e61c0a99bc041266d3da602380451ed1522e40686e0a91314d429f8ee8a90f177438e54858126031a7dbcff31f6e160c7fc48038e66200c2d95483893a13aaa40c6c9262a4c0c417486987f221a2a3fc80d10d951f60fc8212a6bf4d7c76843c3a5020f0c434547b8b361be2a3cc37f17ed51de1b494758c461c22395c72b0e1151ce3a8875aa8e31944307546f812e0612a36c0f3017d51ae0df90b4a8d31e9c17d546785ba50baa32c35305d20512a31c24326651d063a08754a8c31044215545da6665172a2fc6471ac551763f884f8a1c343841a5545b822604faa2cc2dd0621515e10483af0afd5156057842aa8a7194436c83e30b25514620585daa89f0844358856aa89b0d6c937544b8d86210aa24c4950d45511e10882f8a86b1884a1a544586861a8a99cc2212671510e98d860ea513140c35b84950dae233427586a306524a22955c6b5255551062cd812ca87f188c381543d8c8e35c29f5c6af27d550ee1d7842aa8730b74357942ea86f057409e54358c4632daa19d303025950c636c8594a6871b44110812d26860c3aa17c5570da2210a9f0c07d27c150b6139834ea857166c2ca542986ce1abc38354278f961d4c09154258e76216299ad33503d5508e1d284bea8431a9c9ae541f85c60cdaa0ec1610285506e1278230a8331af41e35417892a12f2a0ac07f0911504e0b68336a8230d040c3540f8caa183aa06c2650675502e43587290e05502630d86ad0e05501e04c80b8a5571b5495541a390c61dbc0d153478b6e4d1aa02c3832795500e2cd86f0a7ef009417552ab8b6e164c2cb85f30ca64aac9fb822aa80313cc36f53ff8e561c129fec6530b254fee35986d50b6e18b496e8579064e))) (q (q (ReplayFast.packedGroup 6 0x58c607c9176ac5f03d49f2460d8c06183422f562d8e7a4b1a376c6ed07c65872b15c2f3024d58a607d843d293d569e0d695a68f431e843bc529d84b64a72b13c0a50146183ab12c6bd0235588e14a8ae2ac4303f412d866f05b1587e2c5845507cd587633788f0abe303ecaf854a783f6529ab0dc0f70901586632684152c2f18ac30756158c42104421247af85c60c543d7833485430a8407a8854ac27103c2125611a5e2198ab07c6b326f950969f582dd2849583634686950de920fe27486d7107e139ab05c5610abe1a7434984e729970fec1f342bb8106532a159c2bb0c060acab04c63d0535581e2ab8637261516463168590ac0b4c0435b83a50d460b9c017560390c24e442b745698c2615a2b00c2d3098557fe1ac8336abfb09a442355fb8d2a1a3437854ab829252aaafcd3330fe213ea08dc6270af1046608d8118abef023cafb52798c5e49e2afbc0e7016557d61fa9332abe70ff404555cb8296572aaf8c439017557be999877903d9566e07d959aabdb534c1e954a382ce528aaf5c58d045d57a60ca95e0abcf0ffc1f45591ab2207aaaf2c123259607aaaf1c4390901578604880b2abbf097404555dd825e0c8c3dec7bd0ec1576e2fc845eabb3023c07380c6abaf170caeac6270ce14cc60f593310645574e0898140aba3042c0ec813ea96f0124a5b55cf802e007c04555cd802a007404547578eae049aae5c04503564cd21d3c3a7078d572600480b2ab8f04a435b8110ab8b1b5c36a83e88f9b01241d187ccab8706dcac5406982a201a2ae0c11b0315026e04c809b0c1d56fe2ba83c6aab3092caac55a3806a568a1e8c3a30b060f42adec1d727c956ee293950cab730584a2d55b795a2150456a55b5892a13c2229c45308b2183a1d8c3ed07460f3c1d887d10fb1117635387048557116c22e860e85430a84155860e899f133c098443181f610c404d80baab6704041798122851f09ec05a4285850a178c147535983da4d6427b55b18e661ef41905387824a4e1c27b55af804e0382ad6c25d04aa15e2ad5c4950a061adc25f40058fba4ccc00283ceaac703c4ab155a9813e0a84070529d81fa4a72ad3c093018920e641c901503264072405c56b1016205a335c0ed0cd556962a68ff89f970e240c24f5d813a4c027adcf5b1f423f2c17a8f5cab330bc40a98122a26f052407f812e9f53566489b8fa8ab474ccc3aa8124ab4303cc04a80dc8f774ccc36e87bb0649567e07694c1812202c27afc55d0ac6523a771c52b078d3b6e2ae855f1dc6530476d4f5bab3e3d7c1778f5aab3f0bc41798fa2ab3b03dc04a959b887a02eaaccc243047a3e72acbd5970e61563eac78b98ab2f1d44093557f812a0382ab8d5712009542e309950aaae315742af95709fef04c47fb84f6aae355c4abf95958b46169c5ce44fd82ba13f2ac9c743018956463b98759025d26c62ae85631361563e2ae855f172a167c5c947a5a5161e92ac6c0230175215e023829510ad562e0a58130ab1301240228f6aab0f03c41665585804604a2ac1c6930d3a13aaac0d0051ff61b747ea557f8aba157c5d2859f173d55f619d85ef0a4555ee2ae856304ae0862abccef7016155de44988970115223e446888f011555d621a957388020f1aab8c55d0abe55be5d08bab0b3a2e9aab6c59d169d55ae20080fb08721222ab4c86b2acf49cc19b54c981f65322ab1c7352ac9556e07d848098fb1a4c345840918f94de62a28c249d4b152475249b184aa08624d0c6b10ace0be2170d37b26f1047e08f82e105f5201e04380850ba91cde7a1819b1ec11bb6204866f0b6303f424345918d721c6227cc6390d821c72271c53f0a6238ea25bce390a6a391202ac04500aa429a02cc73709ed015e2f985fb057101567aa8f530092011c86a90c709c616342c884b700aa1bc437984df0dd901567a98f55008e431c02490d509c6164425b94e500aa529486b40559342159402390c70f0e432c7a98f55009243542718591096e53942c690db0b02016402b86dd0b62201c3f884f900aa05024d0c047218e1e1c8658f531eaa012486a84e30b2212dca72858d21b6085c86089a121ae1b744d8955b05e604a484b4aab84060baa4d0c047218e3d4c7aa804921aa138c2c884b729ca529225bc04921aa011c86384e30b1a436c2c88f551ea61a3c35b86bd0f0e085c86590c1096e435c25784b321a6268484b44e3808e431c02490d51eaa3d4cab3822f0052080c55584e32ac60502555c04921aa011c8639567045e00a4a5290d7255a430435b86bd0f0e432c25b90db07fe175a25bc6bd0d6e2aac36e90d3136212dc1799096a94b0584a525567808e431c95690c10092435404480852ace435c26f83e900560502ab3c047218e093c865825121b6021427986dd0df226c4179909709fb042c094405580aa01640b090bb21ae153427e44f98092435402a8059098a137c27c90d695571b742b38aaa93430bcc2b389a089c7138c27286a2aacb1ddc0f95563810e021495955618df2557e127822eaabb042c0ae8140aab705740af909705e6432aaacc1fb04294c2635d9308aaaf093412d8596aaab086410b82570b29554e173827106954fb62cc93ed0b2555462bf8257250154260b291baa9ef03f41cd4b138cda19a43074b07809a012c0f24309a9ee2c341848b132a1211ac583554f8d9a) (ReplayFast.packedGroup 6 0x1954a2983e3251a183420a82b908120b4ca665725ad660c0cb5c5723a71e5c86159825127a15c7e1b293feae3b057c0a056ff8c4e5bfab8dc63928155c66132969d881e5a72b8bc2212d71521e420884310d6217ca4347398c3e1ce2b8ad62703155c4e2af85d120095c461fd8488a74f0844a2793a705fd1e9616f826504220cec3d282feae1f0de4a8b510784220d8c883570d85be1b04a49c3770c8e09a4a49570bac4e060ab84c16d06f255a438e57078586197ab82c2c329f554be36085550b4e54bab81d28b10115c0643592732a2d5bfe2da8670adfb036c0f156fb92ba04d2a43d4870e055be62cf8844adef167ca2756f596da514c5ca53138c7e4c4ab79c53f18614c5e98b8706ade3169c78243958b465acc1ca865eaddf184c4145673ace644ac04556ed849a0b62b75c6b90af15ba63148710960b04ac582566182ba5982b73c3e327d9499e31f92669d8f151c76353798c8e1c72752cea50a8e4de2752cea518615b9631c861527fd4bde97b8858a92b1f0cb724685a92a1a1442193452dcb21b4a9c54958bda5252757c63927fd309661285490a863abab71c1e303be027407056e1a19a06ec8da4c259876150461253298c9e4ca2b6fc08f01ce02d2b6ec3ff09d15b6e27584e909360f9ab6cc54114655b5e8e5913f0336422ab6ad0cd039a459ab69c3450c1d5aa6b1396a8a06b068481a55298d8e54a2948d2912c2546e6316857ea257010401f857ea0f341e48dc819b2255512e2ab944aada31eac43256cf8bda1a0419a54a18a325282b66c6b52cd957e61f995f8ad9709b41c4834ead930e24b3756c78d1e1a5c37b56c5881e20a2972c6210c924b92b61c04f00a216623c1c2230f061d7ab4bc6372d2d5b069ec84eaad7f104421456bd99be3becb5dc221104108b60fd822cad7318dc2d186c30b0d5ade07686630bce10a2b5ad36703d9048e0808122ad67168c36186e0ad63069417f87a70ed55a962ab96a4ab1b01fcac647258f0a1c929d1c02b005a4e8ab57c81902595ab63618584ad5702bc83843bd805a0ef4b36557d8fee4a2cabe56a98232062aa7fc6190422169ca7f856b0cfa4ea2a80d5010cb95a9e3fb8522ad4b1b3c42156a3a5ae208c14c865f043e50aa967c6d9259d5a86a7181e0ad3f02bc312828aa247448c838819b23615a763128828a17306848d850b3a17207348a750a1a142452c0e690b2a14306dc0dd90a0a11f43740e6908ead3718ec33156998442212ab4bc5a30cbd3c767928f1d0b3e3c82b4ac5a71e455a4e62c8bfb04422f42b48c8230cc553fe30994fea04f06740cf9026ad1f1044291409b813602eab46c0f9017d5a2e20285daad1318f432f56878daa1652982c02726095a1602883e1005d5a0e07d9176ad032054418567f856a0acc32a9374acfb194c11482072a561652b3dc04d0096078a961d2c3259213c2b3cc2e72ca20d4ab3bd5510bb24a02b39d66d01121014b395675810602042ec9673842a15e2425c6c30c6e168c2c3884b0dc159c630c828aacdf036c0f0566d8afe554410a47fd84da0e241a945f1882217c441493450ffa2122b35d075231659a604b80bc8f670884187829925ae1ecab33d1ef050241fab32c15f027d544e32982b52a261652b31c59b0cbd5986085813eacbf17a438e565d8c361ab42b552a788ee4a9ab2dd65129bd522ea4584f8a9f718e430984f90b4e53eab2cc2611b95595e30e8555042209841b1930b0f1249c2b2ac59f02594ede9db93b8aca71ac42d39634aca300940148184ac9f0e6c1cc82bf062e54dea9b865eac9b187c35885a72c6a53f4a27553f815e0d8c8294099817a0264a9f56498b4e5922405c6130b3a202cb23564986fa58d4a3fd47f09f153c61b28261058649dc6e5944d8f2621929ffd3ff0e394dc623d9370a67753c499d944cac8f1674096541385be0d64a095641870e0e6aa8bc2df06ae545ab1ac31d0d8e1b82269c55509a5438637f90e0a78b1af49e2540b8c2a502aa90c6152c8d53660a894d88f9b0fb43e6400580920012250c4a12a4153760a994dc8ae30fc42b843ab80a20eaa242c6cd09091bb61fb963489c70fec37644b789c612da09bc079026d536e0a594daa8e3055ca385437821650da3dac6d10f690f0e31783c2a95b1004a5654958bca525285ec087217958ee1719648aa9f18e4aa7562b82be58eab0fc1532c5556ce0a995b2851f03bc14743d187ea0f42267c14f099d53560a894d4a93b039ca4e54bb84ba52ea9eac6c327a958760b09640886f102421b55eb87fe587aae8c4092c3956fe0ae95d0a9470974a51559f880a56faa3ec2512bd508de11b947c8c830644acf43cd8c820f32064c0e701914e8636493a0a86b1854a1a53478d6a4d1a422c6c9108920de0a48836905f1b24417482d849a20b2abfc0eb0596564c3cd405580860152079c0f32afd1c5e3188716a7eb0fe49fa509d87f6427215bc5f7056d49f61fc927cac97195406d82bc890b0dd424292deac9309941ba8334a4cf155c9339314a817502caa75647a7fe553a9c3c155270d1f263e4833aac8b17742f19492831309640c4564384a60852b20c4e1028158fe07d80beac7b1af42be563b86561b5c0a0563983a64dd2663c6d90b2d3316662864b198d56a635a8578814303d407095a9014158de28384e8ac6b0924b19c15b0e69)) (q (ReplayFast.packedGroup 6 0x597e2f3965f10d649ccba7565f8bce05cc36397351ac25d54622832d2ead3afea43846b1d7d351e2358d468bbf4d742ef851f10b2174c945965eac6b0d7c58746018c021112786c64704d220a2342c6a905c60c74108951706ae5cf43e145e78d0a14c478683750bce05ccadd96352a162e4ab1ac68502e61c5cadd8f0d16ba179c30b837509f221bc41187e50c721aec316853f16f65bd432e52818d5658d2786c68506ea179c27c886b24e605cc29897332a1656ec9508ce29d73150c623468586ea179c27c886f10461f9431c81732b761aec38b8685170e2d6c30b865d2a16166c2d18b89171618b494083af2c262daca29853516f11a161ba85e71d72542c3424eb982e64a82342c68506ea179c27c886f104618e40b987171d0e185c32e859b0b463bc429b97668d0b0dd42f384f910d649ccb9981732b76335a2f3c1732b761aec389976d0bce14c45cb45e7aeda05ccadd86bb0e261c5c2988e950bce3c1c672861d0d520b8c36383750a6209941ae85412e8a121429f86851d7213cc31f8ed50916550c78645e782e61c5cadd86bb0e263a5431685e719c95db60b986bb0e265db49508ef28bcf0994b99835d0c4a02bc24287c50bce1f943c7842b28af515c938576d82e61aec38987171d162e3466e861d04ca5ccc1ae80af090a1f142f387e508515d9e75894530a6a3b22aa2c6a92a895d1635486c704ca5ccc1ae80af090a1f143e185e70fca1e3c406842b24e2159c36f572381e24cd2b84c35d1649100e20184c0a8ab013409c9370901f3384ba28c6c8fe71fcc63f835915f11fce1ab835d165107c635d871282e70d540b98b0f0fe607c42988ce083e30d540b98b0f0d8e0b8ca49854b0fe60994242863f0c8a14d4298880f1aea3b3c6b097791df905ce3f983550d8e2c3c0b981f099930fdc39a41f186aa0b8ca498d6719d20994242863f0c8a3c4475e8eef1aea14fc1c381f11db121ce2a38ece82e733241aa8b0f0d8e0b8ca4987f328aa3384439817302d605c458b879b178521ce3f98355161e3324a2a8ce105c60dd419b93450a7e21cc27c93152e12125427f954319e951566648355161e1fcc13284850c7e5c8ca2a85430a7e316457a8c38ae470d5413284850c7e18e431a8cc9161e1fcca2a853f2e12125427f954311923c8406d838705a6015cb91570988d63b92a2ac355161e1fcc235976c99930d543638b0f0fe65c241ba8cc90c8a1c74435927328a95c261aa837505c61b1ca4a9369161e1fcc13284850c7218fc3228d471d863adc75f85431fe230b424a84ff0db213ac0958311062e5bae1699569870e0e72a2ac3552c765d9c57e541f89d61b6493e4d09892a13fc27484eb0d0e1b6493e84be961f1b1c353974695eb125427f95428fe70d543f986ab1a111fce1aa837505c61b1ca4a880d0f4e1a1424586bb1a120c74b1a82fb05f21fcc371859b023a082427984bd097e1c3c29583af2dd62c3cbb794552ad221ac939941f2e12594c57a817119b15c2666e817115f155a61ba84f90a623372a2ac6c705c60dd4b2282652e0258ec10884850f8a2e7ca2a8e9a961f0b8c1ba9645292653e4132963b042212143e28d3b161e51562f387e528a9342636382e329260dd4b84956904ca342424285270c7237142988dbaaad331e45728c7f02e255a427c4d0986ea099424286391a1236ec2a18be3070e493ab84d30905c60dd4b2294932a465c24bbdcc790a6231eab84c2652c7612143e285e70c7e19143f297090a6214d429d8d051b7236946d48bdd2ef30e1c0f8570996464be46ce47f386aa1b1c1ba82e30d0a525440693690f4e524c18e963505f60be43718311061e08f407f814907ee13240fc84f7270e1fcc3f587850eb20894098863f2e115dde0b8968eaeeb514c66d577387c613c2bb8c53718e95dbe314938eaedb3384780976184ca5d82bb5c54108d62ddabb4c54116ed5d9e1ba941f2c7605c46705749ae9214fcbb2c54516d55d265bc854116d1351e3238d46ae8f0b8c1ba96450e0a5d1cba45763a24e440c0c9819f21e2527c81457618c721212bafc5f90c0219c2baec08100fe0caabadc72f2d3d5d660cc904c9a8f19146a3565facbe0cf22dec39f259a0e621edc5bd0db2192c1ed8592aeaf2e440d4816d030e462c1ae8ce0aeab0b4cb20575386ea13e443592732ea33384ba7d73317215a6e1ba97332a2e2cb2afec6472bf9564e2a48eb69c7f392c29f8e3e85cb156c172873a8f370e1cb37444f8db213aa055c40f25f65a6c32e8429048e166c05680ab2a660b241e4879b2b26113a1cac63707295d361b1974b84c20b0cb4f5459863a5162b38c26906ba02bc16183350e5e59c2ba4d64527fd5d1e42c85e925164b7a144c26105860a22ba2c171103d54ce3299532adeb185c2cd85a32dea4a041d79612ae87150c5ef5741980a150c722573fac8a4ffc2f493aaadcf1b64b7356ff82720caaa43c64b2dfd177ea4385df0bca4bdc38155218c725482b9ec7a705f1212e18e884aae770964960573980fe0b62b9bc3dd075951a6a34885eae6b0df49bc5701ae0213e2b99c35d2c755cc61328484ae5f08843e19369061d5cb629f8cccae5736ac29f8db4ae4f168c3638819101a5ae418186e083e3036cb9341ef8102033c9e8406383de018c0f8572590c2217c9a0880d2e495ca6a728144ae4f) (q (ReplayFast.packedGroup 6 0x371cbbf8c4d06fe3842bbfd7b31c220dc41be8d6504da5dfc75d964b0f2a09348ab97791dae14fc77657b39dda3844bd98f1719ce49dc43088230c465ed42468ed706fa35942a08ebb2ef21e5478782bf05a618fc3318f12af6b5ecc78b8b990d9a339c93b88590fee188ca1285eb0a4605ac1be87fd1ac95ecebd98d6506fa3842bd9c37106da554c6738a99152e4f2c9958e111b8e1a3c174837f189a06045cc802f06c61c5c74b8099015e5ecc31683bf2cd95ece6e38ce71e12086c829c21120a54eae31093ea8d070e1462685431dd917a63668e108bbb1a0c33b85e90bba4eaabd8c1df013a078abd7c1731be540ee362903aaf5b20cc394935caf57192c9f657a983fa09d2bd3d2250ace4772bd2d1c7033e421a9efd3df08b95e8e32883e30bce074c22f547f8d8251fabd0c3c92df3167c41753d590c2217c9a0880d2df20c0c9ea579f9bde05cc71a547fa8fe5512bcecd490a8a350abcdcded2f3311846f057978ba64c72bcac37d27fd5e4e2d3865caf230ddca7d578f9c9e5e360b98e08af1702bc845578987020df4566578782e62d0abc2c17317f55e0e2988b8eaf031b2c5c1574786be5d1abbfc5411dd95df66b2931d1c215dce68f83751a615db63f2876ca5330b8c94c92deaecf0df4703575786ea3842ba8c59d18ad5d3e21680ef0cc5579698e8dfaabbf03f4241554782020544af254f58d9a5d1aa62c53b187940ae169839c9e3f1b0c30a85a32a8d399e5e882c317853996977871c9cc72d2c0b98b369cb7168c2ce8f1e9ca7143c724c6b70de938f616e87a705fd38de1fe83e8831b044c04e818c980f1024aef49f793ee301a715c525252d364606d928d08ce0fa24fbce4913ee14fc71e4ca38b36513a4fbc9f70a8239224fbcca31b2227dca624dd78d7a15e26c8d74f1c6d34b635e86d70a0640aa651cca32a465312651ce491ca6398c65186190a4e34b24fbce631cce18544fb4c07980e150c7244d2d93ee398cba893e90aa6396c27985071cca1b04aa285a729e927de4fb83711cc6399cba88d910d5e502c6eb49f79cce5d5c69689f70d5e36424fcc7290e1127deba889f713f21c0c42c87f71c92150471b80db0caa11843cd81e31c5605ac09c84110a4619fc985825f0572119c9b957579cce3644357870310b2174c98e8dd6aea7125428184eaaea35d4431c8e62aea339243228e3708d6394e2988e52ae9f11aca62ce530a6239223c0c75d0f025312ba2c08f01895cf60a1813d0dae5392b9ac6b30e21512635b9448ae67104431292f8ae5f0ba41a95295815e189494a5713804601fc09456f7815e41b2b7ac36327514d2e31587fd0d3e4d2c99456c5a4ee0d94108973d10bd503e136940ead6f0824b1e565dacba4e0ca04569d82ee000c02c569b8976125c1e3567981fe568ab2fc41110514b9e97395590b2958d630f96f6ac0b1574b8953298dfe4ca285cc19b21710ef631783bcabff09c4b3c413780e204daa38c19328e14c4e3649312a89f187ca2754bb881652eaa12c6af284956b60289604aa2b20ecb5f53a98c3e513c10893a8a93716d49a85443adc603d40f1540185c65cbc65d539b880e12029b7c5f324d9200613495148bdb1fec4008843268a17b419d4d47810e351a948c35b15c949ee0cd949c9fef0afcb4f4f9781e25ada788c16b0f353c36316912a9d8716d42bd4ebf8e5e49c2055c63b01553af606d928c9adf103c9484d4780fe120a685d4e5027933d662c85a318b932ee171939a903703fca4d45ef84d20cd22f3c6d92ee5177e1d283c682e70dd436385e702e6152c2ef8cbb262a17bc298881b0a6a35d477e97791d9d32ee2f381730bbe21ac93985312ea12d9e31c865c961f03b499a48c18c2e32ea407c6452d391e862988b908bdf5cd42988d608bbf2c3cb1a836115e214c40b9455b8a622e32290c7a103d50e5635e9351078a166ca0084b8867b1934a21417382e60dd429084f910d649cc2f3833d19d25ccc5cd433d8a4205cc1ba86a71a1654820bbc14f1fed05d60238045062905ce1ba85211746351c1ba852109f221ac939886f0c72179c171817315fa099430c884724f605dc0ba833d105210442098b6708c22dda19ec5e7118223142ac855b0bbd05ce1ba84f910d649cc2f3817305c65ccc40784f910d649cc0b8833d0bde178c3fc886d101a21bc411936f0a4614fc245867719aa150c27f9543178633d41c383949a8f0dd42908ba30a42179cba94ba38d4e5c6a38fc1712bfd177e38f877300c63e5a290c5df0a422c3c1b0963515f1177e2908ba30bbe2c3c685c3612c6a2bca2efc2e30d8e0dd435385df161e0d84b1a847515d52e8e5d1852098db1884b624ba3961e0d84b1a8af08a43179c2908f150bce3c045d68cf902e20994423853f0c7e19147728f2115ea3b0a290c5e71d7e14845cd85e719d205c4afe8d6704ca211c29f85430c7e191476c8c4f1e225de475e4685ab5a0caa290cebf0bce05cc3428ebf0bce0dd436385211a8e21ac939969a8d0b2bf40b895fd18da5d542a18bc28a43179c0b9837505c6099429097550d0a21ac939973324f62b82342c375262a150429f8543187230b457a8c588a4314841ba8d6f0d0a342a290c6c705c6524cb9a95fd06ba21bc4368ba30aaa1aa430f88430a423c3275fd65f0bce33826a3c71d262a19146a382d31d7d) (ReplayFast.packedGroup 6 0x1a43a8877500c5086611a8247048608627f7cef70ea24f4c05941f581e207d23a0c0ed00d21d04af04f9f87e24cca7cacfef1f2a400210cc55d0ac608647cf55bd81ea56f2be2c7311dee57860c895e0a603013498053a78d624e9abe1c15902963db27dac049008e3ed27e7c1571f9d3d6e59a81731691206e0a4881a912f3d6c44b57c1888e14dc61242e1888e14dc17057bfad7e296ab3cc1492cf15ef62ae855f2f7958ce1f79632af7b19bc96957bb96d614fc5b457b986d232f27b5d7b9099613347b557b99fe6135c7b6543f87fa50faabfc2972afd5ede0b284070a354c060859300af6b03ec21e80beaddf012cb774b998abe15845cc57b3999a02bc73c5155849a0a948aa4091812203bc05857a384f62b92b0fc7750ea2587abcbc08f016156f615395bcaeff074c9f2577d812a4ad2111c23b060e088a290c0f10a420b22babc59f0b3a1c6a9b5d36b06295c0e18e8ca69e8f5c0c0d581ad1e8d5cce025804f05794bc632f92f10f8d4e36349855d0abe1a2c9c686f2abe7157c2b1824d045d4d56af9804f0bfa181c1c493552be71a7caf957039ece06fc7a656ef807a158c2b0809d021a00baabac251045d3e3e3b981ea9f0b3e147c74f958aba1584aba4f859f0a160c7ca56bfad7e4012b01c61b0d5a580ca0456d18abe158caaf56bf9f76160c7fa55f3aaaa1ff2aedd0051fde159c7d5555582fe060498047938f260a32a9cd44f2e06545a9efc40b27bd3d667ac8f57833606447ab54d584ba4c1a9efc25b1ac919ae77b866aa77b008c9e74f75a7be1b827b2c2951f093d267b28f4903663dd27acd3bd1eb1524612082451f3d51a6349868b0de950fe2af856109be0fa2a06cfab1f8e09ec7a154019f563f541798f60a7db15742af8083010217527f6cfa70ace3fb29e9c00929a94e3637a840b25a53d760898f5ca703102c2ea5353880e121a983c4091ac94c0e24a84ff0d764f4a97bc5fb0c0619c297ac0ed02a2066c0f552c5880e4d4a961d19f209a09ec8d352a59e863d840cd8f98a53700f401d803f221a41640cd919ea4cb230c1b189b4a4070d941b49576a1e70fd49c64ff7a8d21c127f4c0f72e413c9628186f09e3f188435385a316224d7278dc5cd0b9e022a78bc6870d1a28fa789c5f32bb53bfe3538f1e9d8343cc8e64ea197323af2734c3670f8d37361b394292da20bfa1f2c3fd294a137c01583e499ef33dc29a8d778a7e3baa67bced50a623b2a51fc04d00a213c251eca3f147a00ba62dc697258511461fd92c5090611443074bab80a257ca55fc5310a76310a38dc71b1dfd1c7e16f871e8e3714c438d4abda4fa13a238dc71b18b6150c77f4a978c862a5a38dc42d0e362eaa54cc35f04ca0ddc396c6470ce51c6e67b8eff157a39a46bb8f250a823b042ee84611d41177654c872d06ba2afcbbb871b0bb935de6e693091d4209941ae8eff02e20b7c19d87c50f1e149c93893e904223c6a55fc26506ba5ddc312867f0be12af66bb838904da3bfc55f8abd1e264cac9e5955302fe06042a0802f1d82106c3ca865501b6592c22f82cf07be455a789ce1d1e4a3bfc6bb8f130a823b02789cdcd175633dc93b88610f1e0d9c1c4879508c2036c15f83932d1a3a840f180af09fa0a1483682f3205138761b695ba9aef35dc792836d070a0e6470e839a9e1f096416c4f098c465c7a70ec2592eba0b626bbcd770d5e37326bbcd771c3a4c744358729287e33da776c2651fed3a5e0cd906e99cf4c54981884497330fec1f446d1857e0aca216c42d1dd917a63689400885b10b478b8ce7173217a43f393092e663a5a555c55f0db20f8c32885e70d461664a728aaa9daf107406b845e9d771554b774e578aaa186c98393cc9c232164384442d99ce10b45cc451fa54a0cea216ce110a3e395c0b8862306be099421692649b8f19fc33a867b0d024a6a216d34510ca1c22213c42d0bc2109a6b2c55f0aba175a626c6212d7d219ebcb88588ce7219c3398679292119ce38e867310cd21c61af963a8d070dd4aa745e98a3e395cbab86831e2621c42f492ea8f8f185438247398d9a54e2341cce70f8e3bb43418f090e723c5c28f8e5717322a661af862304ca1f1c4318171103f1c1433c833a8e73147c72b92a11b8e0d5416f8b9919ce05c4a0646838d06218c408851f1cae1ce474b8ce715323c5c1af881e95335dbc2cd944f1b8d207e30e92f48e733bb428f8e5708c63aec209864519ce155413287388d073594776851f1cae38443e38683103d2a5e1b98cbb04424e0414c468382e22e6228fca970d06371c626851f265635947088f0f0442537c119977f19ce2a649014a978d062a5c7848c4d0a3e537cbbf8ce7069a0d3c34b86032aaa371c10891e715330d8c5cc4a97989a147c9958a99152e1a0ca6f834d069e1a3c34b82e90bf6180c139966d27da0e94017451f9b8e0db478b8ce724ee21642e9851f07065df228fcdc706da3c5c673927710b2174cbbe8dc706da3c5c673927710be1abc626977f04da0d4c70882db231a3fa436688430a3e3bb20d1c1a324ed3136776977f19ce150c6268b991dae4c2474b9669015e0db41c2906f06c6371a76bc543189a2e6429f8ed70a823aecbbf8ce71e2e0da497b924f0682492a97bcf172efe14b420a84952f463c3c31f86c925ee2e64a3b8ce6aca30e14b28821aaeff))))) (q (q (q (ReplayFast.packedGroup 6 0x248c505879d0a8211ac48d4a0b8f3a00fc020807b00fa282cb1e85d91246150429f891b15ea2472505c07b00fa176c49c892f007a281447e89e70b4e1874360807900f60cac4a0890f1212597418e8f752239279e47e879d00f601f435c95230a4e176c4f38939146624ba4f3c79d00f601f435c95230bb623f45028625008200f429386bb0982122c98195230d7238745058a7314fa264c4f386a905be54ba505ca0b146614fc52a4a338b4e4982505caa5135622ec10880af20ad23f6502879d007a0104505852715022b1c20885410c42290429f8a65092a13fc57a84bf156a1a1c35285570c7e4c64273935d06e20f24430934110524c4c12f8543043e592c47e4a0b8f3a56bc532853f150128163ce8a0514662872502c79d007e010403d807d14f22a3c50a963d2fbe1764505853f0a82281c57a8a04951f00fc93c85252b5e1184b768a5494f31e744768a338a4a56bc4ccc461125356fcb6048ed8f3e13fcb6c479f8d5200f402084bb0a4e282c510853f0c361c0c503854110c212545029341097e2bd43438a192f42139a3cec79f0f3a28423cfc79f11da159449489990b3628ccbb797e2946723b43cf89990b3e166c4948a3314f21e742964a7980f200f4020807d0976146ca298a7895170c7416e82f894671e7403b807d09012666494879f11da248c4e08993289e53f49404929945e01e403e88ed0f3e14c4519851b09e6187435486c115161b7c42993910ad624a410889989517166c2cf9453151d28ce354854114662a2c9ae853f10b2293c2e984952a862a3c98a93d5138d2a2e01e80410a7e2a7452786bb104928f635d89b49343268493548ed8f3a01dc03e88ed147a2aa2476c79d00ee01f44768a3d151523b63ce807700fa23b451ed7df091128e62988a4a91db28f43ce807b00fa285454a88ed0bae24bc01d8017002a28e455786bb0e2629cc459836d015e27cc0c590ec94731b0403c80170d4e508442f880d0dbe40ec29b84f314aa28e424a86d907c65de49f74a9580ee01f42444a3d8f3a01dc03e859b091223b6020803f2c7a2a2c55482d30a6e28e429d89cb11da05cc3ca89f28f3b1e743cf859b007e49e4bf28a3d2fce00fc93c97e2947b166c00b80150032006c54a85a70a8228f4bf3c62b271d5f963cf859b007e49e423197e30a7e5f9452a8aa528a6168c55057e58b36169c2cf8a5f28a62072bf1ca7d0b4e29ca3ced39d0f395f86520854115014e762318a2e952b150451c479d8f3a1e7e216853115011e7601f807b00fa49e42ed879d152a14c453e479d807e47dc01e914100764234984939d0c721b0421082910d4e18547ba94f3291a217c13d80ef047e0b24406879f0f3a1b843bf8ef7256e02d27bac6a705ea0bcc7ba57df807e010435e86270afd415e01d803f20ad43e687c8444afbb0844a9f57db8386426aa35d17928d64532becc36302e21e9287cc415090d43b60b8903ea03b407487c819121d944660ab91188c1b036c306964aafaf0a044844a0193e61ae450057d593961ae44eb57d39382264c18e8a80afa3275c4da831d158d5f3e2838552af97295429f8a72adb3281c29f8a0aa617155498587891b9528beb6c8a6f0a6e28babe3c98b0a82264a522ca450a822a12bc3c9990a62264ab6cc5312db15bb62a28a38ad83292c2a28a2eab7f14fcadf55ed803600fc0208ea108d617e4895857b0d6a1762adfc541144d56be01e804109fe12eaac8c61526313c362a188e08d731ae478648e78a0e1accb6086f491c3239c29f88e0ab1703d4b7645df87f2177aac2c17f05d21ff2a69c0f707f6115cad783e6a6030204042958501713cfe0d5814b2b2125764ae81ea8947128c25986a29e7b5e1c5d74f3b9e563c9a79ad45313ed3cae79586b716a53cce7988b489e573cac2358be09e572c6c35e8b4f1e562d42798c53f16953cae2d38ae9289e4e444299281165d3c9e3b38b4c97c32d1c2a08b4a8ecf14c45a54723887a14b229ecf95075e1a7434584be83f317f42fa8f1b0ce1014e7cc801380ca3e5407680e92f8e5f2c79397bd22aa3cfc79997cd1e7a0e8c2c180131e56014c7968105035607e41e994d32b1507e6be684d71e79014e7ca97cd1e7a0e8cb778f29036e135caf68836802703b4be597c72f7a3cfc0748f2722aa3cccbe68f3d0b06014c0258f5d0025014e7ca855d0abe00fc0fc8aa080275f2c07697c701d23c9c8aa8f332f7a3cfcbe68f3d0b06012c7ca86930d3a181c34f855d0abe3cb4009803d02ba014c79b835113ee0cc479d81d92b7e139c96281b104a631440fcc5671e61014e009803d26025f2c07697c701d23c9c8aa8f332f7a3cfcbe68f3d0b063e547af8f310ace0e3c79686070d3e15742af8f3b06a606bc4fb8c5101aa0ddc6b4401381da5f2c79697c701d23c9c8aa8f332f7a3cfcbe68f3d0b0603947ca86070d3e15742af8f5f1e62159c00997c91e760d4c4fb83751c29004ebe580ed2f8e03a479391551e663cc40fc8f952f7a3cfc7948101031e5f3479e85830746014c0328039004602345f08f3b035e004c39187df0ece0f441e9853d02f52f867ca97bd1e7e3cc42b38f290aba07649ec8f3503620bcc5f057cb81d25f2c7a957cd88ae532e2af856129955f2ebbe97c6af93076415380dcaf7b1024bde478387460f3a097c783025d5f1e0788fc6a7a7) (ReplayFast.packedGroup 6 0x5134ba643cb86ee0f2a18cc2c3121d006e00d88590ba60c640d185dd09a625922eec5dd034614c44b045dd803621642e9931d0a62270200dc041007a177400d940929e61a9c32f95ab063221ea32fc03f143a49e455445dd8632006c32c807700fa108424444d3a63a271a18cc3190bba282c26945dd86321adc35e85dd0a4a12ac50e879f1429177618c95af09a72664b6c431980360c6426986a529e5134e18c801b0c2a134c29f88ab12460da438444d394164d74357898c863321642e988611046006c30a8639007e010418c963d0d7a166c505865f0e5a0b0c269891c86330c6442c85d30bba282c396931d09a626fa396c1a312b214fc4b045dd90c2208c00d86150c721adc4cf9793135d0c662ee83190d7a1cb443088230036185431c865915025f8c32e472d8bba0c6435e872d10b2174c42f880d0036068c98e896b2ca625ca396c53f0a820c6435e868d0d0e17744309341137e13fc4dd8af509ce0f244e989cb2df2273218cc8590ba6068c50583188bbb21642e981a3007a0104ad583198632258452584d3a63a1e7218cc8590ba6068c29f8959263a26fa00dc31913561abc00d935d10b2174c0d18971263a274218cd7df034600f40208319128e24144b5927710c24e44a27859b12c2150429f895512b256aca2989732c6a25ba18cc319125e24242ee93cd10b2174c1f4d31d121d0c6618c8a0524ee21642e9931d13950c6603c807700f601f490182610c8e006c03c807700f601f49e68e5710c24e4418c80af084649acabb4319a79a21642e9931d10c21e3c00d82610c420a34108897c8037006c18c89e3122d0f2e134872c8633006c49c406d86be19ca00dc623034623b4366801b12e226ac1be86470d5e5c7a00dc07b03460064115870100f200f401d8017003600fc020807d13724ee44e7806d0c56254c4c38a15143256ac1be8365042208840a08a0707d2413c8a9910509a6474418c83cb29b646624dcc1a3007e010451389b9146649dc16e831d06ca217c42c87a7101a174c17c9281263a08442cd963d12d526e650e84632fc123b64dc89d12fbe284423a8a1d11da2852508d39d142128ce4c384752f0d289e35386af135d2816bef899e93732744380806d0c5626e24fcc627007e010476149f38c720dfca0549e7ae6225f24f1c463272924a64a086b9125d246e366974691eb00fc020862f0afd213631c865e8c6718a4b9a45e5a4ee4e0c93541a3834601e403b803d008201ec03e86332b5621342f286b914aa14fc9ad47bf8a4e1efa46bc21f277121c60208aaf139e2b0a2f2c041034600f4ad58a330bca068c020803d2b56247429f89228bcb18cc46b887110d623d42f286cd0082068c01e95ab123649dc16e86af10be210c24586fb10f523d602081a3007a56acbe586cd0e3a0dfc02081a3007a56ac01f807b00fa58f44e785b711ea21ecaf689289237068c020899f139e26aa438c1a300821ca493b8871139e267a46bc041034600f4ad5863311ae246c1aa836906be21ec37d86a11482227a4c9c0452cf1246e31c8623007e01044cf963d0b36238632e89f91065235e3118041034600f4ad5803f24ee218441188d72c7a5f2a46bc6392a9118ce31988e111ad23f636a85bb0de123860d1803d008256ac3df8527281228ca452c191031e40a2438cac324ee26aa319c555034600f402095ab0c66187c42688d70f7e1bec292852709161a8436688592db22294438853f150a22aca12899290e34a2c3fb8a4b14d61044291887102d61ff44f148a591c23c342a38a4a90f721ec45248d790f6068c020803d2b56229651c8a4e90f714d429f8a6e909b068c020803d2b562132319c1a3008200f4ad58633109b26fc3cec53f138118ce36681a3008200f4ad5885f0aaa247448482dd0d62210c24689228bbb0d9c44445ab88c629122d4c6cd253111460c5817123050a1601d803f0082478c835827b242d068e48d884d034628f435e89e7155e084450288c3015e01e401d803f00f60cacbe890508347213435e891b13ce28143ce803b007e068c1b782851e5627ccbee8982850b246c502807900ee01ec03e828513261774abb428591fa05cc00b81a3002a062c48d884d13ce0dbc50286250d4a0a1442c928b0d7a00ec01f951706f211442d48a732fba22aa2d4c5410bba2292228c79b11ad0a1693b870506be260a0d1c45104da23f442686bd0d4a1a3c502891b0c4a1e742a58383280a0d4c1aa870510c2218c9c8878f0ede05ac0188017002a21ec4c98a73030a22aca278211035202bc0d185a90b56069414281512ac51146136884d0d7a1a3434586890d0e279c50284210f3a01e403b807b144e13fc1c1832b09ce40ac3198450948309b400b801527963f2c1a84a27909a1a9447e8a0526ba21849c8853f0d7a246c3ce898d14aa2904a27484d93ce23f451389b50d56279c51388fd136a1e745428a0b14d6123452f86c100f201ec4eb97d106564a0416e884d1fa62102513ca5f0f3a246c47e8a050d4e289c53292771325299652f88fd0d82217c40697d30dc1289e3538a0b0d8200f4020854126ba14fc42f8859144e20343fb86df09e612fc245968f1e223c3252fc79d141623f401f80410b3658f452097e308d624a2520c5410a7e295451385a708d6297a519ca850a7e29aa505c03d0082125427f84be9237)) (q (ReplayFast.packedGroup 6 0xcc0738726911b57c4acd84ba9113125436b93929103020c04085d890f7036c32a838927cd13c600a86550db20f8c2cc8ebd1dae08a498d849d027613c2438c6c10d923bea42dc5450a9230ba3dfc6b709791ece07695e08f3f00d40199016826b08ec18383230f7a04d23cec6d70d6e3c92143c61904c20b0c143478985ba0c7400d472fa24e066c83a4027804e00ac0c5472d832206b496346b981ee52c2352c0150d2e1a8451f9737005d197e5f98375180917760ea93da8b5700dca31407d832201f2228c6b30b36167437886d513ed112e13682b487d3005494e81890de50c6631385c32b510a6e00a804d269d0a160ca95b283470c1489b40c3ad1a0e6a03ec03301da572a03dc78f00f32184384407784c20d74b4f872f197501061619658807f1234291403daa2e0844945885a8077066c0c79038806309a454b401b8d62511a00cc61f2615005e1ae82111d7e545a00ac01b0b5600c4228864700f624f400a801706da177200bc6b300ee01f493686310f7e122200ac0170b5601ec228803100f224e430980150032191c01e804105ea44e42b3928f07d1005e03d803d007600fc8869059002e47a40d08888802f16ac03d8017111101ee2288031002a00642d5807904c2187c10880c3053500664d582c31211005622880310b56006c03c8077034601ec16c86b90dfa00ec00a8019007e010403e8285135e242435991dd20ce5e9c140922d243a17541b686a504ea261c318937d257a28ba142c0770062068c03d82d90b5600f401f828523ba445c17982f5243248741c6836d0896488a142c451006216ac03c8077034601ec16c803f25b101e603b81a300f60b6435c803d00762a9449782c3222e419c459819b234d006e2d586b9006211440d1807900ee00ec01f807b0db6006c19582d90cbe0db41428aa5125e267c161831d242a475c1409060850b00c422886a9050a0c64161964912110c6603d80790db60cac01d803f135624e4108831d23be09f4828428580ee00c40d1807b05b2114498e886d101a01e436d832b06fa1b04a7d89ab12720c74142401b8e5a16ac00d84510c8e1b0403d803100fa1ae436d85db06da0c6403b81a305b21e24bea803b007e1aa430985a723b654dc832921b05de5f5a3c4c03113a10c6601889d106321142396c07b006201f42d586b90db6176c3608451003600f401f87890e5a0b0c494891312121aa42d383770f1a522c17782f122151e26360803108a227ec4d5878d06b222ea396c03108a2006c0d1807700f60b6439689292f22244a396c07b006201f42d586b90db6176c228801b0e5a28044cf83772e011cb601f85a729f6476c1bb82111305197e018845100360df40b989fb12265c1450045ab8cbe16ac01881a300ee00fc03d82d923b9197e00d80311586197c22845ab803600c456184510b56197e16189408b57006c4da801b1282197c00d80311586114432381a300ee00ec020807b04c2186410882d9155e48948338fc50d6a16ac47a88331442108c413465f803600c456184510c8e00f401f8041158e1b0439691170cbe25044da86ab05e60844a9b8aaf0b3658f2396c0770062068c03d82d88cbf006c0188ac30c3225022d5c03f008244ac2be86112cc509fe17990688063006c32f8031136a09fc10897df155d09fe018801b1186197c01d803f20b202bc2d58a20806300c432f8451003600f401d80c304fe09ec83a902906da1cb410882f3140241b41bb838d20fd1cb6228864713ce260a13fc65f0062030c2288261007600fc82c827f05364a6c449429b807e47a41b686b908a2191c00b88b3113e0a6c1bb82df267a1e3435986bf10b5005e1b6803b007e416401e910d002e00540ca818b23050a6e228889f2e1a22fa061c03b007e4522018c03101860d54396954b00f201ec3c4832b05351e2601e803f05de0bc4886429b807a00fc8f282f5223d030e01883550e5a552c35c84510cbe098432381a30076006401f899f135e1e244c1897d263a0df4437966725ae4d041c2829b2caa234c06189a50a8e262c32596e713191e26018865f00f201dc03d807d06ba55da396c01b0062499432f403188a2197c130865900361cb40188871155e27e43c48ab88f1b0b7ca49478980362b1c36089b50c8e275cbe8837d05ba1eca018c01b0e5a26d444084510cbe098401e803b006200fc1088dcb0f1a1f54935944f07ea1e248ee910d20b20e4c1c791e523de4a6c8cf815304920e045874789807e47a2396c1f108a2191c32f82610d72006c1b6872d133e28041bb951705be1f14a4992d70d821b2414c8aa911ae2a82396c4510c8e197c130836d007600fc020861f0f121cb435282112616416421191f08d4b114413086471126260c352969e8f13068c00c80150cbe1144323826106da09d437e84632f8e187c01f8211261647747d5840d16251cb622882610c8e261c4ee8dcb0d4b0ddc99e8788850b1aa401f828523ae159c370465f8036197c0f889408cbf006c4a0862906aa1144323890906da244c1bb826905be49bca4987c50d821b2496b893d276e24d22eec91304d2121448744518346251c00d89770d7225ac2288211120911460d1801b12ee24140d1803b007e114438b89532a7e2232228c1a312c201e403b8017002a00fc03d807d06da253c228888e87d3068c1f4890489a7) (q (ReplayFast.packedGroup 6 0x13ee2a5800300b6017403080350ef21fc43af81f309f604c488191c722a2042ca50481580b60174030805f006e00e42cd8815107e00143bc81f3238215d48cf483f806e00e4929857523e5205630a85e10c7e1b241e48585103220d45b345778d6a141c36b86f10dea17242e583290aee11b44d54577ac6e11b414d456f8bc218fc364857714061884516853f0ade28943f188890f3a206497e4577945a18bc43b86b50a7e289428386d70dea15dc23b88d6902728dc43e8a710a7e294c404c46d08ce1eae46b88cc8f270bf43c9854114e11e4e2b685450f26150452447938f26150443c47938a0e1b5c35a86f50de217241948327011600e47ca8033006a03ec8148f450edb04449e7456d85fa1784553856d14c61da4562937f143618843b687e510c24d7435789ac8adb14fc53f42fd8bc21da417e861d0ada2b1450588110fce1db62b78a7e8adb0bf42f087930ad915be019803928c115b63b489d50ada1ac44d9456d8c3a00e401b856f10261eac2b688cd105515b601b8035062e22d44d942fd8bc21da43b68793143e275423a8ac10b3a184c2b68809102a20bc36488130f564e442ab82fd136520ae45e8a6885fb0f2401b80350d620b7441582fd09a20c5c5348507107d22f629f8a82916b0b7417e489186520c9c4e8483d8dde0e7a3c9c0370072580a3b6c5e10ed22b1430d8a0b0faa217c49d8769158a49dc4d64769806600dc01c876d26422a9c3b48a1b23fa26b41aa836d127649ac4fe861f102609943c947698eda29fc9908aa70c3a56ec70e8355117a1da449d476d8eda20f49908a70907b1db441e85570a4e548c96d95bb1c3a4fa4308835513e224b455188b104ca18dc2f8483dac1e4c84509476dac1e1db430e861f12291db60198039116a20f449094610fc61f54a91876c907b22d401a95bb06aa0db441e876913222794a9182df112229ea3b4c03700724a543ea87690ade19dc4c0483d8aca548c41e48b5ac1e228c50489152b7600d41b6898512ee276a448c59d12c920f601a88b9113a2244458859d05be25923b6c769135215b601b80390b3a15b22f0ca770bc222d23b4c03700721ac42b745e1907a2adc2f083552b7623ba2f0c033006a1db42f185e1126627dc0b881a50ed21fdc94592a292671db4499883d156e187c99f8a9e8cef19e433b8033006a05c40d2957d0ed11db63b6883d156e268c3588a9f0c5a4b6c477c53115191db641e8ab7006600dc01c803511de06943b693910fca15bca308a9f142e14ac1e29081226a463c8dd807f22ed23be0b5816f02e223bc4fb883d156e00cc01b803506da0e141a6834f05b6268c499825f05fe4f04146496d8c364f349c18a0a907b29dc41e8541147520f6019803912da20f450b8621142229da41ec83d08c62aca50ac03300721884a30496d92da22d2505c03700721ab42b7496d86d224ca41ec83d142e286453b483d8cb220f450a89f6907b24cc5108861107a282c3e3483d882a185401c8f950d5a2a7c3178961126625b450e883d0511288620a80391f2a208c51086ad153e18bc50e896112d928863c79391082a185401c8f95006e15bc54f862f12c225b44998289806600dc1444a1d8c7a18549a8859b2e0e24ca50cc615006600e4208842b0fca21849ae86af1345285650a8361116928565598615006600dc499826500f701ec1464a1188221c2497f842a94170da445a4a07ac56057c1959449028102460778239226602420fcc2f129b9005600a81f8940b00549624a01802a3d724fdc01526a927e600a955493cf005478d49e3802a2eaa4eec01526950cf600a833c93af0054a2a49d3802a5a124e8c015254d273600a9370831300540c449cb802a56b24e3c0152539270600a9284937f0054870449d802a12724ddc01526e5029e00a80a68f3300543cc484f802a213a4dcc015269926d600a931a882f005420b44ef802a13ba4d7c015257526ae00a92b0805f0054017408b802a022a4d2c6ff030d267ebb9837d06ee376a20fc0a5083d266630d86a928124f5498c48418aaa1ac416e8840931b1a7434a869b0d1a5ca24c5c015080e4d224c3c6171f2d0dee1bd9338903f188c40f472d82ae1cb24c1c0ed1fdd25f60828f3e92ef1ac4bec401784ca005a4b9c0492c6525c63508c5a92df1abcb62496b8d625bd24b2c61f274d258637f940e92b31abc73445e986e617a23d2c3570f4923b608088ec8f070fb43c1495581ea5f224a9c2a52b15253e07495a68937126cb9b494781ce5d12482c495120909ae135967c92831aaca7f493d8d624ea23d2c6b10f4924e63559528926b00e43e644a18d1a12822b8c23d0ae124be30b9612924756ec4919241254224a44978d8b0a623632497c21123de087412a839784a60e5a494cd8f06c62d3a491d2412542554c10d91ef2cce09e49119631069a0d3c347891d8bf649b20e8c91d237e074485d491d837a06ec868491786c24c5a489c86726b9243e10f887a9213125428187be920b014402685030dae13b247ac15902ae1b8a40fc26506be207a476c1972b3116fe2df93ae91af005494f48d38f5a038c06f84870902027c3279616918700546034725808e1c9411248bf80665f1245dc1ab026122ce0a9819b2c3e4b1a3eec7490fba031c00683ce9157057cb6881e12e79227e1d183ed0769224e0dd81ec911f) (ReplayFast.packedGroup 6 0x1784240888901b6197c5f748af8646270c68a88af17e120461b8954b06da0c8c40889e91ba20dfc1be8c03115e349a408d54b06da4c2445a8d7b165e373c20888b10fcf1894057859b0b863754a2788110fce10a245ad54b06da0c8c984952306aa0dfc1be88b10a7e170c2cd8371116a34943c88d2b119a0b7418b893c916b173432782d32e4203dc2f084811112036c60048b1aa960db4a91879d096d22be327976f05a617340f788a991ae0e7232fc52f0cbd228eaa5836d114632741ba8c8a9147548c45183750a623232451d5232a960db42988c9e91331abc1ad94f490f30db41cc48779d2e4482404c879126221dc6718cd90a82330c29f8809199d21e643c8cd919de323c0b98ca11c3a33c444c8cb30a4a14fc667889d89fe154a44cc6a7191e18842a0935d198614fc42f8ccf15ea33ac98c972708d633b2443c50700c21bd243fc527252d21f623e847b11ae1be4337839c90f3338c43bc53119b121d61348377067121a62ce944e90cf0674826486386da07c241fc2e902fe0d3241dc10d030920ae87d819f203d205618e86c70dc50ee61b686b324da17ec1a582e90d420d3caa985f31056060440a82b5057a012c01783990b924f3c1dc8513097d20561b686b324da17ec1a58697009e20ec40a915690770db421585c9073520ae359926d0bf617cc2c48185013a0ae415e82cf0b9210ac11748138daa4e4496b944f2856204c40ac24f04a21bca409c21f045620841b895528ad35d5ca8085688d4b17ec1b68385069e06041a582e92aa618c4057854b0c5217e42f987fd06c614c44ca802f0a6e14d46d28da90d4a0f741dc94e88fff5a4443747fd8c6258fc83a47e3810e5052201c40309791ede28184ff08591e4e31f863928791e461ba837d19fd1e0607f95988ee3157435a86a2825f1acc941400b84721e043a380c50012002c097476f820a133445d476b81ce5ad44a347698d9a1b5c28188cd092a0c5c188812b09d519de13683830571192e36a831706520c9c187821f0b32165415e82b501ea26aa2f0c3fb08ae586a2e4c2d111ae0e62215c6d50b821122191d54b0c520c8a199c36d1b250c8e36a85bb27620e4c96e430182e2245a125c0d103c508b6125822c85ff1bf432586290c1d0bf693f95d885ef1aec25f428d881253a20d3c4090911069605787e50f1e515c213417d8c4a1e3c3f280af252501ee161968880bf04a4014821480bb13bc1d6405b860e25f2001c62f0dfe183c13983bd005d00062f0805b05ee0d5403d8001153614c45414001806e00d44b680010c46221c48386af121a0b746e64001865a00dc01c803505fa0ccc1468001132e249c4578a0f0d5e4a5471e89c4800300dc01a842b0d5e0004382885f0f4e226416e82fe80031abc001800100ba017c0198037006a4fac42f88630f4e1dbc17f8301034e069416e832303ce05f2215c9a90b86189c9c7897b128a219c384428d866619dc3b4828d0f221dbc21585c88ed354445494677aa2222e2146c28d0ee221949f585c9aa2226a2146c033006e00d40d381a503ce05ac215890710ea23444d4828d13ba09844a2442b806a00cc0d281a703ce0cb4001800100ba017c01b86af27d6217c3d382ff06020b74191817d8f6e1d94298817c866700cc01b8035125a22c44ce8a8924ee1abc430885f10c61e3c3d3876f051a0bfc0d381a504c20b6c16e81e702d625a43fe8bf485fb00cc01b80350b921c2443088630f1e1dbc17e842b066624b4458899d050e069c0d286af1b9a25a40f3816b05b61ff4475442b8e12218c3b788610f1e00cc01b8035122a2614451828d050e1abc6e681a504be10ac4a84333aa1e0cca2e4c033006e00d44cb8927115e1abc93b886110be218c3c787a70ede0a3414382ff034a097c4b1842b85b605ac1c18352866718dc470407b8bc20bdc1aa807b13fe24fc31f973113a901ee03d888712220ccc31f848512190cce01980350bc61c2442c88630ba61dbc98a8333034901ee03d826513d614c44f2407b8c4600cc01b807a85fb188438488610fca172217bc36d2a7a1acc37e835500723e5401b803505fa27944ed889d130224444f592950f4e14bc4f086d7092a2334351831705b60bda17ec033007200d421582fd1322261448381710c4a0694bb69460885700cc01b80391152228c44384110c4a099414687ff08550bf616f8033006e00d433b82fd124119de0198037007200d433b876b252a06940b88a088cef099416f8033006e00e401a87a705fe19dc50492710f221f9c21342898c320a222e4c0330072109a2b7c6d70a0e41722b6c0fb09050f0e04b818285fb05c433b96b080b715b42f0876905fa016c55683c3105513ee07c82d880c311b403043c38d6a21fc28386d72732417437a89b30b92172c56083170652235c4ea83c3120215242bb8a4287870b742cd887f006e00e401a846d148627444e38a1f125e1f8c3d3881905ee04b41aa964112e9016e2b682fd0f26204c2b7846b00b60f0c53d859b0c2a00cc01c84611412109c41d8b668787016c2b682fd0f26204c2b788790a1e11b437c806188ce235a02dc56d05fa1e4c409856f0aee11ac35a854b0002016c02e806100be00cc01c853f0a86297446f881509f61d2400280c7107e21a41e1908328da434a41fc9bd0bc200dc8f990d5255a036c907822112ad)))) (q (q (ReplayFast.packedGroup 6 0x190caa583230f5e09941aa89a71b0a18ccb1d8da700ee1f123d7d54b0b4205d4321865f0e3f0d5431f931504ca18742aa886f10d6597c93982c08b430c54a91890b18f6168431997708b430c54000952318f61acc37a86d70a6a31da18ad54b06aa197c3218175000209fca9183230e3e16843d7879d119a173418b838d0726235c19a83150c9e3fa23d7c5a12a464dda2d0c1750002548c321954b06aa197c13f871f0b4118ce23486328e3f24ac49289050a5e247a2d0c4690b4218ce23788d68b43552c1aa865f0c8605d4000827f2a4623342d085e9ae5a335a2d0c0012a960d5432f864302ea09fc19cc5350a62332a13fc2df2a72545c2cd87c50f861be49c887a7062e268203bc555101d0006aa58175064618a4319865f05c2000403b9523119a4dda107cea50a7614dc29a8c208003159425484ad0db6000432c832729460e341c9821d271e506cb1f8551115e039407b88a904fe16842f4820f0672159c90f907703365e8a19cd07d244209ec19c45e9a37a159c8db45a1a25e159c894420f8422083c02381510672159c90f90772b0e066c2d08af6867341f491090cf0336588a13fc04723da467488491d923d642fc1fa824702a20a549d640778c52552c326807729464d5a03bc6292a960b84326963f0c6605d42b284a9095a197c36d832300020ce49c7867125ba4aa416a838f0dae087403b85e9116247b48e791e1221247ac82a83f50492011c0ab827f01da217499a8307035250748ac427f833609fc82a45e9a352467417990fa80ef193431483390ce20b5423784690bd20ce432686290ce211bc9c784690c86145416a82bf137255dc485897f00ee252219cc63308de154419c851513ce266c46689950a5e263a19cc59b02ea190c32f95390a2a279c19c892a8bd30b844c4851501150ce628a89e70a62249219ac5310a82330218dcc252f8214c429d8c22862b336c63485e919150b36ae695cf03150b06132951725be36020bad54b0c5218cc45c85c327120c5432181750cbe0b0419186db00024e3c16695231a5a4dea18ac5c30c9a575c1c984a90df10b862958632859b170c9c483af06320824319954b06aa0b346c095170f8a05f42958de2859b09942e19389075e0c6410486332a960d5432c86db05c60cd43e2934102fa0b3421a8d9a859b0b349848d36859b4c24506831b1d1105d6321865f2a960d5416682e118f2322c0ba926e85c3190c1668269058222e42e1865f2a960d540b8833902ea14fc3ce8c88859b22e416086290b864e3c321865f18c2318c634871f02eb190c45c85c30c524e3c0ba8269059905d631488b90b864e3c0ba82cdaa4653e463541758cbe1f0c9b4864305c61b340ba87c511721b6caa5832300020d5432c82cd126e0c5419383290726575c4e6864d1a5a0b8466243158b860c8c96e86d719a214fc66d42cd8c8e1b349a092d7044217a4018812d0f5e0a749898249029a03ac1f882cc858322e42e18629271e190c32f954b06aa0c8c40082c115ce2b8c57b86cd1976191c11085e900621f143d78317057e4b5c9a092dd2bae0a7498986d70c9a113426b8cbc858318a445c85c3271e552c32188010cbe0d5416083352a2e0b8c58c42c19172170c314938f0c86197c36d954b064600041aa86590f8a1f0c9a09369116e2c6457f8b27112a0b8c36682210bd200c40969313062a4e8416083f1029a200a45bd54b06aa190c45c86290b864e3c3e187a70632082416f88d1116e23ac59a85450a6a2ccc2358b3891d7170c359939911c32ce446fc531166d2346a8d8b0305f22c3418b853525ba1b5c58448b78cbe1f0c9b486db0cb20c8caa583550c66000432188b90b861f149a086cd05be05d43f29389063622dc46882d705aa0e4c96e86f90dae1e645bf8535172923461d795d7086a19345b08b710c4a584a18dc2210bd200c4096931327420c6c16083f1100522e640486430cbe18cc19188b911a2548c46f852b1d0d237e191865f0c86202445c88d114ea3bc46db85570c7e545c3e297191d6211a4a44935f08de1eaa468c8d12a4614c478248d1aa960d5431985570c7e14c445e852b2a463a4245ec2650c4a17c245cc265173a2c942ab863f2612545c5c48b5f0f8a1894b2f48b58a7e326a458c8b10ace48c2458d12f05e648ca457c6710c9a4e6a454d1cf2342482c903910f2186090c2b383f502a2010c40146438c86170c45846438c8622c2413cdcf05ba3622321d54b06da0c8c321864f05a6548c98488269147362c16e8dd0904f12dc4668889071a1784b9046439146552c1b6864318e21f9e16e8c828c87228c2cd954b06da0c8c4fb85570fce0b7467f8d8f0c8604b413093090c3e205c4138d8b082236223f3d54b06da35ec59793091ba2373c20887e69147166caa5836d064627dc32f83550d6622bc45488a30dea0c5c45a88b9268635ec49e8dd4917333fc49e8d2a916b320c9a18c64915322bcaa586b311520e3437a88a38dae552c1b688a285630ac43d6860e91530b4c32785cd06465c8402580f7115122beaa5836d0a06228ea9184b68cbf197c451481186ee0dd4631465fa612548c1b8954b06da0d54314832310220ddc1ba8379115e197c3ce938f1a2614bc68b465f86f20dd41bb82650b86197c68d8d191a1e2c042ab863f0c3e17c232fc5cd06e2193c169972101ee) (ReplayFast.packedGroup 6 0x9cab984bf2b82027440788792e5a190a13fc6b324da199448092a10b924c34035800100c222dc1cd91f904fe23ba38fc0f703ae4f941c1818684ff05ac2ee871f10f209fa486c1d70735241e2368467011524062fc85f30096014422f48ef91722346ad588bd8bbe222245cd72b0a6214d46d448798f5e14c429a8385070e38e46a495fd1be509fe43c8385096e190c13f93628e3f1b5c274871f0de20f8c9eb48b78d6649b42f98329064e17ec2fc85f5261a000437e8391101e012c07a895305b2022cb25973d0e3e22be3d7887990f23b1c61d48798a865bca332d5bb0cc921deadb85430a922daa415c82b208a46bc0d090fa905721dc0ce882a8fbf5d945bc466580021acc986847e8c87335c7748e4504ff0d5c13f45c980021acc37a86d50df2172495088072376583447745c980024a8437c86b30dea1b54969839e88470e5c42d8ea30a8e308a1cbc53f0a86150461043318c7e2002197c555100104be1be830881872d2c1ba8b3680d756ec45786b324da0dc445c85c900d6190c16882cf0cbe00043f9832f057e0e5c98680c30c224a843f194cd080e100446886950daa0cc48fb91cd211a495c332819f050220c40978af70846581a198c879066216743ef908323e24704140819f15ed1f7e2b387de90f320241ab97088fbf21e48c142a58502159c404406b917222bc1cb83710d664c34061800123d241d492680370486533423f88b7080e0fec20083eb088e0a449239245248601248da80ed02b252dc03587470fbe03241e890cd054a481245cc8af0d664c340008409299921e68dd84be8b9322bc1b886b324da17ec95080011172197c45e834b0d2e1a8417485c910f24f3c22494b311df101425f48d1834e262c37848bd915e0dc445c82d1059e1acc936865f072e4c3406192a1000222f419488d7034e262c20086f10daa27dc46891e920b2467c8fb819f2ada2d42468d2a111a241d4841908d0ace24a440448d18d661bc436b92a1261a2344475cc9f0a6a326a468c281248649342b38b4f015e38a245ec371073122e600086b3261a0dc445b88ae9163020c45848b7a9ee5334458c08905b122be1b8839a91534ddc44ac6d72ea52176a7b8488901f117ca7b97108c872044196864306ba1e4458c439786e24a8410e8327072d200e31c880186ba22f23e1c3751be11ebe29d85350a6230ba38fc6d72dba1bc232fc5fb0be65cca321c357102118ce632837d1905187e30f8d2906fa374a30fc37706ea345a1bdc37b0bdf01dc1ba86331bc90dee03b837b06fa17bc6e792a100ee07fc1b895531bce086c598821106c647a21bdc37b1a6e14c469c45ef86da373a1bdc37b06da168671385311c490dee03b81ff06e21acc93692a10be617ec18a83b91c5208448f4836316890c56aac821d059e0ad20ffc371025e3264642837d0772319a097c375190901de03b886b24e604bca8b82df03fe0d5419b8aeb02e232ba0ffd2732a2e0b7c5758359282617bc5db8c67070e4902097c07710de04bc16d82dd190a373c9c880010d660db4a02926d254237ac68785f31bce204c4348de8825f01dc4379341000204bc6588cb719320db49508c85101207fc34b86d5280a32d4b238c6683ff3214359836d24da18442f992a1000232dc404863910da4da44378823268207fc18b830f043e0c542ca8cb50b3a591c928838318cd0c56aa48cb683ff21e41c2853b176d04be0978077062a0dec436936910de4b5c9c881ff13ee37a41b686cd2542248c74c8383070a513c69e8c190b360b0c13092dd2c124abc18b81b3062107fe03b831506f621bc96b939110d207fc1b692a11bce5aec49183831a7507fe03b886d26d2389c6e785350ed2388a097c077062a0dec36b812f1c4e14d4711412f8dae1a5c03b886d26d221bc9c8836d025e501495085a110d207fc6f345a19cfa14fc744437b90da4da40008e2d1d3e0db46f585a10d2e1b5c09794051cfe306c1bd8d3e8b434a8474d85d30d66187c1b18b62862b01dc436936910de4e4400086b30daa0c8c18a8e2d1d360db4a27926d1bd6166c2f992dd0b2a0c5c10f830e86471b542af86fd27d216dc9fd84a527110c5630c86d500ee21bc35983151c520db431c926d124617cc1c18d3b05860984b5143158daa01dc436936910de4b5c9c885d30d66084430f944f06aa166c93692dd0be60c5c1938595043a087c410830f1b9e343c1c191ee861f1b3418742e18b3a54e20bad3e90c5a1acc37e817483ff39ec60b837b1a7505d637a92dd093e12a4a4196cd03fe15fa03bc17500ee000418a82df06ae545c94583231d2a186417093151d250b8635986d50ca24f241708e90864700042d083228c3f187c9e442e18daa0b822d0c3570c725cc43194315862a168436686338a62378a2d0c31500024bac191c5311d150c5603b8e2706da4a8474882111d0a150c60a812f070a0b9c5ae821b06c6479a0bac1751ce61504742417580ee05d41ab8537000239d431c97311bbd0b862db92e682eb14dc710836d0a76248c1c28c0e80ef32c42988cae80031accaa583550cbe190c0ba82e10002548c03b832304fe246465885370a6a32ac18a8cac864736744c485370a6a365c6cc83158c664a1a03bc6430b420c54a91800102ea197caa583230d6601dc37a86d70e3e370c6d6852f1b7101de2d0831502ea)) (q (ReplayFast.packedGroup 6 0xdec6348c8b04d216a2146c59b06460c5c175803d06da0d54000828c86470bac01e836d00020c8c25288b886470e9cbbd426b8d42194c13596c309de033446b41ff834a00f424581a70b364c241b6800103fe0c8c1d38c6f05c631c2191c681094a172c19180af06660b8c6c083311b090cce45186a50665129616f82dd11a2209c6ec87f3165d07fe18b859b05d600f41b68355000207fc146c8b9127a12944888265007a0d5400085ef051a05c43e49776894b2d3c7148e5d0fe6391a0ffc8092ef60bac01e836d03fe1ac42e484a511d517266458c8d0a5e3222252c4a506f6336a252d42f0ff612942e4853519951726297977715dd1296579977719ad0e9e16f87e6864735f41718d8885c30b7c321428d8cb62e7a0d3c6b30a4e143ca9341a5a61200f41b680010d661bf40d2951f094200ac14681a70a4e143c72984bd0daa201c094428d8dce1ff203bc03d06da0d540008076834f4c240d28405074e177c175800126ee0a3432885d5010212220d2c2e126120bac01e836d00021acc37e93e926420c8c0d288af1152069c07b824b03ba05ac43c4323875e3e5437384a5115e172445541a5a7d212a41759309064612d4316932105c20ebc7ca803d06da0d5400086b302ea1afc457885d1152069c037824b110e0dc40d248ab871a077a443c40502d221fe1c3845090bb00f41b68d9d0bde389a409c0f50115203e88f910321e240a488990e70322016a2e4c1190b9120060578bb885c300f498482eb06da000435986fd05c2200499088ae85c300f498482eb06da000435986fd05c2200499093769003547c250802b0ffa050436a88068fe702bc35245cb86aa2c645948b1b2ec22b92170d309007a0db435986fd05c21b5419184a10ff90b86984800105c221fc3f142e185d600f402683af1f2a1014984836d06aa000435986fd028200ac014811329ca0f1c35f862d2642172cb3980d103c20dc41c381a500ef01dc63982e11b11069625b8793034a5cc41bd8c790f1a31a21bdc53f0a6233320d2c793034a3234160c5311915069613281a52d9e545c1608801163106963e281a516722cdc2978b3485d700f41b686b30dfa1b5c1bd84210fe6241424a879d119a0c9c194838d101656ac20293370ffa0c8c3b883bf112a04ec1758025031622240f080d107cd202e36b84fd2ea51ff61d7951f1f2a4e8a352c6172a2a54621bdc6a5261221fc1bd47f38dae000435986fd120a1e7446693e10652235c9f6973d2ea51a9601e836d0d4a4c246c446a5807a0d54000930918e60b861708d9e8cb75d8459d464385ba374a2fcc04f04a2022a228c9bb07390cd615988ab03b50cbe2988af083ff07fc03b42e18c725cc46be427f8c721b34035c66325de4baa01ec6b3254249b42fc832f007a0cd40358b8906c602bc3fe406b866a0cbc01e85f904fe01ac359926d0bf64a8438a800105c2005c32184511c95190ea6f835104361a5c17486430b2b12b4a9242e1866a0cbc10886b1007a09fc03586b324da18442f98001171a0b845a5932b06122cdc405931d1716204c43742e185c222dc36a8b8a866b00f40008cdd2542202403586b324da1844add8cd70a6a14dc6658cbf19161b34975886f10462d9c2cd859d2ee900f613f86b324da17ec01e834f06a20e1434b86a105d20cd429885430a7e2ef44738bb8866b00f42a18531066a1acc93685fb04fe0d3c1c2932b0bf2104419795bb179a2b5c3239656866b00f413f86b324da17ec1a882e90d421a5c1a783852542150c29f833511ce30ca19ac5311d7100f619a803d065e09fc95080012b7616542988e508b2b196c22885311ca911461b1821125421144926952b23d11146359926d0be64a8438a859b08a2167425689f70c861b5410b85948cb714c45a6403d865e17e403586b324da1844950930d00020b7c1ab82652a2e1f143c795bb0d4a155400b9539007a372cb2f86d50cb618fc5d246a58d4a02bc0b8966a8d4b14c45c943358a7e14c495086b3000256ec19a8ccd1112140c1dc88cc865f0cbc63c86a50dae14fc63b46a592161acc29885410a7e31ec63a888718ed0cbe19785f90d6649b4add8db5164202bc3528d8b06ba1ff2352c32f04fe1acc93685fb069e0e1429d8bdc865f17e413f92a1000256ec35287f30c7214c46e08b23065e36323f9cd9316521fcc0b8918a8d4b56ec13f86b324da17ec1a783850a625d0a321c3630422441c8bf818f233517e603586b3261a17e448b8d9a8bf301ac359930d2b7601dc2988d9c84ff56ec2fc86b30e2a09fc25692a1261a23ba2fcc6b324da17cc352827f0e2a4c34b34806b0bf217d495080010dfa2464add8407122a140c24f937b115e240442e880f0c8624340c4839890bb0e140eb802708be571408c885d0d452466359930d00d6245eadd8076922b335c7748b87002e08441b180af1c8a54fcb28906e90bb0e142e446a590ba09fc29a853100d61acc986854b00ee4a84936850326be2de466580170d4a12da488c8091c8e380477983572ec1234616f88a2916f0b7c01ec357007921763d7850304fd199608c86a30b934fdc0c5427f8b921acc93686651202018413f4643901e03d41cd43b98dae0f8c1ec93dc84ff1acc98692a10b9247e4468866504fe49b42f9806b0bf200044778643115e0e1442e839b077222c2321c8d102d6) (q (ReplayFast.packedGroup 6 0x28660cd819d20c506660cc8a1920e206448c44a1983262862513c1871071283e5138a0e807728bc01d819120350eee2fa86050889017620b83bb00b9244641f81409117554c41f89108ffb1ff444548b7860e002a385c70b21de064481248a982ce0caa41cc839115222dc81a90e8945f00ec8754a2d848a24d2513d02720e6066c8924a21811253422a7c9e512fe18542a78708943f3d647978a1d9eae3ca40c78f2c83cf079c4d44a1b84b6204a50cc19f207906668d89049033245ea50bd0310336439208cc11906825c52509d1c92112067c9244a119426284487f4a13a246067c0ce9024942342e48244a0fa36644040d0904a93231964507498193022642507d5952add079e0f3897e941b063c4fd4a0b82ca4f0a504d5d303c5281e0fe821a940b184c354953b2a89280e5da835b178527fe67d835b194d27f635d84c080bb017401749fb92d227c6965806893d70584ae948c18c2a186446049e98c2a2c444f049e59cb65a5478c49e18d5e1f1a4eec1572661276e044821c93ab102c99749c5806a00e40199020911f0854a54888e80ef093c03b4991932243740a690f6938700d401b8033203126f62ce85a71c3526ce4c18774935326a462985a318a126b670c8e151dfe385a451c305061647fa0e5c8a3039526a62d397509347268c1f349a7812625124d1c5612745266e022899a910f17642e882572371072ea3588872152072c8a1498182a226021dbc14b2df607aa05bc3f50ace0edc05b49a1811e06cc96380c50eea0b0cabc40c9811e00cc39a80c90e7e0b0c058499d81ca1222447c5630d4509e613c88088193223c3a180c89337011c021909e8fa7013c126808a876f1cfc3e983b6932f00d4acb47bb84921eea4cac15522311d5e3ab89ba92ff25fc216499182a605440a4914a931f3f247e386a29027012c40948a3910e228c0dc81b521312626864949d20cd26164da928c92f725ec85880e7208126060ab814b21c525fe2d196f0903f1854331883324e61ca49e687c710121a9c40f8e5e92f703b4074900c92ef185435392f092eb18e45b381ff1cc9101620283a50bbe16dc1f3496da1f21222192c24506491d5e32996c2864b054c3ab832487f301441fc808a92d305440f549658b4e167467940b784f602da4b1c0eb01de4022099c0ff026525460af95d2929345cc0d990da928b031c3a18f8e927f45044969172927701247cf47bb87ee1eea49bc293052e4242499c297018924c63f1813c925f03ec244492d8a361314495c83728e652aa494c3fd09be249e0b0851a924b5e7c75a492386ea0ddc68a492183aa50da48fd201047248620fdc1fb25992466178836a817752d405d40c583d64d9c06249179e7a2d5248ac24d04551ef60a4830503461ef41904911a85a00ba485c6570c1d2416174897092032b7c0578bc091df381c38d96bd1abd20e6454819f107123ae18e8221061d239eaa983852cb523462d39538918f1e54a0284f110f60b3c8ab48b7832e066480b48a9a0864072451d14522f206cc8554887910e07140d781c12135221ea3581ad0356428a005c295001521fe43f81c72fb521fe85481cd228504d60a6813490fb090412291dc90f314c45bc485daf0610b21ddc3bb005d213e29f80c2904f04e40b443bf877e15f2408c14103b51ff6450835f118d1fee43e847b08fa213c46b82d507391fce4fd896080db09940364739a516174c17183750e711f9e31c87be8f93188c54c47bf84ca0d7c24246e7a8664c72359c4950a0212fa352c10d28dd196e0258a048c871004a66463383fa08520aac15502b2056c87b40a3813a028c15c462d87ee05642a680588bdf10e4b1f45cb81f61004af145c982b24d622d4c4210e8113be07b804b02ce230a252c575042d1286089966488a303fcae1442b97ee0c7438d4403810a5ce21d3c5411c650cce15f839c86632bbc175c53f15e109ae5ac853f16b507be28c887e834f58ec66941a58a7e38120bac8110c6501de101822e80034c2400093210a4e143c0d381a509421be43df93cf005655ca02bc171181100061758001115d00f619c85e8800301dc1989309007a0db400083330caa036c02b86d502ea09ac9e881ef066b0224244405781b6195401e836d0d661bf41d3855f08565b0c02b89ed08a1015e1c9833500ae5aa21d3c0db0caa00f41b6817504d64b7419393d084d70e4c16782d10df2145428995cf137657340c58b0680ef09ac03b437b810e04a4201433385d64dda03bc03d06da187c000803d06da0bac2f4930900ee0a3419188b919ee12dc170967086634c24175803d06da00041b8838700ee09ac45c8cf7096e0b8414683232ce217a2191cb7b0a7e2e1a146cd4b0a7e355a135c2eb007a0db41aa8001067214c429a8cf7096e5d846f941ff8d9a1b243658df682eb07fc01e81a5034e0bac1b680010d660e740ba86950dca12fc25c84fd0e1e0a34b6680250052062c135428d89fa201c8dd826a82eb096c9c6817527c617520ffc1a500021acc37e83290dce1bbc0ff84bf279e571c00f93ed118507fe37786e7007a0e341948327034a069c175836d0dfa1a8434e8499140e571c25d870f03fe5b3401295c104d7077c45741ff834a00f4373848b07260e340d3930905d607fc215826b051a2024191837b18f10c8e2aa82eb007a0db41aa86b111d6) (ReplayFast.packedGroup 6 0x1cb6571893280fb140c396807d05fa140432c94c7125e514c9a88c7516c2290a396c07d0a02140c17e865901f6531c497872d28a64d44b418aa680fb01f417e89bd286e5b5a4dec50300fa24a417e865918c6314ca1b89bc98a719642798ba528a6316c62949bd80fa141417e8963225a2c3457f407d8a0a140428182fd00fa061ca088345073a46ecb6b893326a226f40e880f727ca26bcb3f407d8a060bf464784b124aa49848e591712456422c8ca83f5048e01f2647c5050a0228cc0e1893326a226f263ac11328dd318e98486bb08fe318c51d4c73935224fa635caa50bf24c42633caa903860eea4decad9137a24fa499c4070cb224bc51d96d701ee24ca632c5d128a252fc128931098c71c4407b8f1298b714ec2a18b8698a72b7c6298ae083cf079c2a74c539dfe2b6a449c0e9112529ee0bf8a7a932b05444ca40a5814a062a3b7c1590edd01ee30c807a9177052c45d485b8a82216a4c1c19b130506360e9818c8267052409943bf8d7a0efa17fc55f05fd314612a82149403012c500449b8836126a055c617015530ce0a7969c984b185cba748bf81da22fa60bc6af1fed302631b8f1e93971bfc4e54c079f3606c47c14b61a39606c48ca4b0da1b2472c0d6919495cf0d041ce4a71a346457c0d990c6936706dc0dd90a491572dec0c343bb95aa14c456b42fd85fa0eec27e91f9115513be8e283b123810eee17e83bb0cb2140c24a81a909de2e9407b8a3b28a6108457194e309835b5c4c8908d239a45044d992f487770bf41dd82fd2dae06a41c684c09343111ca298991161a42321ddd683077525b60f1967b022600ba260c963249e422c89f91cb2456130486c493392c62682260c15112650eee1c681e085fb13041dd82fd01f61cb43e6c4fd03b91cb604a80b88c134c2405f44c18cb20eec280892f05fa141407d84952ad6130478b808b046a1084a7181dd09be44fc01a913f247a48ac86c925924aa054c07587cc89672d8489f8a7124790eee39682fd0cb20eec51d847f00de03dc0ee84e10216137c05384b3141617de2ff860908bd0eee203872d05fa196428184b107762e94068896d0c5e125432c8aa9073a07642f385d1132249821ddc72d096217dc17e83bb096607742708a0a8bef17dc30484448e5b0bf428081a90cb20e74396848901ca2bfa396c70b0a0614042828495035219642108ae315ce1cb40ec85e70ba22eae4c8893e95cf19645d2872c8e97469c83391170e82461239ecafb15d205cc573472d92c646548e5913f21b248f484595e90e7a1cb217ec2fd03ae0e7217ed6830e962eac5fa844705f92eae5d5874b8a0a46ea164c0eb01961d2c16442fd83521314845913f21b245c417e883697eb07541ce49a1a39626849154989a99e2622290c1eb0a421dcc122874320da251c8654305a4464584182921897575b5c5924ba581ee4d4a5cfcb7b0dfa19925bfc4e103c52dee37f944496bf1bfc5af4b6192d207ac0ab911a96bf0d0c4fc86a2965314dc2988d428e931d2441b475b906e1d643b989688e931d6c3af8ef70e922c9eb6f82c3128d2c9659285370a622daa499c08f12652c965b68541170d2c668d390bb01d6002a181c30506064572586d49d21b52c0e14a905a945b447c89c8a2d22752bfe89f91cb146627ec8ca456baa0215aa571c6bd29d52b1ea44935e958b2b142a0853f1d552b1675a85451d99213697592ef10992b0e27e81de95833a1429f8e78957317cc2fd82b4956f05440924ab5aaba077243cc3230a6a21e2559d40706a50af615e887b29312abe7f081931efd2ab6b188a108f1b1b2c3c646018c26186440441c38c0245f40e191509553472c845819123292a9e43f8a42954b102cb3b85d091e3102c4784aa3837606dc8534aa181da02ca300c1b10c012a7e1b7839e953b45440e690ba92cb259440442b185622152397c72f23692a6e9da8a55914a29548784a99a066066c8734a97848208ec8ea497b80020dba4b1c96312f52a560cf819d20512a4e2a8847e934326848b84a8f87ea0fc49294a8d82a2055c88f4601836e451a257c5fd095e1802544c0010a592a1612c88a89507079c541908c929325248e64a8383364502540c4ab0d4529fe07480ed20251806351849f0c0129f60cd90668017469c85d8a7722a2002c8d14a7b83020b9c0174a79ac620e7253bd1ad22a20c1c8d14a7595be2b340b98ace94e708041154a71ac3e47d2537c18f033a462a535cbe717620d7c5ea403b807645d22c1c583245921f643e891e94d33d1c7a44a659eca3d3250fca1f0c1e10ec385496381e2258a407c80f14be4eca531c195032e41d252fc80f14bb063c52ac19b207d294e8469141239a1d048cb4a4f8296055c8b24583a3f6160c91346018be618023ded1d522264834900915f05e61ef2525c30b060e48d2524d1cb2496064c8ca4a45817e20e20dac1b5038345f48a881c1237d290e4d4926084df12cc50541b584de46340da914684df06bc1374a4180ea01c428d4a378a36059c1ce49a18296422c4d090d890ff21fc51b90ad0366451a51ed7a7245928ee20384889473095c9fc4a37835a06ac85343e981ea0fa2517ca2f234d1c2e38591ca946744fc8e5818f232928be88b818f230926f62d38ade935b26f44d64a19945e286480d819f222928be8d29041034243d245bc14d116d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x125401d86d90a5a12ac5cf400b801e528c32c807d001e140c28282c712c6319493c840b095612a410280e5087600ec39686d9042e06a421084ad098a0e744c083872b6a2c94a53858b0016046454c82ad1e8a3d8c3358f54842f0754a51839c80771964007840b00fa532401d42058ba218bc552403b80761964281800f18ca01f425484950956102c10b848911021b64102852c842f31942548505092a12ac20584ad0c5e10bc1638aa52aa20394a5186d912c60e740ca8b25042e1a8a01dc6590a06003c282807d095600ec270892905fa0b1454985f71a150bf632c8c65095218bc18d8465148506567a28f831f36301c7b180ed032a27ea102c6fd0e1e1a8caa893f90afd00ee32c807d001e00ec078c40b2991031e5ba8b4702e62cca01dc1a9001e102c03e8503095a0814282803b22fa440c8a893bb125900ee102800f0a06102c03e84ad0cb2077c1c68387007603c455386590842031c52f8251294e49e4a284205801e01f428184ad125212a4a518205234e45f48e29103235a41348e093bb020201240a9824501de0fb4ad14205801e140ca518204858f12ac2548c650876554432d403b895a06a432c803b058e461488b899d13f5081603e84ad09521964255892909b60e740ec838512c60ecc17e81a908422a345168a5d04090ece1ce81d9070a12ac49484db095a196416382fd947611fc44085f715550b1e210874a858b03dc51d4205951a262410282c7058a1482102c9c500aa07ac99a87751dee0ecc1f690d305fa420a06bc42f086a2e9422983ad01ae081401743b3a32244ecaf4908485fb1dcc3ba87431dee2c9a156ca7d222d085e407821704064ae450f40c7930206a426282ad234e413407780c6855b0ab48b09067230a03b454e42ad81e20bf415681ea85fb03c4873914720660eccaf442ad8ee61d6441b813115c6041480a4217855a29ca072d31108ca17e2063d103209a45f445d9150816f02dc7bb81c71e9d02de0d881bb1e95003e03e85030ebe003c32c879f0a5a1bf423f9453088e28ec07b80e5010206a425484950956101c25694c9098a02dc2708929111e031c22c92c312c902de03e875f001e1964296870f0dfa11fc2238a3b01ee03940d484a90956101c25694c9098a2a9c0f183410e9a031c10b40b58a9e4732007c75f035201f42548505092a12ac2818407095a1964a648355098a10849a8852b016a121ca5f80e509de1b6417e8217001e40cc8b9916122d63dcc54c80b7111e456a007c659080e532400742fd8db224a42c98cc70bfe0bf425744ef8cb20d5403e85030a0a12a43af93510a5602d45d294bf087610840d484950956101c25694c909e613142d5874909c224a409d81d516f613bc0c58025045e0acc32b96271e8a3d8c0cd8b248e93101c25686592992295410b45ab94a624fc2a740b5884206a420384ad0cb2532427984c5088e514c2d5896313421d242a780c709be02d22d5c4210352101c25686592992115c2d5893f03a629565d580b59532003e00780b4927f294c52a89908ebf141403e84ab0a06101c32c94c90ebe28ec23f80e501ee111ca29879f127e2a3ca0881d0951f2a3c0e1493f80fa12a428284ad135213148e684591506137c49f479f89524e24296475f80fa12a424a84ab0a06101c2568659299210849a8852b0ebe1e7c18d4a8f89c2301c685499383ce294a3cfc35509e6111ca2981e70e92294c4a484e11155079e0f389908ebf4d442108659098a2e9422b94530b562a0c629474d89ba1154b544217842e45423a4c3d323991cfe22887338eb21dcc97a41e5a9c645dc0f2473199ea317a335c1cd0e9113be8e290bb089a13ba2d5c659174a111c27740c983364bd4b918775058e19aa063c4590192419c9139225018e432222cd08d24b6495c06390da8193271454782470192001c0a890292272425c063c783011e1d34063400780aa1cd400387270e8e1f5c063878321a5032602a913b210a089486a815101910f4e846914124f6436a147c1a9200e06ec0de90db07a649420faca8f048e03c402489c5296e1c9c39887770e7e1f5c3e8828f210644e40cd81f5016614e400343d3974a03dc22c82b087673bdc3ba92f48747420c0cd9138851f0e8ca5e83d2844b44ec0cd9084842f1e7c022904d220647348d391c1029220dc12380ef21e502d60a58045222e419c9169225106e03b40cd83f50ebe16ac4c991dd047a085c8fd400f81e2052c21086592992003c846914103362bfa007c0f10296011432c94c9086a27142108247191e3264814913907ea1ccc39887270f0a3bdc3e88759026200240078011016a0a3c1d982c3221a167410b8225222532660a58045106e066c3af95f52105323e078814b0cb253242108435191e2bfc8144c8f848e03c40a5883713261d641fa8773258e420a57fc1eb15c71dcc3ba87591dee57240984aa7947603dc0ee4aa3829607aa54ec14b020a257409848bb906e4d84af4443f820a22ea17ec203257101f680082fd00fa102c281865901f655aca63892f087e3194521c40b0a0a1af463549bd95462a72396c49528221cb41ce86d929751cb6a0888ab073a1af4a5942fd80fa140c17e865918ca125435e872d09c222aca1b8ae3147603945b08afe8e5b196417e850300fa141424a8c650e5a46ec633493398b60eea137d00304dd) (ReplayFast.packedGroup 6 0x574c0a0955d0046295252ec1612dfa100a52ac7e701720dbc41c49fb85aa262a4a8c5150a2626ea068d67b073a11649bb80d10a26235a22cc1e112a2078a1f4c3e903361162423c9eb2dc50cee423950710b24a2c19b833b04ca27ea45bd3ab1b89010667b828d007a22e456380410f1e218451640eb81d622da529d4e703bd033695c80cc9497187c920472b8c2a1caa51aca510a8a28d2122c23b048a47ea073ca7f01ce42ea521cc4518060d6c5ee4a1dad364c7a2e3c08700fe121a2e2c5c70b8a022a1d5c3b10b760eaa150c7ad0cda19a41504a178a9a45f2335c66b14d5280e231864d2baa55ca4cec3ef133926b6169962e838b45f485d81c5237d026e334809a8caf06b432b466b94060d5c1b28c0c84971cb41258591158e1c5c560803d10f258fc33588e704365f7445c466b90f21c5c560803d096e0d74335424b8e5a290c52588af26ee0e140c089ad04965574b7e81e3017222bc0c0817f11ce285c35c805c942f21e4560803d143a5aaa4d6c8af03020e1443c9377142202e4125c07f2ba6092a4d3c9a7142e26b2525ca4910f1290e39684b710f227d41b0924a945b49dc4fa4a1fa6ce521250ec32313ea0da42f44a17934e0d9c1b48c7a9427284c1b48361193d284e674835d1cb1280635789f293f732341ba8c9e83d30d840f447e797362bcc5a68b970fce2ce24dbc4ef0a9e169c50949b39c4e05cc6f2484799d2099472c8f151c2618e442349ad96460d9457949a799d22e6c1b18dc89343269c4d083652709269e6e48d8d06be31ea4d0cce906ae39624b5c0fd12d526761fb91c293270924a5b499181f625aa4c4c297052643124bec0e905e2551a4b5d63f280e52d204dc66d013525961bb8ffc928b2d54596835715f924fe5a88bad06be2be249bc37f06f22cba496c0870655241692588f1a396067c84548d3a396067489f48bb9eb62e0a455d7890611223e30a861915f91f263e48aee910f32941b28d928ad318dc2b4488181d225123ddc15b0f750cd63f1975d066a0caa40fc8b12999203e13683832c011ef6237846911ae1be43cfc66f073d1d7e1b48c708e7b0d7c39e474d86be0d9458d474b9a3234ac0b98d6c8bff17fc62f47498d961b346fa47379c8a14fc71d447988f211cc04541fd83fa590a396d1cb0a9a4972335c03d2c7e5aac43c465781d2269a04dc0fb01350b1e1638e588c6b03dc9cd45ffaf0a30322bfc57f0e3517e6231852c8b57285c8a7457f96a205cc59f457b9cc62e3a2a7ce5102e6382a290c6d92f5513be72a81731c1d13060b98de5191a360c00b8e0a8967363464f8e511ba60b8418e896a895f05cc5f9445f967205cc5a64247848e08fc11c91d288b31164149829720151166581900e87d324dc887829521250f4e1c281de876703dc46940bb81f602ea1d8c64d08bd0bf6bc78f02858f05cc709428f85c6383a018d3b900622a42078c53b01e109be0f1834103b9086672c8d672bfa384a10bc3af0bc903c62988c4081af0824ad440b59c960dd4702400b8016035c1aa8393200219642af938d11e213cc20394c9299a12b4984855d0abe03c439b80b4840b2a648a841f580960fa20f4c6150795079e28085052b99071e074897c832b18549799506831b26cc85941198c2a5844a8340d78cb2002c20394cd2612141406b40e583c6036c16c40d781ca035c08c86590016101c2d880fd0fa64c44b18838f299a140c4789351031a16244dd91bb2c5e5b5c0e88c72831b4d4421081a92376130208cc0d7095a19640058407299a10d421d85b101fa1f4c98880e52c620e3c1c9835509e6131428188f126a202d408c81a903ce0a3a08cc65911e2101ca66935101fa1f4c2d88447084213cc5d58a831532078c4098457046a094c11287bd0762292c4d6925681cb002c32c8407299a4c240058161009a262c12980d72c620e3c1c980e502325b5c845924f239603b40de84b281cb002c0b0804d1316094c27084df2aae271c20380d709b658c40b586590b62533420a844708420afc1aa84f3087610d4256857b0a0602d42558b7b115606340d4845f07a618d440f89e481af039406b800b071e071c0b28194838f002c1c780d701ca06540ef812918ce008c95a41959466077c49940e581ae196426f8c6301ae046407291ca8233138413740e580160584026898b04a6137c06b838f072603f41b780e51566538c0f0890481cb28cc4998a330352422c07684b281af19640058407299a14ac32c800b080e533421a843b299216c41c78393084203f41aa84f30956140c24a8505095a1f4c6358a5326224d442a7897f132626440f481e101b62c1c52f94d3032a138409d80d70d4503265f8853117e501f60e390b48017002c064865901ca101c03e94c90aba157c2b1800104364014a068964819301f400580e5080e12b432c94c91f2a046406490051e8608641fa8f991ee2536c7b040c98cb2101ca648f95007212a42fe8605098a50fc50094e908423f1c8028f431f323d847fa805507ea05440fa80c882331964005840700fa53242ae855f06aa13cc28184ad01e228742a7960481e315742af865913225812072c65900fa002c254868b0bea157c2818aa480772ca46a285411aad003e4db8293052e431a005c07d0cb2003c078800b001e102c03e8503095212ac32c803b110e14b201dc00b00fa)) (q (ReplayFast.packedGroup 6 0xa36057963f211509d635e966c81330a3401882751b5633341b1836d070a4cfc473871701323b4410d97b320a50a3613a803106da0e1499f88e70e2e026410d85e90a7e0a32180c5a7289d0a366da8e852fba3ba213ac9a7006209d476a8ed91bea36ac357952106fa0a346a542759aee09d401889f5051b185431c9377117200f4516879510c20afcb4842758e92269c13a8cf7051a384c6e48d671dde33a498e837d0586123430c886b109a21042cd93511e150a3629f88b9051a1f9c6ff4275934e17a429f8eef1dd636d46ab8e8509a61b9212fd247099a459a10cc6af2f2900c625b8031093e10b2018c001006212da072c59b105d00c64fa8031043222dc1b88361070e09d2018c0e50062178c25942198676039426187490c9e0b4c10c95d7085a0c040b986a71bea360c2a7825e84330b4c3a4836104321304a7a84851bea360c12fc2df04bd130e3a4833b06c2039401885e3085a05cc3538df51b060b7cb9f82d304be1884260949b1365097e1b085450f86036c261825f0a3e05c46ff45e38b76159e36a86b70de1153e31185e88983186c9b24301885a1a9c1b0973f090a0b7c2f183011b691216b9f93ff05be18fc6e1433b86c21d2430f827584ea0b7c163c2e31b0509d6a49973f0d5e341a072c0e506e209d472a8e3b1cb218e4365871d10d61ca4509950684eb27d41b080e5070e09d20f4c6a70f8e218442f9341101a168c41784cb0dbd039625b81e9085a0b1c0f4842d0d4e0d84072428f86c2541a0f4ca1303d23c5472c8e130c725cc467441e983d20a3c72a8e0f103a18fcb988ce4851f12dc31c80e50cf20a3c0b8833a851f37fcb988cd681cb53d407242758e9209d472a828f1ac509d637587490c3e1cac38e40cf819e11620f4c1e904ea26842428f151caa383c6e286af29e912164d086530982396470987490c724db41ba8485292a097c9b4864a8983268401886d50d6e13043578d8d1b06146e39c88592a0d1306a0184c084eb284c01882750a363c5472a8e0f1e0e1ab4a7a451b806209d436a86b70dee166c4fa861509821ab47288e0b0e723842260c6390c2a2c443e342198d5e1ab46e041e983d2146c4d084c10652187c36a855f0d6e08647f58a528433268430f816b0431146e30f803104ea146c4fa83611caa374c72886ad2e35146e018827519ee0a34300851b096d07a676a8ed91c7607a46a5451b879627d2260ce551ac61e346e242758daa1ad4a8e403180620c8a068d3092d1900c613a80d100620e1443196a126ee17e433e4031806212ce488842c8577371c972427581a200c4216851b0d765ba43148863095214aca6b966d0e6e278c169861f006210b406882bb0a36218c35d96e90a5612a431494d72cda1cdc4f182d31442085437e8a410966262c0b094d72f62078c13a84531f2a3e947f385670a9d12ce216859b098212ca15dc03101a2146c21688630d765ba429584a90c52535cb36873713c60b4c15d88468e6f0dc4260873693c7101c51b467d95861c2a28dc031057645dc28d867d01a126de231937692231cdc24fc17301cb03946ff40d18646127c01880d114420e141b688a591520e6224fc03101a20aec24f83550e2e229448880bf033124460688031093e0d544528717057612b452248a58062034424f83550e2e0aec510949f114a10b42c89451136d229601882bb01a2127c1aa8717293e12b4488449f8062034415d849f261222942568a9b05761822452c0bf1551127ea6b80d100620aec5109309293e1aec9848ac1007a02bc83a9509042a22e4b6b905909521c3c108966d158d034619189a701a10f4e45293ba81a3127c01880d114420e141e981e102c2196a24fc0d1006229044fc842d057633dc4fa86a70f8e217c4069177093e146ebdb96d6893f13cc29684ab093e12b43978b7b0d7e1b7caa2859b26a22b1a068c0d1006210b41638361096d039629f8df481a300c40688cf713ea101c28d816103be0dc407240d180624ddc216816b080e146c0b0816701a227261c396fc81a327d467b80d1051a0dc431e839d12cf0afc08c4911aec6219e0d0886681a313bc06882c691a7449c8da818f231522de36586c91da521d64a591a6851f0a3ca4947e786fa1abca9046eb8c72517a372d507116e3a521d8d37924ea21d20fac2ad234d0106469924a806300040208387070a07d41d889a105ae0afc28a851313721f4c4e48967006227ba1d8c3b110f119f62fc9376876301040fa867d0a2a1b94203839f0dde0c9cbaf865b156a0ec407d88388cfb145402081d703ea101c375839f0dde0c9cbaf867d07611bae02086e5870a25ea33ec46f26ed0ec604589e3076228d2339d1b514de0cde8938271895a492a10cc0d10431039630a870910b2174c975954f0d9637d2068c61501ca03420fac041070a0e1c1b8800110f227d425b828d19ee0d84134863d0c2a19ca072c6790cfa3aba068c70910b2174c94583371caa553c6e9404181a20104337804101a207d40b0807f04b603949bb41f58082034420586e50dd607d40f2ca0903c10106068967b008214544fd4041a6ee034452e840701a2533407e93772cf600044c589bb0fa6094c9a881e50082077cbd881e302fe115c02e827105ce081a020c00112220d5402041e5acf626ec30f87e714aa077cbd881e5031604341b7882a94ab) (ReplayFast.packedGroup 6 0x1af42f5820926a21c942be8d37015250ea10cc6150d4e1d2438288590ba64c7431e86150d4e1d2438288610f1e3604645974d08c20862106c53f0c2a357c6de863906ce1abcbb3878c84171a9c3e3897710c2168c3c78e8919b65d2c6ad403d807a3fc2067c6a729e500f601e8541019d046e1b3836918ed033e018803d04ee0a4404c81a90a7e368c5148a250d8632f4357927710c2217c3f288230f4e4da440680cf1d561b046f682dd0f124a0418e88151d4e166c1fb811f05f20bec0bb8209041a082c09093510d7a0c4cb1e811b00b239bc2b893f51d52261c8e240cf9b4632f493b88610fca28ac1c480cf057639ba13bc03d006214fc2a08da304ee3aa465e847108ea39ba238d27710c21f9415dc0af189909de6d18d4112b221642e9931d1bd900f601e8ff0819f149423a850f0d6e09dc23b847111ae0e7437c960d059e4e7c2ea403d813200c401e80ce84ef1b544488e52807b0aec32283850a8a36a46658d4924ee09b4ac28861007a11d4169864f2dd6203c73b82b5279e538c057955903ea3d0482c827718d900f62a2803d1c561cda340d27713c2337215dc5451b52332c93b88590ba64c746f941ef8e9250a4a3a8c78819f00c46d2872b1d461f9c06784751c560aea067c03101320e146a18ea30d9637bc65f862327d6217c40686810d5e3a8c51887f709e6205475a8517019e07ba3fbd63f1e82421c26394248fcf191c65f86231d463694357872b0f1a0df46f747c3922637ba3cbc6cd1be51e3636593fe8e6f1cdc3a48ce106c636fa3a4c36906ce31e239bc2bb1b523b3c6658ecd1d96278442f880d1be65934940950f1d910aee15d85450c723adc75a8da5197e188c4f08861104619742cd85a726a23ac2395ceb706d232fa369c0bd017e538c011807f10211b3e6d9836319a91b0ebdc8eac807b3b3c665836900790ae632982b8807b3b3c7518ccb1cee00f476546819ce202bc65f42199d1e366c69b8de30c2a1b2c1b382188cff14fc71245f1adfa17c4b374099813219fc018467b8a4e19ea33fc527261219eeb1f85530cf35b5ca848aa8851718641618261051519d62d38a048c971b043668dfa8c3f5e742a0853f1a81186e367861a8577151475941a58cea0aea04cc1a501321b4c721460da36a41d40c8918a88b35d8c433872e825b279478e4099806202640d2812c86e70d641ae8c80853b5574a73828f8d2a12fa096c12d0caa118406d83870f365bf4b1f967b29ae009c089896d136a028c6c882cf120e146c0ae828f0f820dd429f8dfc851f5e34781412d825a0a3c0b98458825b143c28d84590a3e04b40b895fc825b0dcc1348a871dfa04b446480610442030437c829d0b365abc3cb451f9aaa14fc6b0412d86e60b8c5438efd00c21be42cd812d0f6a205c095927303ba05ac4b244599bfa14fc704428f8a3e3b9a0d2c099034a11ac01841a78df258841ce41a5813200c41478e3f06c206946fc81730e3618346a880db08c20e1c22c8e7f073a334c0d382bf04ca5d6a306c36119761f149a08a610a1e146c03086f928823b722f8c113031506960d286a70e3617c428d80db0caa0e1c3cd846703c6044c428818a8be31b2c1b081a50cf2524c29f8d5c834b0d84a7a81a4851f00c404c828f0c2a18342f8861f1c8238e435394f310c21f942308e231936104497c461f8a7e393430f81e90c9619444fb464b8c72541c42c85d325d614fc1b88dd1263a349c3cd96fd0226062c4b380a28c1b143c30683691936187e1b4853f1939146e36a86511ca65b0c030428f8c960d84147853f0c3e1954328851a851f0d84223828f10b21fdc94587391be65e6c42482651911187e1b086cb0a7e19ec3538e0706ea187a33dc53f0d960d843e396e529ea21841b889230f1e5bf4b3784610226062c6f18c8b1dda028a325c3610a1e183630a846d08ce541c430882316ce166c37c806106520c9c14d804b059a07722f8c6c10d9639022f6c6c30c6e168cb5c8585043e0f2430645238b46197228dc61507960e9e3658d5b03d2357a04cc51b01320dbcbaa409981323fc215dc67f0cf61a042f68522813300c428d8099074e192c04cc475013217c415d85411a910aee1bb85411cee36a435782ba8be30d846a08ea31cde09a41bb86471b8e18842f840998a8a1cac31087371a86340404c8d108e6f0ddc99d853f1b491cae29f8e708dd71b049bc42bb86c20aea2acc6b50de1033e06788d68a373fc42ac851b1fe11b9613492668da714fc727451b8c96146c367c5450d9d146e29f854506c2146c6f746cf8a7e3aca2acc5590c373b2c2a08ea88ab315641d3c3a71c71156630d85411be61b342ac461b86c237b475183750d9a05c430d467d9d0205cc6f045998ca608a42cc464b8a7e151471a461f8e564baa30dc6150c724bac9ff886b0cf2559a2f4c3610a9d178e43587292a051566171836106ea153e39c96451c21147e29f8f0281331b4c24681710131134e1b383611b150f1e98483c705ed13263679369101a5a9418884c90dc5130eb8b968100f509d63178274891f1564247884289835a0432e44b3ad720a4cb4b449fa8f620ba242c6512d0d0ec69a88b9286770ddc1d84031806221e204cc6af06ce1c14a1288590bd65a9a01ed2fb0fca2184a834031813200c44318099136e00f213ac3c504e900f601e852d1582))) (q (q (ReplayFast.packedGroup 6 0x178435c94d3085e027c17f451b873a142e1c28a9e8a130fb4ac344f58b7e08ca26cd7b51535134e8c98191210d04b6984812c8577125415d44438d6e110a181c8a30606458a17ec9a10a620bf2268c40d282d1326282816887d30fa485742fd89a60bf21efc6c10d9a0f7a261c49509d912de25b840d097d12de2548abc893f1bfcb69448f94f626fa23bc34506dd11c627e883888671e4467e442587b213a2206c6870d1a13aa1efc6c91c350eb60228c32867303dc0e98338875334142a08d00874f137426c428d851a36f219cc33909d10e2607b833882ab078409d967b040e25b424e83ad09ca0552117c44108660aac2c7927c82ab59ec159820712da27044e983a91215054e4ca815502a508a63f79564841b08bc114820c86e74c9c36c8d0907ce021c8dd4359816a1c6a19cc457052902d627785310169054e8d5815302ae43f2189d011062642da199c50b0a12022a189c19b21290bb6039807106550b9628184950dae139c0c089ca859f34bc0b98d1c8593168c2d38d68857713f425684ea852b0fec24340d781ae047a146cd8b02e63602143c4f51029035e2a580d726ed0866161811882371aac40a40d781ae086408d828d023e218c143428d823e152c45c811f051a0ce41b1829505761c6c72097611bf50a561b68716851b047c1438339267e0e141b6829511ce086c2a58531158e5f7473b411b82360864231828d023d046e08f854b1172047c06b821902360a1e14382bb8a9614c4bd784b68237047c06b821906720a3408d8287082a152c67b85310c323b3c38488612722208c1808ec90c5e1fcc6a4950f00f50a1e2988ecc841b0d843af420b8a5a422a06bc2bb08c6047c2a58cf70002086408f80d70a6218e46658ecf1c721efc6f940d7857610541c280d70fe6197c10540d7823e0aec10c8001023618e42988ccb1b523b3c6a494ef0d5e53c416188611d9252343c7862f0b36035c143420b882a1fcc3ca887b0c5e08341c9820a8577047c10c8001051b14c42a5852d19960a3473b4295acd21b4a13bc2950591046e08d86ce845f08a41b98d9484530d8c1ac83671951086629a811e841b0e1c47396cb2b0a1e5443d93cb03020b3c53d915707be0172105c04f0d6e254437a86f90daa201c4e341ef8c2615aa0f4d68d1535069e0a881f2825b02f4b8980be823f00c40168e1d013102a638583410f6100fe2d184c2807b118cb1f402d807a026401880a908d60e1408f958501b61e5443d84610f36083416783332dfa079415f821f255a08bc0b584fd2e3a021c01692b31d423c4c20681a72ba207a46eb812d007d07a67808f031b7e382477e86ab1095069eb0686f90d6e12fc2cd83af034e00fe0f489df0c7223043308835106620643fc8587007e3b820d3cf011dfa3a3c30b8845084a1f8440b411f870a047c0f7851f0432069c0f4c53f1dc9069e0d38363058614fc6fe81e906fa082a10ccf011e063824670831d06fa0d8c161820ba482488c1c99234823f0e14287811e83df36cc29f8dbe83d33b9c18e8dfc834f14fc66a411facf601840d340a98062026401e846b035207bc23880a90e361a9c0f48daf1bf20d9c16e831d0e0e217c42c87a726d220342e9811f2502205498e83f702ee3544487831283d31c6c35383850a7e36ec702836705ba0c740f48ef904160e24ac2879508c25bf4b468e8b19ba5c74b7b420b86fa4c74264886c83d31c6c353820d1aba0b9466e40a98062026401e846b03de11c405482bb29e6217c42c85d325d607a46d88d7f2e4e4c746d6820d1a0507a615d809929e621642e9886110464d0442f863906ce07a417689670f2907a61b382bb29e6217c40687a710c2208c3f286150062026410682190452255c689895b05ba594c940831d102a35342cd85af0b5a305c17c81210412118413b40a98062026401e846b0c7218540f78471070a14fc054820b1b7a36e435385a303d20d54b27420b806218e429f861501320d9c4ac88611046198c15f879504160e9a199c79b13d65bf20f7c031007a11ac28d81ff03de0ccc76e8ecb1b5e37e42ab86af28520b7443088590e761f9428e8e2b286a39fc97c8cd2866707bc30a833310661ca408d950683df00c404c803d0a3611ac1c2967b03de14fc6dd8ef91c0a1abc16e942910c2217c9a0942f0a1e1344030849e83df185419988330e5214fc0f743338c7202641c28031007a59ec23684670cc6235c19940a9807a026410680a888e31b2c32542ed8f2607fc38e82ed1a2635446a797271aa50bb698e8df91bee37ec30a84b284171e4c438868110b2174c38e885f10c2208c9a0878f0d5e082c238847719ba3b2c17684611d150bb6130880d2d3e49c4149931309a2132ca2582ed0dc511de2d181e900f6332a238c68110c21e3c38d8cdf2e9a1184746420b9df23bec66d82c308c2082a1c4cd5d074e3522172c37d0c8e188c3c642bb8d4e1abc6d8427780b258f469a83af184908a630a811b0d4e1c1442c85d3263a185408d86a70e0a21843c78d7f19125d34bcc42199aa636c44ac88590ba65792106c3852cf6561406d887b2d9208a40c0896d07be2612054c031007a083429f86c50d4e18542c087490e0a218442f88590fca1e9c9b4880d04323454682895f18d2593440a82dd063a4a0426384cd1ab2210c247811f05f2166c2d782e50626) (ReplayFast.packedGroup 6 0x1540fa82fd0332066c0d0403b87ae001c8fc83392dae035c1eb803b03a613a4206809d0096001c8fc833901a20b9437f817f13f20d141b683430a5a125409a8825059e08bc1d1802e85cb035c1eb803b03a613a417293090bc10b9619c83d7000e47e41b780d0807700ec00383d723f2035c172803b12f60f5c0038339078100ee00383d723f20ce4b6b800701ae5d741fc81390656022412e825900760cd417f86290a5900ee984800701ae0fe409c832b04aa0ce41eb91f903aa09643c38435087610bc1cd82ed06de1bfc0c089f9068a0d0c24f81550c9a0acc0fa800f00750fe600383d723f20ce40f183db871a03421ebc33915360ce41b980d7000e13f49e781df09d2008c1c386b886e7001c0f081dd071a11c219cd4e301ae0ce400383d722ee59a41b9975c87af001cbda83d383c20e345244339800e13f48fc94e303b9091e4e1896303ea0ce40078247275a0fd41f9925e878347e406843a3aa9a081a172c17f05ca56aa1b9c49508850d6612e892d0bb50ce61d191c0855700d401c9138844b0894bac917c844b064c0cf903e83430154881913d228229fc3164197ac5203420a9ca6f032e45f2075d63101a31cbc54a904d0342440a003c0eb000e035c26281a901a2152c27f855301fa149429382ab104e054cb46845915360e3cb3d89c705ee577c3e9808b06de08d4129817f03020d0c1a289c3040e00bc09a83dd03a601540f980e794fe039c82641f385fa0ce40f9822503361ddca5b91408673471c4ce805885fb4134843862d21190bde24a83fb0802139c34386b28557034406b84ff0aa61494075800709fa13a41fd95df08ae078c0ee8387078104d624a840d284613a2068c0d7092a03ac00380d12cf60e6409a82fd14f25b5c17b86ff06da05fc0c08343068a27e429682ab03a60ce45bf8a8086735b5c296849501fa10d421d842f097e127c34384e708aa0a52155d67b03c6132407a89530556140425583a71026017412982068557125420684e9097e1104155829485ef034406b800701d604d41cc82fd14f21f04466836f06724c2424a864305ed0ce6005835885fb2a6cbbe81e0826b13f40f181df2a120ce2068c0d7119a03ac0038385070e0e3c09a80d106e603ac10696310e5d03464698a9b01a20bf209ac0eb070e001c09a83c1880646ea09ac38f070e035c24a813486e74c2440f413581ae13f40ee8a49095a04d4274433b832643c2167c3c50d7a12fa13bd13f232a065c92541f194ca3e1a0f3d7b50e5903ae075851b01ae4c0c0f8851b073e03ac0f3839d07a600041aa8387070a001c06b800b0e3613bc16785310d820cec72541f181d6146c06b9303073a03ac0f38a9b03aa035c28d839f2dae1c3c3868001070a001c27483fb092a4c2425f84eb29ae009c2448ee30db259d20f3c0eb0a36079c984966883cf5ed451940eb8a360e74003812d070e03ac8dd9309010e01fc33d848881d713f406b81dd15520aec25680ea833342ec13b91a282d342ec42b91a281d703ac274413589d603ae36c94d2800f001c0cc81350732035c1ce82d505a60b5c0268139137207c40b4836d0c5213f409d94d7004e062c06b930903ce03aa0b4c0d707b6074c27e813906de06041a1834502d226ac1fc83d712da081c9718627271507c616a89d682d3125428084e70d0e530c35983c10a5904d60b480d7033207c416a82d7000e0b4ca21839906da0dcc26482cd026a109217fc6710c9a12020b4c19901ae05a4a8482ff00a20ff40f884c913710bfe0f880d7033205a4a8484c90a020b54409800716fe56d20f8c007073905a6003819901ae13a40f8816900a20e74169944307b226e20f8c4e900a204341ce839903c65ec424a82d328865bbc275836f0c9a179c22d83dd0d2e0d1424f92a9005e189c9718206826b132428082cc81d7035c24a86bb05ee59ccab9400783320e1409a8387000e13d431484d0800f04d4003838f03e1001e09a819901ae0e140ea83730dfa075c0d4849526121aec26480272cd20bfc00384dd0cca260458c81f515323f547a980eb1f75001e0d480d7098a19640cc81d503ae0e1409a8373261259a431486bb0e22132401382ff0952535cb36821b138a258c4c08b1910fa12dc1d1822507da24d400380af089a404a17fd309092a13a417b84eb00a2177c36c82ff08de171450143738c521bf48dd810d2a12125404384e909d6009c0c586930db2589c32683e6826b06641c2850b06e604d427ad4d725990dce1c2850b041a0664b18838f03aa035c1b9872e89b311ac684437388d60dca09ac3850a1608340cc9631071e1cbc1c2850b041a06641c781d506e2035c26281a92a12125427484eb07921b649179167240a46d49238135060e1b742a694811c190dcea8484e9004e0dca268d4d709b112de4e2898113362c640fa82250a120e8a17fc495096e13420ccc4f529c62a6c17f84f503322b0a28fc191277d0666a7180d7071e0e140cc883905761a1c389820d0c1913d617f82d501ae13d44eb81dc87b704e495483db0fa513d617f84f52d1a15f41c7851f03b515f60cc857183e214b227ac1e126120e1417f838f041a1f3446944d989ea08aa17fc2ff0a361aecb7442ff85fe12b426c456ba9c62a6a17fc51b0c524b6c17f451f89fa2a6a17fc51b073a0e1c06b82ff09fa136217fc1dd09d2)) (q (ReplayFast.packedGroup 6 0x157c2b180392b020e64416809105765ef40098b9901de010c7b5814f1db63fe201cc20f002a03f4bde85511f2a00e44d8816304b25cec48383fb1f56582c021955d00a63dac7cc8ffb200a090c3164181841e0054bde85510a963d7c1c983bf2b0213f405340ef802659840169570814f5ef40098f950072157c0299583173257cc0218f6b1f523b7cafc8fb6802b004c10780a7043615442fa846b299606042fe867108f6359404283130a9646ec00a80ee8437029c23e8475017d029ebda80130abe15742e88563014d083e2a8853c8337004c0cd9570814f086c05340ef8d3a1a4c275834500a63e5401c855f0ac255ecaf383a92b123dac39380590eb23e447b6843f1ef902460488249047a3eba048cfd104763ee2009c01300e2007c094820f1ebe024400980ef0746225a009c0130a2a083c349868b01221bcc009840b074d09e67ca855d1fc640147a182a51f5508e620385512999083e077839f01de004c377820f136209e2107c0ef073e08e421e80130dde083a13ccf95075e15747ef8fc31ffe3e9c7f682788473400411c80130d261a2c37984070bea17f43388551125e083a11cc0ef107a004a077c0ef2001083e4d880a681df004c25686930d1602441e086930d16024437980130aa203bc2e78503080e181434f869900020e7428a865b07560dbc1c2820e81df1a4c34586f3002615742af938104ae03ba0f8c6070d3e0dbc1c7835281df0e8c36d86930d3a1a7c345898f1ec23f54a008324814f3e541d7855d064d02462af85610026140c71b86ef13620e8c7ca83af0aba5b44b5f95db1739004e00994688087010c8aa8fb4802714f40b191bb0026400200ac10b0d261a74026955d014e5f3427340138a7a058c63e96d11f76011c4d886930d161bc4bde8fc704720e8c0778343012215742af93d70cb2004c2fa926d0c0e1a7c1a88f9500721ff400a87bd09fa03dca65834514d2060499a81f127590d0e00086070d3e0d0a048cf9500723f6c7bc83d31e6e3e8c7e08fb107e609ec023809081df4ef4acd401380263e1c0778f2e830306047ca43d39f1605647ed43a98752524411f8fa0868b5f0c1a243bf877e3f3c7c840438092010c7a8434386860dba1e0d7bd0de50e8e1e083a30a060f0e00388ae829f3e541f986930d3a13ac029814f17323daa1e0c53d0746001c40588ae829f3e5401c945d02b2053a1d1c50f07461a4c2ae855f0d161bc437a8c7d04ba058c9eb846b08fa2734b0594cb05363dac52643bf82b605647c443a9a9223efa1d3c9b927190e8e34e8f95075e1bea1b9c85b06c7308429f8c22868b3e440a7c14f1ecd0d0e1c68352847308fc11c8f9c867701d403784888673044c1e142e598560b945f64335955e3e4a195c35d06d23032193d5db281a2022189c5fd0bea5354338430380ea01cc6b2419b9f323d840c7819b1f0258c47a142ffa0fe47bc13d922285fb0c0c92742ed85aa11e20a6c14d02ae4542172c17317fd0b2e313948e852f134c8e341c5848a247a0dcc36317cd06be0e281b9035e42b2149c087010a1762147c0bf2d1a5d741ce42478d4a0102117d0e70366425a112d14d205e06448a2420786ce0da45d841f587f606620f9c1711815078e4d4925e82a7234c0a9833b2205069e0438089065506862158be2833310f4aad418187da0fcc7f940b5816a302a0bfc38f107105d6112860c82d3240460e405f810e017a09ac687051d035e0c38a9a816b05c4621405d8c664ba410e403b912a1e7444483ff0535003e4458181005d001e05a800f0cf200ec02e8006816b003c06b84ff0076003c25681350e1e0db4003838d01ae002c02e8001150a059cbae94a30656022498482ff0e3602d43e04135800e00ec068805d80025d74304403b8076035c281800e8077001c00780d7150a13fc01d84fd00ba04d40e98a9a826b01740078373026a19e209dc29705260fa209ac03b03aa0e6c00780d709b604ecb0e804d09562d7c1b7405da9c6001cbae91770e460f4a01dc00f007605a433c403b8076012c00784ad026a0274486800f01ae001c255850102ce5d7419589af04aa0dbc37f817f13f20d0c1a2852d040e0e9c02e4169a9c600ea09ac03b000e077c1c694e3107100ee00381e32eba0e340ee91f922ee0342007c3d701ae00ec007800706520c9c44a804d00c227448fc813502ab56ac2028888826b035c3ce800f801e0f5c01d800723f2074c06b84e908ae3422007c00701ae003c1c882592dfe078a007c03b0aa604d429483d701ae05541cd836d29ae001c628870d2eba0bb40f1813911861c3c2bc80272ae60cac11a813b031602343c382b306aa152c8fc8339062e06a402a87c103ea003c0b4899f02ea1d2c4a0843282d3258c0fa8169048e05640d34155800e0f5c8fc833907b504d600380d72eba0bb401d85530a960f5c8fc8339098a06a41fc813903aa1e1c19588c3011208d412c82550736066437f818113f20d141a1820712da08bc0aa8483088e0f744e1896300aa04d40f981a102a24b0a0aac435087610bc0aa422f807619642358475077e08ba0d3c31320f22624abf82cb011e1e8c81190470ef6069a117c03b000e0f5c8fc833913860acc4b1854b01ae13140d4805503ea003c0d083a90242091c2ef81f28333001c1fc83d703aa035c09c832b04b20dbc1cd413592c6) (q (ReplayFast.packedGroup 6 0x2e9c58a84110dc909ae0ca80590a7a101421984591ca61be436a859b0a7e0c0c5a48b8106ea25d2107c0590526157410786b7034a222446685770771065602c8529032a0184135846b07fa15045768b5716ea2ccc58e83650d4e0b7418e891312de305c1848b6f023a5bac35e86270d0a057c26c426b870a15041358b5716ea2dcc35394f310c2217c3f287a7101a58541d783c284d7119c2368af502aa0c2413586a709662d8c4898b3e84d72cac35784c882ab21ec3ca96fd02721f4a030c8cd0f3a202c0308154832b14f40ca843f077e5d2413586a726ba21843f29615075e0f020cac385032a10ce0309748832b1be41cc839d0b360d5415f8195086514a602c85290abb11ac43b453d88d65d22294c293015a083a02cc52500b1004e009866680bb004c02e449f8026127a14ec01305390a8600982a08137004c04d451b802625aa285c01313211426009970a8177004c05d42b180260ac227ac01329cd13be0098a0a8007004c00144dd802625821d9c0130765128e00984a289a3004cb9e433d80260cf225bc0132651114e00996268143004c050442b802658621cbc01308a50c9e00995c6864b004c58943158026539217dc013257d045e009811685f3004ca5a42e580262152088c0130221090e009860e8343004c351405980b2001c0d082258a86120a0d0c00708ce11ac23681a1044a2bd42a18c1f18ba317c5fd873117ce185c940953516cd0896003822483431eac11240598a4a0162090c61516cd02b600986ff251101660038121015a01642a1854105c902b60d080ac834b22543ce943702a90686090846708d611b43d58543034214fc60841a18a8606840b8853f18010686208854307ba14fc6008bb9186a0694401412180b202b42a1812108fa06842a0862118562f645f684b70d4e0d9c18e8913182e2f2408e8383101e4dd40c04121824206862a08c0e824315046158bd918521b043538367275618e408c96e510c227a415f83710fca166c2d3839d2bfe58546138c51075e58f2056c397101605543ce40598a96119c235846d09a2131424a95430f560f7c2a1832518360c5447b88f317ee068438d8be30c421044430885f0d4e0d9c16e87e50f4e203437082fb05f2585421486e307ea090c09080ad00b10c96215832517ae306460e885f0d560c9cac8442b8c2a104426988610fca10a4057842a89a74d74a7786a717c913462a184d10a7e304461b862108221a9c38188610fca200421444d188da11ac23388d70df2166c29f8c3517b618e41b389e889671854a79886110b24d0441185d309f24c742598b3c89931c6c5a0812f2e3512de5f682dd17b1120e2a08c2c832b18e40ca44718a8e3b2a22dc6390c7e3c82112c5430449116630a862116c51156598817316c9110e5a28b53181227da202cf33080a05cc181420f841e150c1d1420f841e2b72220c6a713e510fe5c684338a7e2e021d3c3a717210e8e1d18b8c841f2b54570820f15bd07060b1807d038205140a1802300fe037a103d4f326ba306a0dcc20703722f0a103c007040d10ae5db8bc118122efa1d4c3a91d150d0e7038df318120d0a212c37f2a9d0f761b483dc880b0efc5c7429385ee0a4a1fec6230c422baa1fcc74d25222ba2007d553001d0fa60de931487bb0d845da401786f2005a1edce6d06ba33ea1ebc37f1a290f4e5f8837d17950f0e3538b1d16662bb418e82dd2502594c1b282f90b365adc5b743c18a7e2cd458f86a729e6217c40692812ca6244c2cd8b7d161258f4aac887a877f14fc5c143ab86d20d8465343a98c42310438d86a70a923acc2a38ecb092a550c77c947926310e9e2a18ae087472e3c3538ad5068b27cc59b420f8d4e53cc42c85d310be0a4c2a084f9092a2b44aa1820e868737bcaa18e02864f5c9c5f542bb8d1e1a5c15d8824833759840cd4325a9e625643538da0862b306c9d58be28627004c3b64303966e14fc59a42f78a86151c5bc42a58a7e2e12149cad50a7e2b4a147c54310e509e662282258a7e30e210dcb5306ea2d02107cacd2e4e2b6a0f8c9d32a65033605f968d010203320e0c1c1036e06f411241af89ce13a436c8293225906763609780819b51b405e80bf05660094066414f8d821b2c61b407d829e067403e9178833b06c40dd90aa8337058c54d4181851e2a6a0b1d46d10fe050cac68144807700ec466414f86e206ba062c2dd018903be20382f681570a4405540c586fa23aa053c0e901890246503831480db2ab45244053833a246201cc62300d9005622f842c8027400400a803900260c0c028804f009a1a4c34e855d0abe28fc5208f6b14ce294452b8a5b0b3e56947c24039802600541818051009e0134349869d0abe28fc2a88f6b2f7d005601c8693002a0aec43c8039002a1a4c15d83c2807300e4bda805301223d7c13c405380723d7c05380152f6a0244077838f06da3eac0cd82d3254a014c0d48f991ec23f544598f4281df1a4c34e868b03e20dbc5af92a51265029e1c980388123004c9ef853c80a7004c4558a751fce14ec009958e8073014cbda92a50071014e009930704ae5354bda9401254a5034572404393ee2bdc1af8ba88073004c2fe85f50ce255c200ac54b0aa20054bde80fd041e00e423d973b13723d7c1df958102ba029a01cc5f50d160604936820f002a5ef42a8854b0d26) (ReplayFast.packedGroup 6 0x4c025801d067e566c47290670132067c137921c88b748ac2a89229099a004c19f88a688b312b49154455a8da4322221c7750ea252aa220c0e90cb6432220fc41f036e4582219d4e320cd107e0d481bb036243248c2811327b202740aa8182880b052c0a89161286e445a1fed4e3219108f611d823d247d0fe6826854d210d0fa631e85a309825c5a1edc21f04424c4479143d78ade1b5c23a82b71ca622f435b86d70a0e0c4c41243d3809a21fa1e1cb850a8a2dda114c22909ed019603281ec87831954329927c877f431c18390a6854b13fc1d1420d841a0a921d5c5110a1a26e21d4c31525910e9ea1b887e8747004c2a94111822216521a1c36500350cfe0268a5885c34f64b6342db8db61edc24a84fd0d6e12f454486b7097a10d425f42c785b6068437f82e1058e3632016c02d1cde150473b402d805a3a0c19f80011d010cfe6cc833f1cf60d0c656433f867e00b499f8e82868737841a1964d08d639fa1bbc6a70d825b9217fc09128da0bfa1a5c80f0f5a12da016c02d1822150c73b402d8e020d0c2a5802d16b10d0e73b85311cf10cfe7118de10cfa1b341ba82e300023a0c2f48b5885ef1b5c35b8495034105c62aa85a725d9015e1d583da802f0bdc29393092642548c28784ff0a96387404c80172c7e015c0b88c131c4a32bc7438e8d1b360de4468417189e613fc287852726424c2417b8e1d0a960264a9180172c7e015cbc58bbb193a337c404837928fd015e0c3805702e25e2c45a41718a862ff202bc1712329005e0c3801700ae465200bcc411c963a2c66e8dbb002e3bca17bc5270d761c4430893092642548c28784ff09e638740ce82f70afe0d0c29f8aef163e0cfc5be434395e22c845c4833f842219d217bc71b17062bec5b28ba1171e2d4c59586390aaa1234208826505be1ac4a9642bd857a5d5c6b885a71ae50b262f18424857b35b41648d6a854b0fe44a2426b873256f41cf42198aa2004a055c0ab0385083e29f8bda840f14fc5c64205840a07cc61a42058a8e14fc62041f38a8611c20e0c12f165e0ddc58041afa37e06dc8b4419b8a1e004a0cbc3d307020f5a0c0c12b0b361ed20b7c37103c1058e0b98bd2829f1b1ca2c413f8c7a086206fc59b0b463cd2061c4551689004e293801280af05bc02b40bd82de07ca030c19702a50166982841e802701640098b91000e004c02c806108c202f2030c0610026016405ed5931889018605e806100260164235849515ea31147818e8f1e023bf422d86170b462d9c41a88311032174cb5684f907d20f240e491cd035e45f2030c0bd0a4a018205ec05900260a3c62240aba7ca26f2009c0130156016405e80c308fa11d401d8b5b171e2cdc353817312262d2c5858385041d030e00380bd815611ac02c80bd16d6152456a40bd802602ac02c80c30d4e1b0405e847d007611d423580df0c8a15246098bf117ba18841b3831d05ba4ffc60b8371023a060206fc6a70d82308c7388da51bde070c9ae831d05ba0dfc09593c710bd030e23e803b08d63ad42a48c42817b11d423580c327b647e426c4013802602ac23580590a9602f40169748818704fc0c340bd88d65d2405e939708ea11ac23e80c3029e058c43f8a9b277a037a061c26b030e203c562885b0c3e1a9c3e18e70817b11ac061846b08ea04fcbda8a9b2cc202f40e0814e817b0e0c98780bc827f1bfc9828155083e19a4192866d093e0d241cc40c390b62492009c0ab08d601643ef854b005a11ec23e847508d6235c3fd80130df21eb486f879f028a504405ec87f029d004e23d847d056e235c3fd86f90f3e004c19f836e815714940558459017a016424a806116b62e341d18b8f181218e43538b8b166e1c0c57a86d902e65c6c4308d47264e139c5a58371025e208c1fd826d2a261d5c3c39568815702f40308059027e001c1d480070186308c6218bf11826134c0cd86a710c2244c3f287e9104602ac5e540c39a8e030c0e1943701de15b454d413f817a018424a805915ea001c1d48007088e13140cd813f0882381c5008dbc8337310c6098c09187d04fe1a18de2818709ac89689bc817b149409f80bd00b22b545bc86cb171a18e422c8b370336218442c88230ba6198c97582bf2e92030c3ca812e83372e34a778b20827f0bdc05ec54b005a016409f80bd029f216c61140bd817a04fe02c854b005a04fc0cd814f1886304c6208c2f0d4e188431c820710c2217c42c8823101a174c33192eb057e0dc41ce8317272e1b8c5f88bdd099a131c7b78938833704fc23684670a9600b402c88d70df2166c7298c1318821b543108b6712ea20cc1b887292a0a0e6209fc54b005a066cb149263137a027438f8185021a04fa0cdc19b038506561bf8df2817b351c2a5802d054a070ca1b80bc827f065410240bd827e2a6c01180bc854b09aca2d89bc84d703dc9ba421b87220e4c1a54195839e1f020aacae7073d00ee3ce88cd04ba00ea02cc059032a5dac0aa420f84da5614b7582d30c9e0ad49e7878709b105562928059032a2eb41528061175e0e9c48b8b43070a2cb4355831d2ed2119c2368af502aa2ea4b4c8b16832b149402c8195041e09ac030821b08d61504063421b88b215fc2a080c708ce11b457a844304361e6c1c380db0caa17c4b7e8023014604e43e982bc8437086c353817309662c0210dcb650436))))) (q (q (q (ReplayFast.packedGroup 6 0x3052070d31d17e502ce5de80b3189e2b5c1ae8bf32c764d14432947481670004257842c81130004b26842c810b00c456b40118022469a01bc95d226d00460429185002248a401b808929724582044c011245248ac25691170166419c0768089083e110c4b440b3a4560214b149184811302148c2801102de48a2042c08901da03a40424089a456004491484ad083e283488b408587fa419a008c0370022131426691612cc2021451782ad0942055419c4085806e153420f826f15ad00462a684f3006e101420f826f1862004491384e907de02242e484f701da03a43f5906721921f5c2f79497244a111c3c140118a9a09bc20f80370792004456b40658ec61d643fa877300ca13da008c26f083e153401b8c3109e610147e2922b011245840428895085a129c25a84eb244a1afc36c83f3189213dc0bb87ed0022041c08487d1076a5be435494ae810b02149154089a45600dca1b808582b628ba01bc26f1f9206a48d38085219202248b08045029600dc91480e120ce00cc07680b3230a0274915854d099a059c2f083890d7210ec21784350c9e489412183f3055e172427b84c70fe207149994167806e48a404491a70a9a09bc27480308167021486491a701c2419c07680b31dee00dc914808922c2052c0d4826f020a06443d984210bc2489c4ae84ce81c302141fe40b3810a43240598775234e419c0768007234e02248b0814b035207aa01bd1a70112458404290c9006e06a432d816502ce445c90c80e12446068c3ac877325ea10ca070d117010a43248d381a904de075c8c28a2f245603842f08421087a419c07687b302033bdc08040e1810a432407b808922c200dc0d48fc9244e135c41b881b0ec20bcc3c291dd2ab2087410a863323f6091401281f7060e089c1118583052215cc1cb80e08113022488b8459245205e404290c9234e1534044911702ba074c0258037035203dc04583eb07f6489c26585c92456567443a4179810a43248d380ed086502ce04a959b2455022604290c9234e047404480ed20ce025444691a7006e058422040898166021486481d3230a469c0c780888167469c04290c903a627c48c24085810a13148d380b3245612b488b800701d206a40bc875b22c105e60598085098a469c91584ad222e001c07481a909be12a49139225089a0fb43ee877912d102160598085230a05e44f5916082f302cc8d3922b095a445c07f800701d206a40918ab68167469c003922902b2153444987770fde1dd477b87730e8602148c2922b01d206a41378fc52c52419c04780b301621dacaec862504c219246b783f309ee1314018416fa45612b40add62905590216060816b03ba001c04291a701d248ac085815d234e06a425684b5245248940a0854d07e613142e4408582d6469c07481a9222e28bc04281238ea204063ba8968810b445c8d3815102d628bc32b91a7222e05ac51780e9035225a488b91a702a205ac5178123018205bc0b58a2f0352024c88b81010ee61d940bd8413010a05e413487751dee192422391a704de3f142269227245607d483387b30c8218949709516811306a44b44085810a05ac06081dc810b13f48d3894f0e861dcc0b580e90352445c5178968810311343c140378112095488b8037010a48a40ad8081230a06a40ea81d7234e458491590c9099a153407484510eb258a43b982ad03d9095604292290102461411a81a9011207540eb91a722c248ac86484cd0a9a12d4074922507e60eb2044d531006d02168d38081230a02148b08037245612b488b8157035258a483382ad08864b1a042c081230a021408994a481030224040843d24550226040842102d600dc0d49067234e21d40ab962d0f6502060b58037010202240d4826f04ba43248d38157090202fc223906710ea576423887450a9a48ac91484ad04a90976042826f0bc1095688b810129b102168d381a9046a00dc9138255230a0214833894b245603b4019804904ba48b412b91dd060a03b401981572bde4ccc2a6875524520a14246425d806e055c024823503520fc499a4085810a020405f4255a456095404292270102527c12e91a6860b0fbc1f692290952489212ed06701da00cc8b08037046a06a426b825d03ae432422695d90e8e1d744b98451093d097601b9161062e06a41828007076d095601b831717e9021691591a7087a419c2109227006e08d40ab80ed086a24d49124037898202241378037033248aa01bd219098217bc044826f0352469c01b94c9245500de223825504ba28f491284c923ba00dc0408089010a26bc8fd8047245a08d4137865908c6527c22a946d230a4324a4287470f9e1f6c39a83d10b66052c0ac92270db645844949228899348b413783f507e2489491385cb2ad60e9450144c1a4321304263d1a7055a47e443a44c1a432469c83380ed04aa477401b8081011202144d791fb008e097491682350352130491484c707ea444491244c7835208d490c8081011202144d791fb008e09548ee8037234e419c0769335234e05640a8922908b2445a260c15907ee1534af744b382b2332224fd229091b12b488b447181d2287c44944678a8e36a2137c26f2455116e124893a88ab03b4074845520cd09be1378551245109be1379161009a13cc009431f8b5e0c7ca9b426f8a9604ac8d3922b083e154491484cd08b6) (ReplayFast.packedGroup 6 0x1c5c431800105da0b6c15d84b885b71b642ef82db09da100c09e42ed8dfa1aec16684950db20684173933f049e0db443180010a021414a28808b04560b869b79430849f1bf435d82cd092a1b640d082e906da4cfc43180012a8217cc1cf86d9092a069c1ac93cf2862164c12783e111520f1a16dc5df2d164ff2166ce1d056309bc45742ad99b636e41808ef0831311bc0c442a5acc250740a28143131a12f425d802b010e506200fc01f1a4a14fc693401f855a348c00f94ed08d634a200fc2ad1a460b3415882cd1a460a9469785a308c2348430b8d0d003e214c9408cfe859b53b469442b195ea27da156c5411a4d0a9669382a50a6234a2152c54b054a0ab469882af83365f3a156c09906110a9669882ad054a34bc1eb8d250a8e2f1a152c0011a662f1c15288590ba6109468642ad9a5214ec5e342a5aa060c22142c0f7056109be003887884bb1aac3608f0882fb0f8c0be415f8c0617ec07b82e481cb05840df40cf81ca13cc1348ae1019e217c4068acd1596046c56f850f126503960728adb04d22b8456480cf10c24e440af825d0b3616dc56c944f159509760728adb02be1b54564826915c2033c42f87a7159a2b2c16e825d062e0d0c2ac8ad884bb039456d815f0daa1adc37b415f852609a457080cf15be039456d885f101a2b3456592810b36514cadb40e584ba2b741348ae1019e21642e9885f262a039456f86a72e4e2b32072c29301ca141c1dd40e585261b5c1348ae104ba2b740678ac910c24d049c8885f04de2b3c37f8acb0d5e21a456c86b5159a519c24584e709d61dc41e484d102be0394b63426f84d22b8412e8add0c722b243df8acc84bb097449942698776000456f825d15ba2b2c5648a75267e2b64b268acc83df169c10881ee819f0eec0678add04bb2b542a0846b15a1033e06782558a1e088a067c0cf15bd092e36b86b7119a0c4c484401d803a0eaa122c01d0549089e00e88c681c300740704223803a0e8a10cc01d0431004e00e8012833700740cd400f803a003a105c01d05d907d600e848e83db007419941dd803a092a0ebc01d08f1000e00e8002837f00744c5418b803a13c20c4c01d13cd05fe00e818882d700744e3413f803a1272045c01d137501d600e879880e700744dc4071803a105a037c01d258100be00e802e80c30074045404f803a235a026c4530309008635386150e06218400fc8230c6e148a00ec01d0042013c19d8631003e013435d81ed2cf60cfc47c800b0a561c62027c1f5003f07b400f88e50a7e23a200ec01f03da0074474853f03ea2392025cb1108b9007e026967a803b07b4010807100de01cc03a8061003a23e416681dc803b0184025801f003a062c0ee404b80c201340f6816b009e012c48188dd0c2a18e41b083cb02321b44467406180de01d4010848700c20d5401081ed02d6012c00388f91206232c31c813f0232233c15f816680c305ac0208071003e04a2020c06100810136026801f003a05fc0c1c385031505fe2c4804d82d601c4037801f003a04a402640518a6a01e2010c021003a007c0c2802100e201bc03980752cf60e14166402183ba075c46c802102d6012c465836928ee21642e98739263a237440788ce809b02e454d402182d601c40378051003e0074010804b00e601d40c1880f009a00041b6933f0e2604a400380b90d0e1a3c0df97ab0bae06141a8817f25ed06fe0b5800706da16241a6404d928601bc00e80b90096060c407897900a200840268385150e27641be81bf0416148429f8a6c837f05ac027905b015e288c90484630a4a2012026c04b0306203c481805100420134290854714d90136481894302d601bc00e80b9009e012c026820b0a92291c2318a23015e402c81681bf0b1240da0c1c06f003a02e4038816b003e0074003818302522a6a10ac0170aa5082e4bc8abb044227620b5c16b110a150c456416bacf607740b5820a83bb012c02681dc84170e141c388a1061257f444d41f589fe0cfa0f6c1a90b12075e02583d2838b530ca0b84bb09ce1af42ef41a3a37e06c48c641919cce31720c7cc411886169c61e417d95ea12542f3816128a6140c36c86512d86102c9888251011611bc232865b28a253a42fb86bd083610740d08315005e0b9c555417b8c5e59da09fc369027d05e6637835f1b0d05de6de8b2b000e10620b7c4e9081a1254a0f93f082cf195433b415ba35a06c48c34109a86e13bc275408987f6531a00ac001002a2bcc1b6886325422ce45cb8b9301122c8a070c6fd0c520cf2059c3a909c2507203ccad70166313c0708c0506c201e45de86392e622fca070c109085a30ec29f80e11861042603c80b3189e2b5c5de83690c2a1a9c1bb870506e221849c88bdf0602311c0838c15015e58fc1054107abfe09d2059c079000210b40598bf3177a2f7c99f964d188d02ce00080b30859038616d8894816712bc602407998962b5c5de8079085a041c62783690d4e4e9442f87a70166311c5f9878917bd02ce5de8ad7020e313c1b4842d0d4e4e9442c85d3016603845e640b381663014313834a820f02cc4318c0480f300046258bbd189e188c56b83690212311c083807882132b5c5de8c4f06d202cc60293cd10c24e440ad81091861056e37f8503112a0bdc08a82e119462f7a084c53f1875041e56b89cf063254441d7820902fa)) (q (ReplayFast.packedGroup 6 0xec0028889085900ee8da8421087210d483a8905154100162628049248e0fbc0b891b502b2153427b87eb0fae0f3c1d0878324860f543f8803b000a03b4074907528da433201dc2350b4a048401d924d0022567c11f91e8809346d403381470091019e8da8151066d01260c084df248a012426d84e1098a05c47f2924b095a12a425591270082490c15581a10f061f643eb87d10e4e227c11a80670aca52a48f4418189be49141f68180828f03b40a3907483a71544925417182e2066610c924a82e306640e9803102e2074e0cc84fd03a614e402080ce83a746d403c81b124c6462a0ccd1b50332074c923854d00f25b840de81b12482462c2ee826a83a706642238fe509be491422690cd080e0eca0ccc1ef02e313f48938447236a15349259247080e06640b89075219a074c31a85a9231507be27e8041002907162a6924b095a491a0cdd7b514c5060692184a9249505c6223844d07ca4912090d22f048204848f4414781d2492cace90cc82535ed49254121a45e08ec1249205094a4932088d5d92199036e1f783f3248a0e9492140b9800e289a037c46326a201bc35e83c501b61a6c25f840b0c5e55442ec85150171036e06d808700de18bc35e83c52aa211849a892790c6610ac2ec95ab0561036e31786bd078a55449a880b988121194030406f88c602e4256852b0c5e1af41e2955126a249e4210840908ca10f42ec806f00c2051c0ae82752ab2036c37f8f6906de535c1068fdd1f1a3f347d98fd91ef63ce411d83f3117d036e93c93511472118417b82b0817318bc35e83c52aa24d4420a844508c603ec05c8409004a5b342ec40d5892a0712042c3a52bd610dca3e858d04024274121403b880203f414d4015967200ec5cb8639002a2d3411387bf15e50056191808515e600541138b2301aa036cad583af0bca2e4c1e2852c81b7035404286d70dfe1adc08840d5810a1b5c37f86b70212242409493cf13d902165798b39085a089c353803b172e005459189a7063a49dc4a0885f101a4a04b59859b172a035400d9453064500ee62d80851672125401d8309025e036c5ca822102421b5c35b88950f3a0b1c0c04121844e10b435386eb19ce21ac2cd859f0e524d7406a40db810a2ce401d812f092a1b3436c8b2301b621b49b4880d024210b4a2c8b05023504862dd879c81b7021459c812f06122e1c3758541085a2ac45b6403b807601e440780db164900ee042845f085a1b5c15b86b7092a1edc444879d007623f42e6846f134503561d88b5c803703542a08af101aa006c09081710a822e3c59b840f0c761a9c30b94f310c2217c3f288230f4e10a43318b2104fa09ec54541718a822e42090cb2503364a5c592401b8002035400d8541171d006e09080d5164a149c2c88715005e006c79d4121964a048400984ff2e9104861aa800101aa103c31d836d27d2006400d8ae9163607bc5a7401b881e185c00d82650a822bc200dc1730c7605c459d401996a62bec0bb8ba104ca0b7c75d80190f521f1415f82c300365c3c18483172ad2033a06ac0d516ee08ac36d80c701aa00bc5bb40d584662ccc063825b02420c241c180d4824308cc5ba86a72f590356136863904662dd430b81210cc6166c2d182bf16e2538415c88772e92561406a81f084b708cc5ba86a7122508ce59282af2f7508ae0008b74844f00545cd420fa066404c0d9904c832f065c5c28b49041e2df43568aef12362cd2107c20f17022d2411385c31175089e31387c9271e0c22107c6391692065c5c28aef0f7e2cd20f7c6ab03dd003e41f800e832f3d6c0008b8282df12540b784fd038904ee0be95428213126417481a08147105426e403f807e119c5ee403f8a86083a017ce1d005e22bc0178e1d021200c429a800716f100be431933f000208ac1b687171c3a00bc051803f027604262988e1d021104ee09d8dff19ae3bacb268db4827704ec0c2c007171904ee1c2883f001e18042d3813b1d12546441a87d5055904ee35485370276061424d83af0ad106166f783e91a8504ee113800716d500fe051802f04564cfc1b688631c3a202408485311de63804778803f0a6e35641138eb08213001c00a40a380024cfc70e842d014614c477a40a3805e0004431871b1c3a10b4115836d0a62381c77d859d0a6e1b9c75a82271abd00be0008e1d005e2afc216402f9c3a4cfc017824f014500be084802f092a0db438b88631c3a093c09d94050d2e0ba449884ea8277065ca85410990c63874078402f90c6387401780f1849e03c4775402f90c608ac1b6802f0d2e50143c984f300020f7c99f8e1d049e065c38e886f25ae23bca3f80a3a98a3ba2017c6fd0d7612540d082e912e21bf435d8495021200bc1b68717092a1aec37e81a1068e02ccb1f8839038609a2017c36d0dfa1aec24a81a105d21414280822b005e4cac0459305030a0f9c32a80a2805f00bc35d836d260a24741a7402f84561bf435d849503420b9c119933f06da1c5c2ef82e910c6000470e802f04e60d3c04b9509013a27f411c813a849f14c42a18078827724cc2e88a19141e20ac09d82bc84570db435d82cd049e08ac12d824d05c108ae12786fd0d760b3424a86d903420ba4173836d267e218c00082db070a003c1f084e70a021414a28808b0456165a16dd33f059a093c37e86bb092a1b640d082e906da) (q (ReplayFast.packedGroup 6 0x21841b3854118562fe498e8bcf070657fc06c863f021d036631186af0a7e036415f82d302321c6a06ccc2b0caa09b41c19341186e23ec47f8167056a036410f813f0276315c2ab9467108a4c4c24984910a3a0fc41e788290fb2099c1318720821f2bd462b40b9800e093a055c1710df102960038130813f26f4067406d845e423a02cd1f9279e043c1a6404d85aa026201ec05905aa026401e804d2dad00f6036838f2c62538c0f0968d007a11d418d406d80b20b54026806d013305940df4059809a0b4c16b872d0aa6001c03c80ab09fa22bc18d846301a9013604c809f0a9601342fc80d726ed013604c809f0a9614b42319377009a026404f854b0a5a10d409a8473041610bc05c82d505ae125409b882509d61a2414d80590335027e04f81990149038607281de81af14142808072817302e40268a9a8173001c01e821906350266003809901c2001c05c836d009a035a04cc0b9000e013423a809903d102e60268121005e47f4b4680b8824301340758007009a20e4070c03d0635013604f8007095a004c03c804d05a65ed4b1080e108c60c6a070c09f001a0fe414b817502d2285c1c9851e809b013400389a4814b001c03c404d8cda19a4086800700990166336866900260e3c0908325014a10bc473838500b2038429641218692001c090409f85a60b5c0d4809f286e02aa0d8d62f03a1066e1cc84770649027e04f81a905a658c4b1781d1071e034204fc1a9013e21fca1b809f00fa0e3c0a9409f833206a416982d701ba220c0128023013e03842fc4199803a004a052c0a50649065603c853518690606a13836a82fb0bc409841798a7e304a0b8c47d08f6013a0afc01307f201e201fc8af185e00fc0f981712a463b3a01fcc2f007e05c4147403f985e00bc0008e391d9a0de40af9701007d05c6149817106d2057a0b8c79702e208146178179032a5b920bcc6af007d05c6211846b115d057e0af85430a8e332a0afcbbb0a7e2ee20acc525002a14c40ac817102be14945a58af10dfe2c9443c81490a060bdc5c482bb042e04c20acc525002a237c2928015065e05c43118159171e1a9c381813110be0d9418e82dd0f4e04441a1820924f22e220acc52502b105c629280150a561e820afc52b02be14943d0801482bf149400a815f02da0d7c197416d86ea0b8c366854e82bf14944704131964204c40acc531002905269a3806e828f0f8c0be84e8826304c4590853f163e04ce27f801282632c842988015164214fc44e8b1e825b005439681d70a5904a62108129155254340038098825359a40968a3281330db40c340278a96061c01380992ae64fc2092c1b5019d02f61b780bc81c7038c32682e4824703fc0fc40a981522842020c041127d04864d28508822f001c0dc41118d562a2a084c60b02bd01c637f8108800701c400140fb877e432a006c2d705aa0034289851500c1003607d82d7009e173419483910726044415b82d505a600040df84690cda19a420080a1022e1adc224829d026a47e40ed81cb0cd6003208bc449026a1a5c8fc834c82230b5416b86d703da044402785cd2bf60fec273411185ae0b540f680fb8cde1be2065c0fb0e02032c1b2835b190503ee64b8ddd06ae361a06dcbfb17d20d7c5d940cb82f235ea05ec20d000902d605a80bd02da3932042c73d122d01a6147827880cf0cac5e1404990120d741b48e60808301041b0835d19f1010665283691cd500ae334851a800b00ac92380050a9a46d2002c041009200ac923800522ce003489380ff02923f949c3812512560fcc1fb83ef01b61d3c0d49243249a491421b87592bd604cc04292050616490414296d4809300ac002825e80830034020402b83a646d4015918b24965ed483a8049000a459c006912701fe05240d581250e821d3c21087430ae2019a024d18b001a449c0cd8276805700ac262800522ce003489380ff0292012409887590ee646d403492f520e901a6b14924a80cf101c497847f058a41d42238110809346d400281b722cd00ae0068041005500ee09181248057492c191962920ea00148b3800d224e03fc0a491b5005600ec0db92450a5e14cc092874f0e865764866845716d500ee8da800522ce06dc006873f224d00ae8da800522ce06dc006912701fe135c39995c2801b46d40e28271000a097c9239167236a06dc0a5924b096a5ed4921907507e603b41144005800a00ac006803b2cc2088c018403b80820034111802b000a0c8a006c02b000a46d4006803b2aba27ac89393d3231500ae8da924b0a9a491c20380050a960584256912702a212a415589270d6e051c7f289eb028213d48c5802b022e1ba403495c5249a48bc3aa845b248900ee00291b5035206c4adc918a801b00144f58672800b001407d80bf000a0124006843d09fa12ea002d1b50092491c2a6819902b21314006924307e613dc3f58743000a49140b890750076115c07b8b6d2c7205d201dc171219a5b84aec400da36a0124923854d0332003421c8435120a0052006c005248a0e942ef86bd236a012492381590a9a06642f090cd001a1dcc4498041025212d4482400d833246d402492470a9a5b8403c90cd01d2001492284e502e21d0ca4280cb23160a440ea81f5149500168da8049248e05642a68199098a05c41e483ef09ee1fac3f687d71dee1e0c1e79243001a) (ReplayFast.packedGroup 6 0x1bfc136807502e201dc17b4075809e08941ba81e900ea0df4113805106e20784055826d0dae062410d8353056659fc06980832db5062619486d70d1e1a8417386f109da0ffc9eb808b1572112c1e096cc80a308a4111805082e3003499640ababfe557a027c04f27c2091a027c225009e2334034404f83c2079c18b8329009e072416e80ab0b364d0c113818902e221b49b4876882e307840f386c925d6075c0b8822e8313022c2cd81e103ce1b24114818f25d6098c0c481d6831f21bc435934124e60f340fa81ae8157072416e804f06520c5c0f081e70d9207bc35a86f10dae08a405581d725d621b4435936924e60c3c0c78373011607d60698167037a545c0f441ef83920b7418b81e103ce18fc36481b90d621e7411480ab03ae4bac2ce886f10da4d049b494670b0a135418840ab815601420f0c1e10acd01d6112837106fa01d4136822683c307242cd85bb0b6e075c0dc82250d9a0784975886f2722513c0de41e18392089416e85b7037217042cd837106fa089c0f083170652022c1cd81bd06aa24f20f0c6d51c91070610f9311031d069622381a50382076e2a0813e8383111c00040d589fe2254230821901a901ee0e486ab0d7a4d4493c862f078a55441ca859b0b7218cc0de966d077a1a6c34a82fb00f6166411341af863609141b14137826e06ba0cbc09d264505ce08f853f15dd037e0b980ca818f00e40cb40c3807a11ac00a4043807a0b6201cc0390086037c2a280c68087010c235803981860bac103802f0c72213c01c40df8086003423d847d009e072c1cf40c38a7e082a025c0150a62082a021c5350029006e3b38015055e006a017c767002a006c79882af032d006e3b3801503ea2d4c0178be108d62d4431c801b0096037c799402f8ece00542308be08037010c00d81e1005e0d7c575404383c21a9ca7988590ba621849a086db018618e4360871d06e2070449b80cf0bda02140ed804283c307d40b9820083b7006c798819715ea3c9a01fc03f03b60b0c18441db807e18641848b410c721ffc98e403f800e02e40ed82c303620e04130863d05860da40f0931d0a9221bc11092d70532096c01f853f03dd076e00380b903b60b2468f41b1800a00441c781b1033508561b28357042900fe5c18007007e30da0dfc6ab0d8e594c1ca81b880eb4f6cb9793d8805f373c2d081bf04ce01d44fb802f1c522664135407584ce1964017826904ca514c988840904a24fcc10c846d00e9099e1388e2c805f00bc717826904ce38b4326800d2bad099e0178e2f04ce1682017c2711c5a06fc5d1802f06fa007a017c1bf04d22e8c0178bfd04ea27dc0c5802d0a6a047c5a24275837e09ce35394f32e4a5c6a138c26908d61682135c2671c5d09a671085411c49099e28786b70cb219fc0168495119a1b5c71285411c4215dc1dc84e684cb19fc01641518a061cb2033c3dd00cd0006000815080d300040344263800241ea05ec0010179045e0008116825b0004096408580020212065c0010195036e00080da8093000402440678002019a0c8c0010321097e00083c284b700041ed40578002015a106c0010419091e00082788087000402142438002290a11fc0010cd501060008040846b00044474233800227fa117c0011ae908ae00088c88453000461c422780022f42112c00117f508860008ec4842f000462f4215800239b2105c001172108060008b4283fb00045c241f580022d520f9c001175907c600088c483df000478141ed800231120f4c0011819079e0008c5883c3000470f41db800235e20ebc00118b9074e0008f00839700041b741c980022f9a0e2c001183d06fe0008e30837b00045e141b9800231520d1c0010a59066e0d181bd039245f2099c001026614b20acc0a502b2066c5ea4159814a05640cdc5430519066600085fe831f0004b49416d86aa091c478416382da00041608c8d02c6321c2308c8502d2324c64b82af192a302457a8c9082db322429f8c8a82d30b04646816308d6321a0b1c5411915009e0008c45180605b45f84001804e000200cc019149105660b18176807f06a42a38543007d05460a88549044a3ada0a8c483188904fe05c86a70c2a1c0c42c85d309f20dc442f880d0f4e21843f28659019e04fc5f88bdd06ce4a04088859b031e0824083963d1776304c1d780af084d04fe05c86a70c2a1c0c42c85d318061a0c5f840b9819e02e46214137839e06f48a84135a972088a025c61500950356a1b80d5054904a6129843109f607f4192407580ea154a090c0070029047607982d9085651b201bc151006d02d600081590a59005e0f38a9a8003005c0038000805f0dfc1bc8dce802f005c01780b5023a05cc03c85311805047606480b5816a14ec1278dfe816b00bc00b81730a765d02000c02f004e00540008120804f149c10a4019887a20e200bd3090002006400b885c8033000400b842d000e2afa00bc6bb000238742938017264205dc00c8007025204d401380b51c5e3a743d28211023a46044ed8a1c803356ec1aa80012a461c6c9908e1d16ca18e45c78411003104d6000812919710486298857a81ef1bfc3d680f7096e038a08cc3fb09d1043e2ad801481b344c417a91ee817302e4003817701b2061c05a810f0a4e4652087c00702ee02e405e80d9805e2f0462f942910b2174c29f8c3710be)))) (q (q (ReplayFast.packedGroup 6 0x7540ec803a8087008c1c2801f23aa00241c780050073456c18380ca8047007c8ea8009152e00e4015838f000a012401180432182015c8ad8307036608941b28bd280af0024015838f000a50dc03340439f5a0a82011c371057e100c02190c101ea56f406e91830046016c09e915a80870304021915b286e44b48c181ad006d010e0238157060e06cc1128bf711aa277431186c100ae4cd200fc24d054601041c782a3122a007ca6f95bd21820e1410f8039001200141b8800d008605dc1788365221a085ca1b81b322b5010e15f81bb00860c741b2822480872f1437586470101007e1c782a3043e00e40028371057e032c3668043001a019406f801f0c8e4de4040c26125a9019610a817680870934020c0fd05b100e67d6802b071e0014020832d00860934151891504620e2c06f820303520194006808912a613ec8868a7f020200e2032c23302ed0126074804900c64302021d1d500120104196815700560e3c002839102c60c1c8ad8065071606a40ea81d9230600dc8608ab528e2024c32b80e90086111c22680f923e600ec26f82d5044652fa032c041065a0e3c0028053870e0a9c86081bb047d01060158009071e00141c8806523aa058c183915b00820e0c1c39437221a0bc4638404182c60c1c8ad8157000a01041c29437221a0bc402987cb0ea6049a020c163060e456c0ab838b03aa07648c180410cae150464e4065872209341c782a3043e3eb40048157005600141b88163122a08c41018081221a022404b838529be56f40328040812f5c0c638408987221b542518e4881030bc40c08c6101fe040c98e86cd26d5019e0be910c80cb50dc8ad81b3019d015e2d6884c8083001486082ef06d61f2c3bf8041046e07dc2de90c68093467c076905880871dd40218ef701624162021c00505de1dd477b877d00824adc11b81f7016216f482f404185de0904109403b82ae43048c180370cae0574226806107f647ca01cd0c12f2e416201bd183218225f4886402b806e0e3c015817502a6001401d80f9007a0dc415f80bf24f200e41c19301008500de1c7802b02ea00dc0318153007a0014077932b074e019a01dc38f005605d401b806302a600141c888cd2cc221fc08b40398082015ca7d8048806f0e3c015817502a600dca718ab4806f0e3c0158175149210f4099402b8056088ca84838f01d500ae07095bd007a0e3c1b8802b000e001415f816d286e26f4256962902be5e940cf9151099a06541148bef0c2a09fa015c02b000e061a015c391071e56f4015800511e212b41c28921137a236c274815f0172138c0cf93be8057043404b81830d4900261c78005072246b4004923d0326067c8c3962920d900261c88fd7235a00dc83680f9007602641c280652b7a07548658a4f22ca03a40f587730eb2020491c80392b861144004911f1102111c0638089044600ac14a4089809a13fc044408181d207ac3b98759089a135c44080092b85019604c803b072246b48c3806522ca076486580e9012602840618881290a2a343a3810b2aba1f3ca5284c52472020425892368187111c22683e5247102861c891ad2476026e111854d002901961c89187007601941c8803720da3f5c91e843d013608e2032d1ad029648ec3b7854d099a019204cc0cf00770e4401b906d235a06a403190cb035a00ec8c34063854e568201dc391035200ec01b8c7520d900de1c88037235a056c0dd8118806f00dc067403ba2ca46b485081ab2b7a461a01bc391070e0e3c00291ad033e03b40d4803b00c61dd477b812105024794a539201008e094c14187730e861ddc0198fd71fa60dc407e962105b248fc11e866d0cd2030c25980a12476432c04c80e5128e5764afb911f22ca103c01b830d24d100ee0d48391235a03b41c78005033e04b416a854d247a48ec25680e5223e2a348b280ff007504b607e854b0352153491e923b095a28ec88f842125ea260c3ba4121a98202c48c3808f023356f486540ef84a613ea070c03101a258c40a940d9873200c41ce40d38396001204ed4e306aa05d404e883a8117008c06e403181a600c404587ae81a7022c1374031811600c41c780790336498c09b409f8272077a045c08b071e036404f819b00f1027e090808b813e038406980e10e5a04b404587e30b8e10ec05181ca811704b404f808b023250dc077412d81c20e4c096816b0df203f4396809f057e0d540999351116206c43e985b101724c449df80f10a9a078a096c40301c300f406b80b50e59027e00380b5000e1cb4005838f0ab60b54070963107260e3c01e812d016a051c4d6809e828f0b4ca218147255206a401e84c505fa45c48e5908b01da0eda096c2d5007a059c09c80730a0204b20b3c2d705a65dfc01e838f03a2033a06cc38f01b2048403c819703a103661c78137024201e2069c00b01e102ae055854101a502ae05580d388d606ba055c0ab0a8a30ba062c0af019d02ae23582190156108427f816e815711d460940838c8e01d60418075044e08941be804f037a085c360871d10da1e9c9b480cf0392045c062878903ce521c0dc408380ea00f4067407781b2001203ac227044a0df402781bd042e1b040eb819125d618643ff404f809e01a603c853103d9013e027850700d1014616880d302cd013e02888cd00a2013c1b881e1044a0dd41be81e9044e) (ReplayFast.packedGroup 6 0x10840008383019a033c0de80af007100060008225044e0df4366937910de4b5c01a81c1104206f201cc133211500d601a841103d900d601a81b90c3a108411280390be606f4029837106fa089c0e48091008e0844a3680c520b1014e01c81bd0be600d40dc8555001a08943669269044e0e0c17f80468073014c0418226806b003401a803900a608ac03a405b8a7e08a2009c0ab00250166235801280af5894009405581ee004a029c34b002501361eb801280934cb4009400d801a004a023c80f0025011632c840280871964458404188ea004a01ec65912a500ee96780128073521c00940378c56004a01ac627002500ce32c8488805f118c009402b8cb21742014c6a70d5e05da012c53b0a622f2a00ec53b0a6204fa00dc143028a01fc04540138036150c009401b804a001c00e801a804b004c00d853f048a30d200dc0f1000e043a009c013004a3baa009c013040a152c009811f1719004e70280290e36004c6dd8b8d06ce1abc0c28c41092a0dfc00d885f10b24da440685d3029e046c98a812b09e6113c77c40298a0600941118eea804b061429d8c40804712ac059401b80264f343828ef30c42006c745401f804a0e7a00ec245087d006e00d814900364d4493c8257003e176432884150026017437f801d01a5007e00d93510b7201ba00dc01b0c350076443835b06be31fa00dc01b0dfe0f1435e801d0dae56ac9a38327062642f200ec01b092a49e49a88257078a1af400e84bf003e1b6402f85d8803f0f1424a86bd003a12fc27e86ff26a24f1403881a10986021c173817b0b16000a00ec6ff092a49e49a882570d7a275436c93f90341006e9bf80f10026001c052801b11322cfa009c01d0026075a00ec54303a5004e00381f2801f00240078399001a03f4787400f80120e64168801d001e02d4009850d02fd00761068004801f003c41f93cb092e4f3c347932506f605fa006c00d00620074111400d801a002416a82d7003e0a6c1cc401f803e008c004803d0249007e0118009003e003404f8072804b00241cc400d801a00240d383988047008c0048399004a00f4004801f05a60c2409880d723f202f4aa9964300ee0e04067800f016a0e9425d4025803e035c11140238012007c06b849505aa0e6427484e7022658aa00fc03d05a600240988309018e554cb21801f004a008c0ee846b04be01dc002836506fa05a2011c03d00450096004800d05aa2292011c0130169007e01e8009018e01641cc400987220e3c002802b00120e1401780c7119a0212004c0370066007c0048955004a590a004c38f000a002401580330352008ca1b817d2205008e0dd81a9003e00cc0fd8253005600241c7800521763d548638157047600a41c19437043a425c178803921ae00d401180e6807302cc35a81588053002400f803303f6431c11d90bb02ae3d54129802b071e001401c9437043a425c1789643006a00a496490d6807304a40734035806a01543dd90db0aea434c1f989968067007c129804300723dcc01981a9008a26f4019c009007201048af823b008e454401d903301da00cc021814d003e094c015838f000a07ac58787750eee0fac77b87510092429c04788812bee111c21080fd2c4245cc376899307ea45bc8b694ad22d501268a895bd1026451c47690e702ca026c8b7404581ea0b6406e80e3004a0b2a020c043294e007a01cc043003e529c00480390476092402180528073007c9718043003e094c0208039008a010c01d8009029a007c129802b071e001416b862700920c1ca53905f006603b40268aa3161e1dd41f5875100c21e04889816524220fdc029d621242501367de81a901c629c2024c039008a010c01d8009029a00ac1c7800502460124073805306421ee43bb81eb0366083c0368033009a56c486b83f72c422522029c039071e0014029816306ca06dc1124049803e0e3c00295bd2c86537c0654039808600ec004814d003e094c1c7800507223e6c01c804901ea0b64971862701c6014e1c280ca8093413401980e7008a007c129802b00120e3c002839101fa588416c91cd0492048c881804d238e4efc1fb92d0808700ec004801f00560e3c002839105220e0c1c382a3054e012402180392176073406d4043829a010c07d89bd01b501260a69151214e40cc04789bd014d010e0d980db014e0c1c047905e80770024015839101f200ec021829105520a7c15182a700a603ec0a680491ee60be405d949f011a21fc0534049860e06cc7de80a7011a02ea021c01f0012010ca53894d0251010e00f804900863dcc094404981de03cc231946c8087007c01d802b2c6204a47aa81c71f0500ee004814d003e0e447cd91510072014c077803b009258c48be887f020a4b8c004801f0722010caee9621277d014e1c780050706032a024c01f005600241c7800501de013488192e301fe07e4021c249047647348d185b5045900ee07c825300c6047404a83852f5100e60fd8a76803f002400f919f071e0014177802b0261007e0158009071e001400f82ef026100de01580ce804706a47aa838b0552142a00fc38f000a007c1c18052803f007c8ea8009071e00140118385007200ec4588023035200240ab802b071e00140ea81d9230600dc8608ab50cae111c22685b123e6137c111403b804606a40158009071e001416b82d50086)) (q (ReplayFast.packedGroup 5 0x5e00b82192395005e00f801d00320044010822306620c2431e819d046a006c15f8131004a13cc0d486ab06aa198c41a8833101a1ca43c586df11ea005c14582890b5a07c458740258d560c7a010c01f0525004600c801f0a960044149401d803e0a4c00f8019061200842a582230606146428b82350022079450d82bf007a12141be801c8033008400f829300322722010c01f2e910046184801f00220b0c0b98af0802b005405a8150803f007c05e82af0041007e00f80238a62091400a401f803e2e3c5788639004609140988b3704ba04bc1398b2503162e2a011c001003e2e3c353834480431bfc05a824a803f0914025401b807e2bea00cc0c72b0a05040b08222802f00a43824013830e000a005c1a900070004603800b044600040018b0d0002000c011887e8007000c122800a800702f4010801300060e0c00d4013a8ca004a005c0bd115e0c6c00c801f016a002c0018023034650dc000856b092a04ec167807d005e0e344668017005625fc760401f96c2000200cc8af0002000ca1b801f27b2045405683512eba501c41c8c5a8017000405b831b08ae1a6c348800118b622bc2738025005e002c19a84ad003100960d19002801303640048154804309b4084401d8c7207fc0354013836a077c000400da9c60274068400383860006009800d035e0dcc0d280030a4a00341b997cf0002004c00681db035d003600184610006086400e800d02f200b2006c01d0006004c57a80d51832003405c401d8006007412a80b8803b004c00086db027e0004353935d10be203443088230fca14fc50a86c100021a9c00986390c2a000c2a582452396197447188f50b5e16b4ab186628027004c001400d80420002001c003049e090c013400380f2000c29b81ae80070ac40008035019e50a4064885f101a21849c88003049e2eec61f945307c6166ca279281187a4aac621400380f2000401a80cf285221642e980c9263a21849c8885f0dfe1604a1c931509160dc412780252bfe2eec13680510caa007436b800d10d230f435a877105d225c400183d90065003600680490a0655d4ab0401d800250a442c85d3263a009498a83710b02007455f800d00922664aac957500ae30f201ac24f17b90006000804f033100060e482250002071401a803910da20349b4804f042e00dc16e86ab063a4a042cd9351008206e403c859f050e079c114803b043e0154187804706fa089a01cc037263a089c05181af0a8207b201ac001038a0894034804f042e14940e480352a9e0dc408381bd2c9a06e201ac1c9063a1aac366886f10da208c40696b32ca606fc0f381b9092a01ea000c1ed00b6) (q (ReplayFast.packedGroup 3 0x1410c8013000604d4a8480010012005c05440098002538c0c64005817a001c000800300160d04002800927b600344de400b800e000405e8015001606a400c803100220e6200cc00b02aa06a4008800a802b06a400a800a802f073c2d54015826a04da008d3db026d003e00780110416091429f81fc8023012c007c01110f2003c008801716f2151400a4017801e00442a0853f00b22da200ac05916d50046011800f166e04c4008804d002900460078b8f15e249dc1b2885f0f4e20343c4811125022e24104859b00ad003e00f8879003e031c00783850525003e00c8011008a010c00b8399001e0964000881303a1) (ReplayFast.packedGroup 0 0x3c0028223000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33098 : (runProg 6 (evenMask 217) (s33098,get4 s33098 0) p33098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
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
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h63 h64 h78 h80 h86 h90 h91 h96 h104 h106 h109 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s33098 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R (R (R Z6698 u46 46) u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4414,(R (R Z7587 u64 64) u128 128),(R u65 Z849 65)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z4970,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2744 117),(R (R Z5482 u91 91) u109 109),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3967,(R Z6859 u46 46),(R u68 Z169 68)⟩,⟨Z1093,(R Z4638 u109 109),Z1093,Z1093⟩,⟨(R u104 Z2078 104),(R (R Z5086 u86 86) u90 90),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z2927 57),Z5677,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4113,(R Z7080 u80 80),(R u1 Z392 1)⟩,⟨Z1314,(R (R Z4769 u78 78) u91 91),Z1314,Z1314⟩,⟨(R u106 Z2270 106),(R Z5197 u90 90),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3158,(R Z5833 u109 109),Z3158,Z3158⟩⟩,⟨⟨Z639,(R Z4257 u90 90),(R Z7316 u46 46),Z639⟩,⟨(R u63 Z1573 63),(R Z4872 u78 78),(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨Z2613,(R (R (R Z5319 u90 90) u91 91) u109 109),Z2613,Z2613⟩,⟨Z3501,(R (R Z6290 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3797,Z6740,(R u65 Z26 65)⟩,⟨Z935,Z4506,Z7658,Z935⟩,⟨Z1924,Z5003,Z1924,Z1924⟩,⟨(R u53 Z2761 53),Z5521,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3996 u78 78),Z6906,(R u65 Z214 65)⟩,⟨Z1158,Z4674,Z1158,Z1158⟩,⟨(R u106 Z2164 106),(R Z5109 u86 86),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2944 121),Z5702,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z452,(R (R Z4157 u86 86) u109 109),Z7128,Z452⟩,⟨(R Z1415 u32 32),(R (R (R Z4791 u78 78) u90 90) u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2313,Z5223,Z2313,Z2313⟩,⟨Z3319,Z5864,Z3319,Z3319⟩⟩,⟨⟨Z669,(R Z4291 u90 90),(R Z7414 u80 80),Z669⟩,⟨Z1659,(R Z4891 u78 78),Z1659,Z1659⟩,⟨Z2669,(R Z5360 u90 90),Z2669,Z2669⟩,⟨Z3548,Z6358,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3835,(R Z6781 u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),Z4542,(R (R Z7740 u64 64) u128 128),(R u4 Z984 4)⟩,⟨Z1967,(R Z5032 u109 109),Z1967,Z1967⟩,⟨(R u53 Z2818 53),Z5556,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z281,(R Z4041 u78 78),(R (R Z6958 u64 64) u128 128),Z281⟩,⟨Z1185,Z4713,Z1185,Z1185⟩,⟨(R u106 Z2187 106),(R Z5141 u86 86),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 (R u57 Z3000 57) 63),Z5747,(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4182 u86 86),(R (R Z7172 u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1476,(R (R Z4810 u78 78) u91 91),Z1476,Z1476⟩,⟨(R u63 (R u47 Z2415 47) 63),Z5259,(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,⟨Z3376,(R (R Z6025 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z717,(R (R Z4338 u91 91) u109 109),(R (R (R Z7467 u64 64) u80 80) u128 128),Z717⟩,⟨(R u106 Z1749 106),(R Z4918 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2700,(R Z5397 u90 90),Z2700,Z2700⟩,⟨Z3591,Z6454,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3877,Z6818,(R u4 Z151 4)⟩,⟨(R u53 Z1027 53),Z4608,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u53 Z1027 53)⟩,⟨(R u104 Z2058 104),(R (R Z5057 u86 86) u90 90),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R Z2882 u40 40),Z5575,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z330,Z4086,Z7040,Z330⟩,⟨(R u57 Z1245 57),(R Z4749 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2225,(R (R Z5170 u86 86) u109 109),Z2225,Z2225⟩,⟨(R Z3074 u64 64),Z5809,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4222 u109 109),(R (R Z7237 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1510,(R Z4844 u78 78),Z1510,Z1510⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5290 u109 109),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3428,(R (R Z6166 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),Z4385,Z7513,(R (R Z755 u80 80) u111 111)⟩,⟨Z1805,(R Z4946 u90 90),Z1805,Z1805⟩,⟨(R u53 Z2724 53),(R Z5445 u91 91),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3672,(R Z6556 u46 46),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3775,(R Z6716 u80 80),(R u1 Z12 1)⟩,⟨Z864,(R Z4481 u109 109),(R Z7601 u46 46),Z864⟩,⟨(R u104 (R u68 Z1863 68) 104),Z4975,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2749 117),(R (R Z5486 u91 91) u109 109),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z3978 u78 78) u86 86),(R Z6879 u46 46),(R u68 Z173 68)⟩,⟨Z1099,Z4649,Z1099,Z1099⟩,⟨(R u104 Z2082 104),(R (R Z5093 u86 86) u91 91),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u121 Z2931 121),(R Z5682 u109 109),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4126 u86 86) u90 90),Z7086,(R u1 Z402 1)⟩,⟨Z1352,(R Z4775 u78 78),Z1352,Z1352⟩,⟨Z2276,(R Z5204 u90 90),Z2276,Z2276⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z5840,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4268 u90 90),(R Z7358 u46 46),(R (R Z649 u78 78) u109 109)⟩,⟨Z1593,(R (R Z4877 u78 78) u109 109),Z1593,Z1593⟩,⟨Z2639,(R Z5328 u90 90),Z2639,Z2639⟩,⟨Z3527,(R Z6306 u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R (R Z6747 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z956,Z4519,(R (R Z7681 u64 64) u128 128),Z956⟩,⟨(R (R Z1948 u40 40) u46 46),Z5008,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u117 Z2781 117),Z5526,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z236,(R (R Z4017 u78 78) u109 109),(R Z6917 u80 80),Z236⟩,⟨Z1164,Z4682,Z1164,Z1164⟩,⟨(R u106 Z2173 106),(R Z5113 u86 86),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2948 57),Z5721,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4162 u86 86),Z7137,(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 Z1439 96),(R (R Z4795 u78 78) u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2388,Z5228,Z2388,Z2388⟩,⟨Z3331,Z5958,Z3331,Z3331⟩⟩,⟨⟨Z705,(R Z4297 u90 90),(R Z7435 u80 80),Z705⟩,⟨(R u65 Z1698 65),(R Z4896 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2680,(R (R Z5382 u90 90) u109 109),Z2680,Z2680⟩,⟨Z3568,Z6394,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3854,(R (R Z6789 u46 46) u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R Z4589 u109 109),(R Z7764 u46 46),(R u4 Z990 4)⟩,⟨(R u47 Z1988 47),Z5037,(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R u53 Z2822 53),(R Z5561 u109 109),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z304,(R Z4050 u86 86),(R (R Z6981 u64 64) u128 128),Z304⟩,⟨(R Z1203 u32 32),(R (R Z4733 u78 78) u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2193,(R Z5146 u86 86),Z2193,Z2193⟩,⟨(R u63 (R u57 Z3010 57) 63),(R Z5790 u109 109),(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4192 u90 90),(R Z7188 u80 80),(R u4 Z548 4)⟩,⟨Z1487,(R Z4817 u78 78),Z1487,Z1487⟩,⟨(R u63 (R u47 Z2421 47) 63),(R Z5277 u109 109),(R u63 (R u47 Z2421 47) 63),(R u63 (R u47 Z2421 47) 63)⟩,⟨Z3386,Z6038,Z3386,Z3386⟩⟩,⟨⟨(R u47 Z721 47),(R Z4344 u91 91),(R (R Z7484 u46 46) u80 80),(R u47 Z721 47)⟩,⟨Z1765,Z4926,Z1765,Z1765⟩,⟨Z2706,(R Z5401 u90 90),Z2706,Z2706⟩,⟨Z3596,(R (R Z6492 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3881,Z6830,(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),Z4613,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 Z2062 104),(R (R Z5065 u86 86) u109 109),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 Z2895 104),Z5581,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4092 u109 109),(R Z7053 u80 80),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),(R (R Z4754 u78 78) u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2237 u111 111),(R Z5176 u86 86),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3088,(R Z5817 u109 109),Z3088,Z3088⟩⟩,⟨⟨(R Z595 u80 80),Z4229,(R (R Z7264 u64 64) u128 128),(R Z595 u80 80)⟩,⟨Z1520,(R Z4850 u78 78),Z1520,Z1520⟩,⟨Z2581,Z5298,Z2581,Z2581⟩,⟨Z3451,Z6184,Z3451,Z3451⟩⟩,⟨⟨Z773,(R Z4392 u109 109),(R (R Z7530 u64 64) u128 128),Z773⟩,⟨Z1815,(R Z4952 u91 91),Z1815,Z1815⟩,⟨(R u53 Z2729 53),(R Z5449 u91 91),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3684,(R (R Z6597 u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,Z6726,(R u1 Z16 1)⟩,⟨Z882,Z4486,(R (R Z7626 u64 64) u128 128),Z882⟩,⟨(R u53 Z1879 53),Z4993,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2753,(R Z5491 u91 91),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z3985 u78 78) u90 90),Z6888,(R u1 Z180 1)⟩,⟨Z1129,Z4656,Z1129,Z1129⟩,⟨(R u57 Z2100 57),(R (R Z5097 u86 86) u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2935 121),Z5687,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4133 u86 86),Z7099,(R u65 Z422 65)⟩,⟨Z1364,(R Z4779 u78 78),Z1364,Z1364⟩,⟨(R u106 Z2281 106),(R Z5211 u91 91),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3205 u128 128),Z5845,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z654,(R (R Z4281 u90 90) u109 109),(R (R Z7382 u64 64) u128 128),Z654⟩,⟨(R u96 Z1637 96),(R (R Z4881 u78 78) u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2659,(R Z5335 u90 90),Z2659,Z2659⟩,⟨Z3533,(R Z6330 u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z35,Z3826,(R Z6760 u46 46),Z35⟩,⟨(R Z968 u91 91),(R Z4524 u109 109),Z7697,(R Z968 u91 91)⟩,⟨(R u104 Z1954 104),Z5022,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2787 117),Z5530,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z249,(R Z4025 u78 78),(R Z6934 u80 80),Z249⟩,⟨Z1169,Z4688,Z1169,Z1169⟩,⟨(R u106 Z2177 106),(R Z5131 u86 86),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2955 57),(R Z5726 u109 109),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z515,(R Z4168 u86 86),(R (R Z7144 u64 64) u128 128),Z515⟩,⟨Z1450,(R (R Z4801 u78 78) u91 91),Z1450,Z1450⟩,⟨(R u63 (R u47 Z2404 47) 63),Z5232,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3351,Z5974,Z3351,Z3351⟩⟩,⟨⟨(R u47 Z709 47),(R Z4303 u90 90),(R (R Z7449 u46 46) u80 80),(R u47 Z709 47)⟩,⟨(R Z1734 u42 42),(R (R Z4905 u86 86) u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2690,(R Z5387 u90 90),Z2690,Z2690⟩,⟨Z3575,Z6410,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3861,Z6795,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),Z4596,(R (R Z7796 u64 64) u128 128),(R u68 Z1006 68)⟩,⟨(R u104 Z2004 104),Z5042,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u117 Z2844 117),Z5566,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z316,(R Z4057 u90 90),(R (R Z7008 u64 64) u128 128),Z316⟩,⟨(R u96 Z1216 96),(R Z4740 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u47 Z2200 47),(R Z5160 u86 86),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u57 Z3014 57),Z5796,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4205,(R (R (R Z7201 u64 64) u80 80) u128 128),(R u4 Z557 4)⟩,⟨Z1498,(R Z4822 u78 78),Z1498,Z1498⟩,⟨(R u104 Z2491 104),Z5281,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3413,Z6074,Z3413,Z3413⟩⟩,⟨⟨(R u47 Z725 47),(R Z4354 u91 91),Z7494,(R u47 Z725 47)⟩,⟨Z1788,Z4935,Z1788,Z1788⟩,⟨Z2713,(R (R Z5423 u91 91) u109 109),Z2713,Z2713⟩,⟨Z3633,Z6526,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3885,(R Z6844 u46 46),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R Z4625 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2067 104),(R (R Z5074 u86 86) u90 90),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z2907 u128 128),(R Z5655 u109 109),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z4102,(R (R Z7067 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1300,(R (R (R Z4760 u78 78) u86 86) u109 109),Z1300,Z1300⟩,⟨(R Z2241 u111 111),(R Z5181 u86 86),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3099 u128 128),(R Z5823 u109 109),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z609,Z4238,(R (R (R Z7289 u46 46) u64 64) u128 128),Z609⟩,⟨Z1553,(R Z4854 u78 78),Z1553,Z1553⟩,⟨Z2598,Z5303,Z2598,Z2598⟩,⟨Z3458,(R (R Z6230 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R Z782 u32 32),Z4397,(R (R Z7545 u64 64) u128 128),(R Z782 u32 32)⟩,⟨(R u4 Z1828 4),(R (R Z4958 u91 91) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z5457 u91 91),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3729,(R (R Z6628 u64 64) u128 128),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,Z6734,(R u65 Z22 65)⟩,⟨(R Z914 u90 90),Z4494,(R (R Z7642 u64 64) u128 128),(R Z914 u90 90)⟩,⟨(R u117 Z1907 117),Z4997,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2757 53),(R Z5497 u91 91),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z3989 u78 78) u91 91),Z6901,(R u65 Z207 65)⟩,⟨Z1151,Z4664,Z1151,Z1151⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5103 u86 86),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2939 121),Z5693,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4144 u86 86),Z7123,(R u65 Z430 65)⟩,⟨Z1396,(R (R (R Z4784 u78 78) u90 90) u91 91),Z1396,Z1396⟩,⟨Z2287,(R Z5216 u91 91),Z2287,Z2287⟩,⟨Z3209,Z5855,Z3209,Z3209⟩⟩,⟨⟨Z660,(R Z4286 u90 90),(R Z7398 u80 80),Z660⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z4886 u78 78),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2665,(R Z5354 u90 90),Z2665,Z2665⟩,⟨Z3540,(R (R (R Z6346 u64 64) u80 80) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,Z6767,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),Z4530,(R (R Z7717 u64 64) u128 128),(R u4 Z976 4)⟩,⟨(R u104 Z1963 104),Z5027,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 (R u53 Z2808 53) 63),(R Z5551 u109 109),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4033 u78 78),(R (R Z6942 u46 46) u80 80),(R (R Z275 u78 78) u86 86)⟩,⟨Z1179,Z4702,Z1179,Z1179⟩,⟨(R u106 Z2183 106),(R Z5135 u86 86),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2977 121),Z5734,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z526,(R Z4174 u86 86),(R (R Z7151 u64 64) u128 128),Z526⟩,⟨(R Z1471 u61 61),(R (R Z4806 u78 78) u91 91),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u47 Z2410 47),Z5251,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3357,Z5992,Z3357,Z3357⟩⟩,⟨⟨Z713,(R Z4322 u91 91),(R Z7456 u80 80),Z713⟩,⟨(R u106 Z1740 106),(R Z4912 u86 86),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2695,(R (R Z5392 u90 90) u109 109),Z2695,Z2695⟩,⟨Z3583,Z6442,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3873,(R (R Z6805 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u68 Z1013 68),Z4602,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z1013 68)⟩,⟨(R u104 Z2013 104),Z5049,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2859,Z5570,Z2859,Z2859⟩⟩,⟨⟨Z323,(R Z4064 u91 91),(R (R (R Z7033 u46 46) u64 64) u128 128),Z323⟩,⟨(R Z1231 u86 86),(R Z4745 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2217,(R (R Z5166 u86 86) u109 109),Z2217,Z2217⟩,⟨(R u121 Z3039 121),Z5800,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4218,Z7206,(R u4 Z564 4)⟩,⟨Z1506,(R Z4840 u78 78),Z1506,Z1506⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5286 u109 109),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3422,(R Z6110 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z748,(R Z4364 u91 91),Z7503,Z748⟩,⟨Z1796,(R Z4941 u90 90),Z1796,Z1796⟩,⟨Z2717,(R Z5427 u91 91),Z2717,Z2717⟩,⟨Z3644,Z6540,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3942 u109 109),Z6851,(R u68 Z165 68)⟩,⟨Z1087,(R Z4630 u109 109),Z1087,Z1087⟩,⟨(R u104 Z2072 104),(R (R (R Z5080 u86 86) u90 90) u109 109),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z2918 57),Z5673,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4108,(R Z7072 u80 80),(R u68 Z372 68)⟩,⟨Z1310,(R (R Z4764 u78 78) u86 86),Z1310,Z1310⟩,⟨(R Z2266 u42 42),(R Z5188 u86 86),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3103 u128 128),(R Z5828 u109 109),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z620,Z4248,(R Z7298 u80 80),Z620⟩,⟨(R u63 Z1569 63),(R (R Z4868 u78 78) u109 109),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2608,Z5310,Z2608,Z2608⟩,⟨Z3472,Z6254,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z814 1),Z4404,Z7569,(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),(R Z4963 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),(R Z5477 u91 91),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3735,Z6682,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R (R (R Z6700 u46 46) u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z4469,Z7588,(R u65 Z851 65)⟩,⟨(R u68 Z1859 68),(R Z4971 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),(R (R Z5483 u91 91) u109 109),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z170 68),(R Z3974 u78 78),(R (R Z6862 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1096,(R Z4641 u109 109),Z1096,Z1096⟩,⟨(R u104 Z2079 104),(R (R Z5088 u86 86) u91 91),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u57 Z2928 57),Z5678,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4116,(R (R (R Z7081 u64 64) u80 80) u128 128),(R u1 Z395 1)⟩,⟨Z1346,(R Z4770 u78 78),Z1346,Z1346⟩,⟨(R u106 Z2271 106),(R Z5199 u90 90),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z5835 u109 109),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4258 u90 90),(R (R Z7319 u64 64) u128 128),(R Z646 u78 78)⟩,⟨(R u96 Z1581 96),(R Z4873 u78 78),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2623,(R (R Z5320 u90 90) u91 91),Z2623,Z2623⟩,⟨Z3503,(R (R Z6292 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3799,Z6743,(R u65 Z28 65)⟩,⟨Z938,Z4508,(R (R Z7659 u64 64) u128 128),Z938⟩,⟨Z1931,(R Z5004 u109 109),Z1931,Z1931⟩,⟨(R u53 Z2762 53),Z5523,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4001 u78 78),Z6908,(R u65 Z218 65)⟩,⟨Z1160,Z4677,Z1160,Z1160⟩,⟨(R u106 Z2166 106),(R Z5110 u86 86),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2945 121),(R Z5717 u109 109),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z461,(R (R Z4158 u86 86) u109 109),(R Z7133 u46 46),Z461⟩,⟨(R Z1419 u32 32),(R (R Z4792 u78 78) u90 90),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5224,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3323,Z5866,Z3323,Z3323⟩⟩,⟨⟨(R Z676 u46 46),(R Z4293 u90 90),(R (R (R Z7422 u64 64) u80 80) u128 128),(R Z676 u46 46)⟩,⟨(R u1 Z1663 1),(R Z4892 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2671,(R Z5364 u90 90),Z2671,Z2671⟩,⟨Z3550,Z6362,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3837,(R Z6783 u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),Z4545,(R (R Z7747 u64 64) u128 128),(R u4 Z986 4)⟩,⟨Z1968,(R Z5033 u109 109),Z1968,Z1968⟩,⟨(R u53 Z2819 53),Z5557,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z301,(R Z4042 u78 78),Z6962,Z301⟩,⟨Z1186,Z4714,Z1186,Z1186⟩,⟨(R u106 Z2188 106),(R Z5142 u86 86),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3001 57),Z5748,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4184 u86 86),(R Z7173 u80 80),(R Z544 u91 91)⟩,⟨Z1479,(R (R Z4811 u78 78) u91 91),Z1479,Z1479⟩,⟨(R u63 (R u47 Z2417 47) 63),(R Z5260 u109 109),(R u63 (R u47 Z2417 47) 63),(R u63 (R u47 Z2417 47) 63)⟩,⟨Z3382,(R (R Z6026 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u47 Z718 47),(R (R Z4340 u91 91) u109 109),(R Z7472 u80 80),(R u47 Z718 47)⟩,⟨Z1750,(R Z4919 u86 86),Z1750,Z1750⟩,⟨Z2703,(R Z5398 u90 90),Z2703,Z2703⟩,⟨Z3593,(R Z6478 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3878,Z6819,(R u4 Z152 4)⟩,⟨(R u53 Z1030 53),Z4609,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u104 Z2059 104),(R (R Z5058 u86 86) u91 91),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R Z2883 u40 40) u64 64),Z5577,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z332,Z4087,Z7042,Z332⟩,⟨(R u57 Z1248 57),(R (R Z4751 u78 78) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,(R Z5172 u86 86),Z2230,Z2230⟩,⟨(R Z3075 u64 64),Z5811,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4225,(R Z7244 u46 46),(R u68 Z586 68)⟩,⟨Z1517,(R Z4845 u78 78),Z1517,Z1517⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5294,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3430,(R (R Z6168 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),Z4386,Z7514,(R (R Z756 u80 80) u111 111)⟩,⟨Z1808,(R Z4948 u90 90),Z1808,Z1808⟩,⟨(R u53 Z2725 53),(R (R Z5446 u91 91) u109 109),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3674,(R (R Z6566 u64 64) u128 128),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3776,Z6718,(R u1 Z13 1)⟩,⟨Z869,(R Z4482 u109 109),Z7603,Z869⟩,⟨(R u68 Z1864 68),Z4976,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2750 117),(R Z5488 u91 91),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z3980 u78 78) u86 86),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1100,Z4650,Z1100,Z1100⟩,⟨Z2083,(R (R (R Z5094 u86 86) u91 91) u109 109),Z2083,Z2083⟩,⟨(R u121 Z2932 121),(R Z5683 u109 109),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4128 u86 86) u90 90),Z7093,(R u65 Z415 65)⟩,⟨Z1358,(R (R Z4776 u78 78) u109 109),Z1358,Z1358⟩,⟨Z2278,(R Z5206 u90 90),Z2278,Z2278⟩,⟨(R (R Z3183 u46 46) u61 61),Z5841,(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4270 u90 90),(R (R Z7361 u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z4878 u78 78) u109 109),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2645,(R (R Z5332 u90 90) u109 109),Z2645,Z2645⟩,⟨Z3528,(R Z6310 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,Z6750,(R u65 Z32 65)⟩,⟨(R Z964 u91 91),Z4520,(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z964 u91 91)⟩,⟨(R Z1949 u46 46),Z5009,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2782 117),Z5527,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z237,(R (R Z4018 u78 78) u109 109),Z6923,Z237⟩,⟨Z1165,Z4683,Z1165,Z1165⟩,⟨(R u106 Z2174 106),(R Z5127 u86 86),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2950 57),Z5722,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z493,(R Z4164 u86 86),Z7140,Z493⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z4796 u78 78) u90 90),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R u106 Z2391 106),Z5229,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3335,Z5962,Z3335,Z3335⟩⟩,⟨⟨Z706,(R Z4298 u90 90),(R Z7439 u80 80),Z706⟩,⟨(R u65 Z1700 65),(R Z4898 u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2681,(R Z5383 u90 90),Z2681,Z2681⟩,⟨Z3570,(R (R Z6398 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3858,(R Z6791 u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R Z4590 u109 109),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 Z999 68)⟩,⟨Z1990,Z5038,Z1990,Z1990⟩,⟨(R u117 Z2833 117),(R Z5562 u109 109),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z306,(R Z4052 u86 86),(R (R Z6991 u64 64) u128 128),Z306⟩,⟨(R Z1207 u32 32),(R (R Z4735 u78 78) u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u47 Z2194 47),(R (R Z5157 u86 86) u109 109),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u63 (R u57 Z3011 57) 63),(R Z5792 u109 109),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4194 u91 91),(R Z7191 u80 80),(R u4 Z551 4)⟩,⟨Z1495,(R (R Z4818 u78 78) u109 109),Z1495,Z1495⟩,⟨Z2454,Z5278,Z2454,Z2454⟩,⟨Z3388,Z6040,Z3388,Z3388⟩⟩,⟨⟨Z722,(R Z4346 u91 91),(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),Z722⟩,⟨Z1773,(R Z4929 u109 109),Z1773,Z1773⟩,⟨Z2707,(R Z5406 u90 90),Z2707,Z2707⟩,⟨Z3601,Z6494,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3882,Z6831,(R u4 Z158 4)⟩,⟨(R u117 Z1062 117),Z4614,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 Z2064 104),(R Z5066 u86 86),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2897 104),Z5582,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u4 Z340 4),Z4097,Z7056,(R u4 Z340 4)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4756 u78 78) u86 86),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2238 u111 111),(R Z5178 u86 86),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3092,(R Z5819 u109 109),Z3092,Z3092⟩⟩,⟨⟨Z599,Z4230,(R (R Z7271 u64 64) u128 128),Z599⟩,⟨(R Z1521 u32 32),(R (R Z4851 u78 78) u109 109),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2582,Z5299,Z2582,Z2582⟩,⟨Z3454,Z6206,Z3454,Z3454⟩⟩,⟨⟨(R Z779 u32 32),Z4393,Z7531,(R Z779 u32 32)⟩,⟨Z1818,(R Z4954 u91 91),Z1818,Z1818⟩,⟨(R u53 Z2731 53),(R Z5450 u91 91),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3725,(R (R Z6600 u64 64) u128 128),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,(R (R Z6730 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z885,Z4489,(R (R Z7632 u64 64) u128 128),Z885⟩,⟨(R u53 Z1885 53),(R Z4994 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2754 53),(R Z5492 u91 91),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z3986 u78 78) u90 90),Z6892,(R u1 Z186 1)⟩,⟨Z1134,Z4657,Z1134,Z1134⟩,⟨(R u57 Z2102 57),(R (R Z5098 u86 86) u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2936 121),Z5688,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4134 u86 86),(R (R Z7106 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1365,(R Z4780 u78 78),Z1365,Z1365⟩,⟨(R u106 Z2282 106),(R Z5213 u91 91),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3206 u128 128),Z5847,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z655,(R (R Z4282 u90 90) u109 109),(R (R Z7391 u64 64) u128 128),Z655⟩,⟨(R u96 Z1643 96),(R Z4883 u78 78),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2660,(R Z5336 u90 90),Z2660,Z2660⟩,⟨Z3534,(R (R Z6336 u46 46) u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3827,(R (R Z6763 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z969 u91 91),Z4526,Z7703,(R Z969 u91 91)⟩,⟨Z1955,Z5023,Z1955,Z1955⟩,⟨(R Z2805 u86 86),Z5533,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z250,(R Z4026 u78 78),(R Z6935 u80 80),Z250⟩,⟨Z1176,Z4693,Z1176,Z1176⟩,⟨(R u106 Z2178 106),(R Z5132 u86 86),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2973 121),(R Z5728 u109 109),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z517,(R Z4169 u86 86),Z7145,Z517⟩,⟨Z1461,(R (R Z4802 u78 78) u91 91),Z1461,Z1461⟩,⟨(R u47 Z2406 47),Z5233,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3352,Z5978,Z3352,Z3352⟩⟩,⟨⟨Z710,(R Z4305 u90 90),(R Z7451 u80 80),Z710⟩,⟨Z1735,(R (R Z4906 u86 86) u91 91),Z1735,Z1735⟩,⟨Z2692,(R Z5388 u90 90),Z2692,Z2692⟩,⟨Z3577,Z6412,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3862,Z6796,(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),Z4597,(R (R Z7802 u64 64) u128 128),(R u68 Z1008 68)⟩,⟨(R u104 Z2007 104),Z5044,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u117 Z2845 117),Z5567,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z317,(R Z4058 u90 90),(R (R Z7015 u64 64) u128 128),Z317⟩,⟨(R u96 Z1217 96),(R Z4742 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u47 Z2202 47),(R Z5161 u86 86),(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R u57 Z3015 57),Z5797,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4206,Z7202,(R u4 Z560 4)⟩,⟨Z1499,(R Z4823 u78 78),Z1499,Z1499⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z5282,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3415,(R (R Z6098 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z742,(R Z4358 u91 91),Z7499,Z742⟩,⟨Z1789,(R (R Z4937 u90 90) u91 91),Z1789,Z1789⟩,⟨Z2714,(R Z5424 u91 91),Z2714,Z2714⟩,⟨Z3635,(R (R Z6529 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3886,Z6846,(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R Z4626 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z2068 104),(R (R Z5076 u86 86) u90 90),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z2914 57),Z5656,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4105,(R Z7069 u80 80),(R u68 Z361 68)⟩,⟨Z1302,(R (R Z4761 u78 78) u86 86),Z1302,Z1302⟩,⟨Z2242,(R Z5184 u86 86),Z2242,Z2242⟩,⟨(R Z3100 u128 128),(R Z5824 u109 109),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z615,Z4242,(R (R Z7292 u64 64) u128 128),Z615⟩,⟨Z1564,(R Z4855 u78 78),Z1564,Z1564⟩,⟨Z2599,Z5304,Z2599,Z2599⟩,⟨Z3469,(R (R Z6232 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R Z783 u32 32),Z4398,(R (R Z7551 u64 64) u128 128),(R Z783 u32 32)⟩,⟨(R u4 Z1833 4),(R Z4959 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R (R Z5473 u91 91) u109 109),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3730,Z6634,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,Z6736,(R u65 Z23 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4501,Z7650,(R (R Z915 u86 86) u90 90)⟩,⟨(R u117 Z1909 117),Z4998,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),(R Z5500 u91 91),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z3992 u78 78) u91 91),(R Z6902 u80 80),(R u65 Z208 65)⟩,⟨Z1153,Z4665,Z1153,Z1153⟩,⟨(R u121 Z2123 121),(R Z5106 u86 86),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),Z5694,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4146 u86 86),(R Z7124 u46 46),(R u65 Z431 65)⟩,⟨Z1397,(R (R Z4785 u78 78) u90 90),Z1397,Z1397⟩,⟨Z2293,(R Z5217 u91 91),Z2293,Z2293⟩,⟨(R u63 (R u47 Z3231 47) 63),Z5857,(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨Z663,(R Z4288 u90 90),(R Z7401 u80 80),Z663⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z4887 u78 78),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2666,(R (R Z5355 u90 90) u109 109),Z2666,Z2666⟩,⟨Z3545,(R (R (R Z6348 u64 64) u80 80) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3831,Z6769,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),Z4533,(R (R Z7726 u64 64) u128 128),(R u4 Z978 4)⟩,⟨(R u104 Z1964 104),(R Z5029 u109 109),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u53 Z2809 53),Z5552,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4034 u78 78),(R (R (R Z6945 u64 64) u80 80) u128 128),(R Z277 u86 86)⟩,⟨Z1180,Z4704,Z1180,Z1180⟩,⟨(R u106 Z2184 106),(R Z5136 u86 86),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z5735,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z532,(R Z4177 u86 86),(R (R Z7157 u64 64) u128 128),Z532⟩,⟨(R Z1472 u61 61),(R (R Z4807 u78 78) u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 (R u47 Z2411 47) 63),Z5252,(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨Z3359,Z5994,Z3359,Z3359⟩⟩,⟨⟨(R u47 Z714 47),(R Z4326 u91 91),(R (R Z7457 u46 46) u80 80),(R u47 Z714 47)⟩,⟨(R u106 Z1743 106),(R (R Z4913 u86 86) u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2697,(R (R Z5393 u90 90) u109 109),Z2697,Z2697⟩,⟨Z3585,(R (R Z6446 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3874,Z6809,(R u4 Z148 4)⟩,⟨(R u68 Z1015 68),Z4604,(R (R Z7832 u64 64) u128 128),(R u68 Z1015 68)⟩,⟨Z2016,Z5051,Z2016,Z2016⟩,⟨Z2866,Z5572,Z2866,Z2866⟩⟩,⟨⟨Z327,Z4066,(R (R Z7036 u64 64) u128 128),Z327⟩,⟨Z1235,(R Z4746 u78 78),Z1235,Z1235⟩,⟨Z2219,(R (R Z5167 u86 86) u109 109),Z2219,Z2219⟩,⟨Z3052,Z5804,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z566 4),Z4219,(R (R Z7214 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1507,(R (R Z4841 u78 78) u109 109),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5287 u109 109),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3424,Z6114,Z3424,Z3424⟩⟩,⟨⟨(R Z752 u80 80),Z4373,Z7510,(R Z752 u80 80)⟩,⟨Z1799,(R Z4943 u90 90),Z1799,Z1799⟩,⟨Z2718,(R Z5428 u91 91),Z2718,Z2718⟩,⟨Z3645,Z6550,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3943 u109 109),(R Z6852 u46 46),(R u68 Z166 68)⟩,⟨Z1088,(R Z4633 u109 109),Z1088,Z1088⟩,⟨(R u104 Z2073 104),(R (R Z5081 u86 86) u90 90),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z2920 57),Z5674,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4109,(R Z7073 u80 80),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1311,(R (R Z4765 u78 78) u86 86),Z1311,Z1311⟩,⟨Z2267,(R Z5190 u86 86),Z2267,Z2267⟩,⟨(R Z3104 u128 128),(R Z5829 u109 109),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z621,(R (R Z4253 u90 90) u91 91),(R (R Z7303 u46 46) u80 80),Z621⟩,⟨Z1570,(R Z4869 u78 78),Z1570,Z1570⟩,⟨Z2609,(R (R Z5313 u90 90) u91 91),Z2609,Z2609⟩,⟨Z3473,Z6256,Z3473,Z3473⟩⟩,⟨⟨(R u65 Z840 65),Z4406,(R (R Z7577 u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z4964 u91 91),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2741 117),(R Z5478 u91 91),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3737,(R (R Z6686 u64 64) u128 128),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,(R (R Z6710 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z4470,(R (R Z7596 u64 64) u128 128),(R u65 Z854 65)⟩,⟨(R u68 Z1860 68),Z4972,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2747 117),(R (R Z5484 u91 91) u109 109),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z3976 u78 78),(R (R Z6868 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1097,(R Z4642 u109 109),Z1097,Z1097⟩,⟨(R u104 Z2080 104),(R (R Z5090 u86 86) u91 91),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z5680 u109 109),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4122 u86 86),Z7082,(R u1 Z398 1)⟩,⟨Z1347,(R Z4772 u78 78),Z1347,Z1347⟩,⟨(R u106 Z2272 106),(R (R Z5200 u90 90) u109 109),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3180 u61 61) u64 64),Z5838,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4265 u90 90),(R (R Z7342 u64 64) u128 128),(R (R Z647 u78 78) u109 109)⟩,⟨(R u96 Z1582 96),(R Z4874 u78 78),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2634,(R (R Z5322 u90 90) u91 91),Z2634,Z2634⟩,⟨Z3505,(R Z6298 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,(R Z6744 u46 46),(R u65 Z29 65)⟩,⟨Z940,Z4517,(R (R Z7666 u64 64) u128 128),Z940⟩,⟨(R (R Z1945 u40 40) u46 46),Z5005,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u53 Z2763 53),(R Z5524 u109 109),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4006 u78 78),(R Z6913 u46 46),(R u65 Z219 65)⟩,⟨Z1161,Z4678,Z1161,Z1161⟩,⟨(R u106 Z2167 106),(R Z5111 u86 86),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2946,Z5718,Z2946,Z2946⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4160 u86 86) u109 109),Z7135,(R Z462 u42 42)⟩,⟨(R Z1420 u32 32),(R (R Z4793 u78 78) u90 90),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2385 106),Z5226,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3325,Z5869,Z3325,Z3325⟩⟩,⟨⟨(R Z677 u46 46),(R Z4294 u90 90),(R Z7424 u80 80),(R Z677 u46 46)⟩,⟨(R u65 Z1689 65),(R Z4894 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2675,(R (R Z5365 u90 90) u109 109),Z2675,Z2675⟩,⟨Z3563,Z6366,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3839,(R Z6784 u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),Z4546,(R (R Z7753 u64 64) u128 128),(R u4 Z987 4)⟩,⟨Z1975,(R Z5034 u109 109),Z1975,Z1975⟩,⟨(R u63 (R u53 Z2820 53) 63),(R Z5559 u109 109),(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨Z302,(R Z4043 u78 78),Z6966,Z302⟩,⟨Z1189,Z4721,Z1189,Z1189⟩,⟨Z2189,(R Z5143 u86 86),Z2189,Z2189⟩,⟨(R u57 Z3002 57),Z5750,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4189 u90 90),Z7179,(R Z545 u91 91)⟩,⟨Z1481,(R Z4814 u78 78),Z1481,Z1481⟩,⟨(R u63 (R u47 Z2418 47) 63),Z5261,(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3384,(R (R Z6028 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z719,(R Z4341 u91 91),(R (R (R Z7473 u64 64) u80 80) u128 128),Z719⟩,⟨(R u106 Z1755 106),(R Z4921 u90 90),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2704,(R Z5399 u90 90),Z2704,Z2704⟩,⟨Z3594,(R (R Z6489 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3879,Z6827,(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),Z4610,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 Z2060 104),(R Z5059 u86 86),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R (R Z2885 u40 40) u64 64),Z5578,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨Z334,Z4088,(R Z7049 u46 46),Z334⟩,⟨(R u57 Z1250 57),(R (R (R Z4752 u78 78) u86 86) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2235,(R Z5174 u86 86),Z2235,Z2235⟩,⟨Z3086,Z5812,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z587 68),Z4226,(R (R Z7247 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1518,(R Z4846 u78 78),Z1518,Z1518⟩,⟨Z2560,Z5295,Z2560,Z2560⟩,⟨Z3441,Z6170,Z3441,Z3441⟩⟩,⟨⟨(R Z757 u111 111),(R Z4389 u109 109),(R (R Z7521 u64 64) u128 128),(R Z757 u111 111)⟩,⟨Z1813,(R Z4949 u90 90),Z1813,Z1813⟩,⟨(R u53 Z2726 53),(R Z5447 u91 91),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3675,(R (R Z6568 u64 64) u128 128),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3778,Z6719,(R u1 Z14 1)⟩,⟨Z875,(R Z4483 u109 109),(R (R Z7604 u64 64) u128 128),Z875⟩,⟨Z1871,Z4977,Z1871,Z1871⟩,⟨(R u117 Z2751 117),(R Z5489 u91 91),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z175,(R Z3982 u78 78),(R (R Z6883 u64 64) u128 128),Z175⟩,⟨Z1101,Z4653,Z1101,Z1101⟩,⟨(R u57 Z2095 57),(R (R Z5095 u86 86) u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),(R Z5684 u109 109),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4129 u86 86) u91 91),(R (R Z7094 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1361,(R Z4777 u78 78),Z1361,Z1361⟩,⟨(R u106 Z2279 106),(R Z5208 u91 91),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3203,Z5843,Z3203,Z3203⟩⟩,⟨⟨(R Z651 u109 109),(R Z4278 u90 90),(R (R Z7369 u64 64) u128 128),(R Z651 u109 109)⟩,⟨(R u96 Z1633 96),(R (R Z4879 u78 78) u109 109),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2649,(R Z5333 u90 90),Z2649,Z2649⟩,⟨Z3530,(R Z6312 u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3809,Z6751,(R u65 Z33 65)⟩,⟨Z966,(R Z4521 u109 109),(R (R Z7687 u64 64) u128 128),Z966⟩,⟨(R (R Z1950 u40 40) u46 46),Z5010,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u117 Z2784 117),Z5528,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z243,(R (R Z4020 u78 78) u109 109),(R (R Z6931 u64 64) u128 128),Z243⟩,⟨Z1166,Z4685,Z1166,Z1166⟩,⟨(R u106 Z2175 106),(R Z5129 u86 86),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2951 57),Z5723,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z512,(R Z4165 u86 86),(R Z7141 u46 46),Z512⟩,⟨Z1447,(R (R Z4797 u78 78) u90 90),Z1447,Z1447⟩,⟨(R (R Z2398 u78 78) u109 109),Z5230,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3337,Z5966,Z3337,Z3337⟩⟩,⟨⟨Z707,(R Z4301 u90 90),(R (R (R Z7443 u64 64) u80 80) u128 128),Z707⟩,⟨Z1706,(R Z4899 u78 78),Z1706,Z1706⟩,⟨Z2683,(R Z5385 u90 90),Z2683,Z2683⟩,⟨Z3572,(R (R Z6400 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3859,(R (R (R Z6792 u64 64) u80 80) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4592 u109 109),(R (R Z7768 u64 64) u128 128),(R u68 Z1002 68)⟩,⟨(R u47 Z1995 47),Z5039,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2835 117),(R Z5563 u109 109),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z310,Z4054,(R (R Z7000 u64 64) u128 128),Z310⟩,⟨(R Z1208 u32 32),(R (R Z4736 u78 78) u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u47 Z2196 47),(R Z5158 u86 86),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u63 (R u57 Z3012 57) 63),(R Z5793 u109 109),(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4196 u91 91),(R Z7193 u80 80),(R u4 Z554 4)⟩,⟨Z1496,(R Z4819 u78 78),Z1496,Z1496⟩,⟨(R u47 Z2461 47),Z5279,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3390,(R Z6042 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u47 Z723 47),(R Z4350 u91 91),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u47 Z723 47)⟩,⟨Z1782,Z4930,Z1782,Z1782⟩,⟨Z2709,(R Z5412 u90 90),Z2709,Z2709⟩,⟨Z3613,Z6496,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3883,(R (R Z6838 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u117 Z1064 117),Z4616,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 Z2065 104),(R Z5071 u86 86),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 Z2901 104),Z5584,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u4 Z345 4),Z4098,Z7058,(R u4 Z345 4)⟩,⟨Z1290,(R (R Z4757 u78 78) u86 86),Z1290,Z1290⟩,⟨Z2239,(R Z5179 u86 86),Z2239,Z2239⟩,⟨Z3094,(R Z5820 u109 109),Z3094,Z3094⟩⟩,⟨⟨Z602,Z4233,(R (R Z7277 u64 64) u128 128),Z602⟩,⟨(R u96 Z1530 96),(R Z4852 u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2583,Z5300,Z2583,Z2583⟩,⟨Z3455,Z6214,Z3455,Z3455⟩⟩,⟨⟨Z780,Z4394,Z7537,Z780⟩,⟨(R u4 Z1822 4),(R Z4955 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),(R Z5455 u91 91),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3726,(R Z6614 u46 46),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3784,Z6732,(R u65 Z20 65)⟩,⟨(R (R Z911 u86 86) u90 90),Z4490,Z7633,(R (R Z911 u86 86) u90 90)⟩,⟨(R u117 Z1900 117),Z4995,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2755 53),(R Z5494 u91 91),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z3987 u78 78) u90 90),Z6896,(R u65 Z202 65)⟩,⟨Z1135,Z4658,Z1135,Z1135⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5099 u86 86) u91 91),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2937 121),Z5689,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4141 u86 86),Z7108,(R u65 Z427 65)⟩,⟨Z1367,(R Z4781 u78 78),Z1367,Z1367⟩,⟨(R u106 Z2284 106),(R (R Z5214 u91 91) u109 109),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3207 u128 128),Z5848,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z657,(R (R Z4284 u90 90) u109 109),(R (R (R Z7394 u46 46) u64 64) u128 128),Z657⟩,⟨(R u96 (R Z1653 u80 80) 96),(R Z4884 u78 78),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2661,(R Z5338 u90 90),Z2661,Z2661⟩,⟨Z3538,(R Z6342 u80 80),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3828,(R Z6764 u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,Z4528,(R (R Z7704 u64 64) u128 128),Z970⟩,⟨(R u104 Z1961 104),Z5025,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2806,(R Z5534 u109 109),Z2806,Z2806⟩⟩,⟨⟨Z251,(R Z4029 u78 78),(R Z6937 u80 80),Z251⟩,⟨Z1177,Z4698,Z1177,Z1177⟩,⟨(R u106 Z2180 106),(R Z5133 u86 86),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2974 121),(R Z5729 u109 109),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z518,(R Z4170 u86 86),(R Z7148 u46 46),Z518⟩,⟨(R Z1469 u61 61),(R (R Z4804 u78 78) u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u63 (R u47 Z2407 47) 63),Z5249,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3353,Z5986,Z3353,Z3353⟩⟩,⟨⟨Z711,(R Z4306 u90 90),(R (R (R Z7452 u64 64) u80 80) u128 128),Z711⟩,⟨(R Z1736 u42 42),(R Z4907 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2693,(R (R Z5390 u90 90) u109 109),Z2693,Z2693⟩,⟨Z3579,Z6422,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3866,Z6797,(R u4 Z145 4)⟩,⟨(R u68 Z1010 68),Z4598,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 Z1010 68)⟩,⟨(R u104 Z2009 104),Z5045,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u117 Z2848 117),Z5568,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z321,(R Z4061 u91 91),(R (R Z7021 u64 64) u128 128),Z321⟩,⟨(R u96 Z1226 96),(R (R Z4743 u78 78) u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2204,(R Z5163 u86 86),Z2204,Z2204⟩,⟨(R u121 Z3027 121),Z5798,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4210,Z7203,(R u4 Z561 4)⟩,⟨Z1500,(R Z4824 u78 78),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5283,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,(R (R Z6100 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z743,(R Z4361 u91 91),(R (R Z7500 u64 64) u128 128),Z743⟩,⟨Z1790,(R Z4938 u90 90),Z1790,Z1790⟩,⟨Z2715,(R Z5425 u91 91),Z2715,Z2715⟩,⟨Z3641,(R (R Z6530 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3910 u90 90),(R (R Z6847 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R Z1070 u86 86),(R Z4628 u109 109),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2070 104),(R (R Z5077 u86 86) u90 90),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z2916 57),Z5659,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4106,(R Z7070 u80 80),(R u68 Z366 68)⟩,⟨Z1305,(R (R Z4762 u78 78) u86 86),Z1305,Z1305⟩,⟨Z2248,(R Z5185 u86 86),Z2248,Z2248⟩,⟨(R Z3101 u128 128),(R Z5825 u109 109),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z618,Z4245,(R Z7295 u80 80),Z618⟩,⟨(R u63 Z1566 63),(R Z4856 u78 78),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2602,Z5305,Z2602,Z2602⟩,⟨Z3470,(R Z6234 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R Z784 u32 32),Z4400,(R (R (R Z7563 u46 46) u64 64) u128 128),(R Z784 u32 32)⟩,⟨(R u4 Z1834 4),(R Z4960 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),(R Z5474 u91 91),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3732,(R (R Z6650 u64 64) u128 128),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3792,Z6738,(R u65 Z24 65)⟩,⟨(R (R Z916 u86 86) u90 90),Z4502,(R (R Z7651 u64 64) u128 128),(R (R Z916 u86 86) u90 90)⟩,⟨(R u117 Z1913 117),Z4999,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2759 53),(R Z5503 u91 91),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3993 u78 78),Z6903,(R u65 Z212 65)⟩,⟨Z1155,Z4666,Z1155,Z1155⟩,⟨(R u121 Z2125 121),(R (R Z5107 u86 86) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),Z5695,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z440,(R Z4154 u86 86),Z7126,Z440⟩,⟨Z1398,(R (R Z4788 u78 78) u90 90),Z1398,Z1398⟩,⟨(R u47 Z2306 47),(R Z5218 u91 91),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5858,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z664,(R Z4289 u90 90),(R Z7402 u80 80),Z664⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z4889 u78 78),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2667,(R Z5356 u90 90),Z2667,Z2667⟩,⟨Z3546,Z6350,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3832,(R Z6775 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z980 4),Z4538,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z980 4)⟩,⟨(R u104 Z1965 104),(R Z5030 u109 109),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u53 Z2810 53),Z5554,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4037 u78 78),Z6946,(R (R Z279 u78 78) u86 86)⟩,⟨Z1181,Z4710,Z1181,Z1181⟩,⟨(R u106 Z2185 106),(R Z5139 u86 86),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z5736,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4178 u86 86),(R (R Z7166 u64 64) u128 128),(R Z540 u91 91)⟩,⟨(R Z1473 u61 61),(R (R Z4808 u78 78) u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u47 Z2412 47),Z5253,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3373,Z6002,Z3373,Z3373⟩⟩,⟨⟨(R u47 Z715 47),(R Z4333 u91 91),(R Z7459 u80 80),(R u47 Z715 47)⟩,⟨Z1744,(R Z4914 u86 86),Z1744,Z1744⟩,⟨Z2698,(R (R Z5394 u90 90) u109 109),Z2698,Z2698⟩,⟨Z3586,(R (R Z6448 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3875,Z6810,(R u4 Z149 4)⟩,⟨(R u68 Z1016 68),Z4605,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z1016 68)⟩,⟨Z2022,Z5052,Z2022,Z2022⟩,⟨(R (R Z2880 u40 40) u64 64),Z5573,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨Z328,Z4068,(R Z7038 u80 80),Z328⟩,⟨(R u57 Z1239 57),(R Z4747 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,(R (R Z5168 u86 86) u109 109),Z2223,Z2223⟩,⟨Z3072,Z5807,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z574 68),Z4220,(R Z7223 u46 46),(R u68 Z574 68)⟩,⟨Z1508,(R Z4842 u78 78),Z1508,Z1508⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5288 u109 109),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3425,Z6126,Z3425,Z3425⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),Z4374,(R (R Z7511 u64 64) u128 128),(R (R Z753 u80 80) u111 111)⟩,⟨Z1802,(R (R Z4944 u90 90) u109 109),Z1802,Z1802⟩,⟨(R u53 Z2721 53),(R Z5429 u91 91),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3647,Z6552,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3950,Z6854,(R u68 Z167 68)⟩,⟨Z1090,(R Z4634 u109 109),Z1090,Z1090⟩,⟨(R u104 Z2076 104),(R (R Z5082 u86 86) u90 90),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z2922 57),Z5675,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4110,(R Z7077 u80 80),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1312,(R (R Z4766 u78 78) u86 86),Z1312,Z1312⟩,⟨(R Z2268 u42 42),(R (R Z5193 u90 90) u91 91),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z5830 u109 109),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z625,(R (R Z4254 u90 90) u91 91),(R (R (R Z7306 u64 64) u80 80) u128 128),Z625⟩,⟨(R u63 Z1571 63),(R Z4870 u78 78),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2610,(R (R Z5315 u90 90) u91 91),Z2610,Z2610⟩,⟨Z3489,Z6274,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z843 65),Z4409,Z7579,(R u65 Z843 65)⟩,⟨(R u68 Z1853 68),Z4967,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),(R Z5479 u91 91),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3738,(R (R Z6688 u64 64) u128 128),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R (R Z6712 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z859,Z4478,Z7597,Z859⟩,⟨(R u104 (R u68 Z1862 68) 104),Z4974,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2748 117),(R (R Z5485 u91 91) u109 109),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z3977 u78 78) u86 86),(R (R Z6877 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1098,(R Z4644 u109 109),Z1098,Z1098⟩,⟨(R u104 Z2081 104),(R (R Z5091 u86 86) u91 91),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u121 Z2930 121),(R Z5681 u109 109),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4125 u86 86) u90 90),Z7085,(R u1 Z401 1)⟩,⟨Z1349,(R Z4773 u78 78),Z1349,Z1349⟩,⟨Z2274,(R Z5201 u90 90),Z2274,Z2274⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z5839,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4266 u90 90),(R (R Z7352 u64 64) u128 128),(R (R Z648 u78 78) u109 109)⟩,⟨(R u96 Z1587 96),(R (R Z4876 u78 78) u109 109),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2635,(R (R Z5325 u90 90) u91 91),Z2635,Z2635⟩,⟨Z3506,(R Z6302 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,Z6746,(R u65 Z30 65)⟩,⟨Z941,Z4518,(R (R Z7672 u64 64) u128 128),Z941⟩,⟨(R (R Z1946 u40 40) u46 46),Z5006,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u117 Z2780 117),Z5525,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z225,(R Z4016 u78 78),(R (R Z6916 u64 64) u128 128),Z225⟩,⟨Z1163,Z4681,Z1163,Z1163⟩,⟨(R u106 Z2169 106),(R Z5112 u86 86),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2947 57),Z5719,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4161 u86 86),(R (R Z7136 u64 64) u128 128),(R Z466 u42 42)⟩,⟨(R u96 Z1438 96),(R (R Z4794 u78 78) u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u106 Z2386 106),(R Z5227 u109 109),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3327,Z5954,Z3327,Z3327⟩⟩,⟨⟨(R Z678 u46 46),(R Z4296 u90 90),(R (R (R Z7433 u64 64) u80 80) u128 128),(R Z678 u46 46)⟩,⟨(R u65 Z1692 65),(R Z4895 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2677,(R Z5368 u90 90),Z2677,Z2677⟩,⟨Z3566,(R Z6386 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3841,(R Z6788 u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),Z4548,(R (R Z7762 u64 64) u128 128),(R u4 Z989 4)⟩,⟨Z1977,Z5036,Z1977,Z1977⟩,⟨(R u63 (R u53 Z2821 53) 63),(R Z5560 u109 109),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨Z303,(R Z4044 u78 78),(R (R Z6970 u64 64) u128 128),Z303⟩,⟨Z1195,Z4722,Z1195,Z1195⟩,⟨(R u47 Z2190 47),(R Z5144 u86 86),(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u57 Z3003 57),(R Z5789 u109 109),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z546,(R Z4190 u90 90),(R (R Z7187 u64 64) u128 128),Z546⟩,⟨Z1485,(R Z4815 u78 78),Z1485,Z1485⟩,⟨(R u63 (R u47 Z2420 47) 63),Z5266,(R u63 (R u47 Z2420 47) 63),(R u63 (R u47 Z2420 47) 63)⟩,⟨Z3385,Z6034,Z3385,Z3385⟩⟩,⟨⟨(R u47 Z720 47),(R Z4342 u91 91),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u47 Z720 47)⟩,⟨Z1761,Z4923,Z1761,Z1761⟩,⟨Z2705,(R Z5400 u90 90),Z2705,Z2705⟩,⟨Z3595,(R (R Z6490 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3880,(R (R Z6828 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u53 Z1033 53),Z4612,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u104 Z2061 104),(R Z5061 u86 86),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u104 Z2891 104),Z5579,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4090 u109 109),(R (R Z7052 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2236 u111 111),(R Z5175 u86 86),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3087,Z5814,Z3087,Z3087⟩⟩,⟨⟨(R u68 Z592 68),Z4228,(R (R Z7256 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1519,(R Z4847 u78 78),Z1519,Z1519⟩,⟨Z2576,Z5296,Z2576,Z2576⟩,⟨Z3446,(R Z6174 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z762,(R Z4390 u109 109),Z7522,Z762⟩,⟨Z1814,(R Z4950 u90 90),Z1814,Z1814⟩,⟨(R u53 Z2728 53),(R Z5448 u91 91),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3677,Z6594,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,Z6722,(R u1 Z15 1)⟩,⟨Z879,Z4485,(R (R Z7617 u64 64) u128 128),Z879⟩,⟨(R u53 Z1874 53),Z4991,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2752 117),(R Z5490 u91 91),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3984 u78 78),(R Z6886 u80 80),(R u1 Z176 1)⟩,⟨Z1102,Z4654,Z1102,Z1102⟩,⟨(R u57 Z2097 57),(R (R Z5096 u86 86) u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2934 121),(R Z5685 u109 109),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4130 u86 86) u91 91),Z7098,(R u65 Z421 65)⟩,⟨Z1363,(R Z4778 u78 78),Z1363,Z1363⟩,⟨(R u106 Z2280 106),(R Z5210 u91 91),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3204,Z5844,Z3204,Z3204⟩⟩,⟨⟨Z653,(R Z4280 u90 90),(R Z7373 u46 46),Z653⟩,⟨(R u96 Z1634 96),(R (R Z4880 u78 78) u109 109),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2658,(R Z5334 u90 90),Z2658,Z2658⟩,⟨Z3531,(R Z6322 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,Z6755,(R u65 Z34 65)⟩,⟨(R Z967 u91 91),(R Z4522 u109 109),(R (R Z7696 u64 64) u128 128),(R Z967 u91 91)⟩,⟨(R u104 Z1952 104),(R Z5021 u109 109),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 Z2785 117),Z5529,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z248,(R Z4021 u78 78),(R Z6933 u80 80),Z248⟩,⟨Z1167,Z4686,Z1167,Z1167⟩,⟨(R u106 Z2176 106),(R (R Z5130 u86 86) u109 109),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2953 57),(R Z5725 u109 109),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z514,(R Z4166 u86 86),Z7143,Z514⟩,⟨Z1449,(R (R Z4799 u78 78) u91 91),Z1449,Z1449⟩,⟨(R u47 Z2402 47),Z5231,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3341,(R Z5970 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z708,(R Z4302 u90 90),(R Z7444 u80 80),Z708⟩,⟨Z1712,(R Z4901 u78 78),Z1712,Z1712⟩,⟨Z2684,(R Z5386 u90 90),Z2684,Z2684⟩,⟨Z3574,Z6406,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3860,Z6793,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),Z4594,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u68 Z1004 68)⟩,⟨(R Z2000 u40 40),Z5040,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u117 Z2836 117),(R Z5564 u109 109),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z315,Z4056,Z7007,Z315⟩,⟨(R u96 Z1213 96),(R Z4737 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2198,(R Z5159 u86 86),Z2198,Z2198⟩,⟨(R u57 Z3013 57),(R Z5794 u109 109),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4198,(R (R Z7198 u46 46) u80 80),(R u4 Z555 4)⟩,⟨Z1497,(R Z4820 u78 78),Z1497,Z1497⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5280,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3412,(R Z6044 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u47 Z724 47),(R Z4352 u91 91),Z7492,(R u47 Z724 47)⟩,⟨Z1787,Z4934,Z1787,Z1787⟩,⟨Z2710,(R Z5419 u91 91),Z2710,Z2710⟩,⟨Z3620,Z6514,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3884,Z6839,(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),(R Z4622 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u104 Z2066 104),(R (R (R Z5073 u86 86) u90 90) u91 91),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 Z2904 104),Z5654,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u4 Z346 4),Z4101,(R Z7064 u46 46),(R u4 Z346 4)⟩,⟨Z1299,(R (R Z4759 u78 78) u86 86),Z1299,Z1299⟩,⟨(R Z2240 u111 111),(R Z5180 u86 86),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3098,(R Z5821 u109 109),Z3098,Z3098⟩⟩,⟨⟨Z603,Z4234,(R (R Z7286 u64 64) u128 128),Z603⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z4853 u78 78),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2585,Z5301,Z2585,Z2585⟩,⟨Z3456,(R (R Z6229 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R Z781 u32 32),Z4396,(R (R Z7538 u64 64) u128 128),(R Z781 u32 32)⟩,⟨(R u4 Z1827 4),(R Z4957 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),(R (R Z5456 u91 91) u109 109),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3727,(R (R Z6626 u64 64) u128 128),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R Z6733 u80 80),(R u65 Z21 65)⟩,⟨(R Z913 u86 86),Z4493,Z7635,(R Z913 u86 86)⟩,⟨(R u117 Z1903 117),Z4996,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2756 53),(R Z5496 u91 91),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z3988 u78 78) u90 90),(R (R Z6900 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1137,Z4662,Z1137,Z1137⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5100 u86 86) u91 91),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2938 121),Z5690,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4142 u86 86),(R (R Z7117 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1394,(R Z4782 u78 78),Z1394,Z1394⟩,⟨Z2285,(R Z5215 u91 91),Z2285,Z2285⟩,⟨(R Z3208 u128 128),Z5850,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z658,(R Z4285 u90 90),(R (R Z7397 u64 64) u128 128),Z658⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z4885 u78 78),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2663,(R Z5352 u90 90),Z2663,Z2663⟩,⟨Z3539,(R (R (R Z6345 u64 64) u80 80) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3829,Z6766,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),Z4529,(R (R Z7711 u64 64) u128 128),(R u4 Z973 4)⟩,⟨(R u104 Z1962 104),Z5026,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u53 Z2807 53),Z5537,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z254,(R Z4032 u78 78),(R Z6941 u80 80),Z254⟩,⟨Z1178,Z4701,Z1178,Z1178⟩,⟨(R u106 Z2182 106),(R Z5134 u86 86),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z5730 u109 109),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z523,(R Z4172 u86 86),Z7150,Z523⟩,⟨(R Z1470 u61 61),(R (R (R Z4805 u78 78) u91 91) u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u63 (R u47 Z2409 47) 63),(R Z5250 u109 109),(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨Z3355,Z5990,Z3355,Z3355⟩⟩,⟨⟨(R u47 Z712 47),(R Z4314 u91 91),(R Z7453 u80 80),(R u47 Z712 47)⟩,⟨(R Z1738 u42 42),(R Z4909 u86 86),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2694,(R (R Z5391 u90 90) u109 109),Z2694,Z2694⟩,⟨Z3581,Z6430,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3868,(R Z6802 u46 46),(R u4 Z146 4)⟩,⟨(R u68 Z1012 68),Z4600,(R (R Z7817 u64 64) u128 128),(R u68 Z1012 68)⟩,⟨(R u104 Z2010 104),Z5048,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2857 u127 127),Z5569,(R Z2857 u127 127),(R Z2857 u127 127)⟩⟩,⟨⟨Z322,(R Z4062 u91 91),(R (R Z7030 u64 64) u128 128),Z322⟩,⟨(R u96 Z1228 96),(R Z4744 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u47 Z2207 47),(R (R Z5165 u86 86) u109 109),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z3028 121),Z5799,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4217,Z7205,(R u4 Z563 4)⟩,⟨Z1505,(R Z4838 u78 78),Z1505,Z1505⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5285 u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,Z6106,Z3418,Z3418⟩⟩,⟨⟨Z745,(R Z4362 u91 91),Z7501,Z745⟩,⟨Z1793,(R Z4940 u90 90),Z1793,Z1793⟩,⟨Z2716,(R Z5426 u91 91),Z2716,Z2716⟩,⟨Z3642,(R (R Z6532 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3930,Z6848,(R u68 Z164 68)⟩,⟨Z1077,(R Z4629 u109 109),Z1077,Z1077⟩,⟨(R u104 Z2071 104),(R (R Z5079 u86 86) u90 90),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z2917 57),(R Z5672 u109 109),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z4107,(R Z7071 u80 80),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1309,(R (R Z4763 u78 78) u86 86),Z1309,Z1309⟩,⟨(R Z2264 u42 42),(R Z5187 u86 86),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3102,(R Z5826 u109 109),Z3102,Z3102⟩⟩,⟨⟨Z619,Z4246,(R Z7297 u80 80),Z619⟩,⟨(R u63 Z1568 63),(R Z4857 u78 78),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2607,Z5307,Z2607,Z2607⟩,⟨Z3471,(R Z6236 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z811,Z4402,(R (R Z7566 u64 64) u128 128),Z811⟩,⟨(R u4 Z1838 4),(R Z4962 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2739 117),(R Z5476 u91 91),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3733,(R (R Z6652 u64 64) u128 128),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,Z6739,(R u65 Z25 65)⟩,⟨Z917,Z4505,Z7652,Z917⟩,⟨(R Z1919 u109 109),Z5000,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2760 53),(R Z5506 u91 91),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3994 u78 78),Z6904,(R u65 Z213 65)⟩,⟨Z1157,Z4673,Z1157,Z1157⟩,⟨(R u106 Z2163 106),(R Z5108 u86 86),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2943 121),Z5698,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z446,(R Z4156 u86 86),(R (R Z7127 u64 64) u128 128),Z446⟩,⟨Z1409,(R (R Z4790 u78 78) u90 90),Z1409,Z1409⟩,⟨(R u47 Z2308 47),(R Z5219 u91 91),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3317,Z5860,Z3317,Z3317⟩⟩,⟨⟨Z666,(R Z4290 u90 90),(R (R (R Z7410 u64 64) u80 80) u128 128),Z666⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z4890 u78 78),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2668,(R Z5359 u90 90),Z2668,Z2668⟩,⟨Z3547,Z6354,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3833,(R (R Z6778 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),Z4540,(R (R Z7732 u64 64) u128 128),(R u4 Z982 4)⟩,⟨(R u104 Z1966 104),(R Z5031 u109 109),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u63 (R u53 Z2817 53) 63),Z5555,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4038 u78 78),Z6950,(R (R Z280 u78 78) u86 86)⟩,⟨Z1182,Z4712,Z1182,Z1182⟩,⟨(R u106 Z2186 106),(R (R Z5140 u86 86) u109 109),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2999,Z5745,Z2999,Z2999⟩⟩,⟨⟨Z541,(R Z4181 u86 86),(R (R (R Z7169 u46 46) u64 64) u128 128),Z541⟩,⟨Z1475,(R (R Z4809 u78 78) u91 91),Z1475,Z1475⟩,⟨(R u63 (R u47 Z2413 47) 63),Z5254,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3375,Z6022,Z3375,Z3375⟩⟩,⟨⟨Z716,(R Z4334 u91 91),(R (R (R Z7460 u64 64) u80 80) u128 128),Z716⟩,⟨(R u106 Z1746 106),(R Z4916 u86 86),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2699,(R (R Z5395 u90 90) u109 109),Z2699,Z2699⟩,⟨Z3589,Z6450,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3876,(R (R Z6817 u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1023,Z4606,(R (R Z7848 u64 64) u128 128),Z1023⟩,⟨(R Z2029 u111 111),Z5054,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2881 u64 64),Z5574,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z329,Z4085,Z7039,Z329⟩,⟨(R u57 Z1242 57),(R Z4748 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,(R (R Z5169 u86 86) u109 109),Z2224,Z2224⟩,⟨(R Z3073 u64 64),Z5808,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4221 u109 109),(R (R Z7226 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1509,(R Z4843 u78 78),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5289 u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3427,Z6130,Z3427,Z3427⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z4378,Z7512,(R (R Z754 u80 80) u111 111)⟩,⟨Z1803,(R Z4945 u90 90),Z1803,Z1803⟩,⟨(R u53 Z2722 53),(R Z5443 u91 91),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3651,(R Z6554 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3966,(R (R Z6855 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1092,(R Z4637 u109 109),Z1092,Z1092⟩,⟨(R u104 Z2077 104),(R (R Z5084 u86 86) u90 90),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u57 Z2926 57),Z5676,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4111,(R (R Z7078 u46 46) u80 80),(R u1 Z389 1)⟩,⟨Z1313,(R (R Z4768 u78 78) u90 90),Z1313,Z1313⟩,⟨(R u106 Z2269 106),(R Z5194 u90 90),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z5832 u109 109),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z637,(R (R Z4256 u90 90) u91 91),Z7310,Z637⟩,⟨(R u63 Z1572 63),(R Z4871 u78 78),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2611,(R (R Z5318 u90 90) u91 91),Z2611,Z2611⟩,⟨Z3491,(R Z6280 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z845 65),Z4413,(R Z7584 u46 46),(R u65 Z845 65)⟩,⟨(R u68 Z1854 68),Z4968,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2743 117),(R (R Z5481 u91 91) u109 109),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3739,(R Z6694 u46 46),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33098 ok33098)
