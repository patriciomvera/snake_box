import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s20044 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9298140896832749518900) (lf 90117) (lf 90117)) (node (lf 33538393350157) (lf 990896381961666586) (lf 33538393350157) (lf 33538393350157)) (lf 8855446076609906933904) (lf 3309873)) (node (node (lf 10403045515) (lf 131955220676686) (lf 10403045515) (lf 10403045515)) (node (lf 3825655861) (lf 108862791794726) (lf 3825655861) (lf 3825655861)) (lf 123710025212121) (lf 3342697)) (node (node (lf 10134634630) (lf 6936768482219049484300) (lf 10134634630) (lf 10134634630)) (node (lf 918844288368394372) (lf 114362497499206) (lf 918844288368394372) (lf 918844288368394372)) (lf 8389533805) (lf 1089590)) (node (node (lf 794657) (lf 7969714097152671875092) (lf 794657) (lf 794657)) (lf 112713566560397) (lf 1007707) (lf 1080966172666970156))) (node (node (node (lf 1335443) (lf 15301640246) (lf 1335443) (lf 1335443)) (node (lf 105015240155279) (lf 855785095008026656) (lf 105015240155279) (lf 105015240155279)) (lf 15101272217) (lf 3506491)) (node (node (lf 783705509597364358) (lf 131956025983066) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015911211163) (lf 118759067680816) (lf 105015911211163) (lf 105015911211163)) (lf 843875) (lf 3219847)) (node (node (lf 12416393365) (lf 120955675049996) (lf 12416393365) (lf 12416393365)) (node (lf 1646665) (lf 1044957174105440348) (lf 1646665) (lf 1646665)) (lf 7584211047) (lf 1135020364855738446)) (node (node (lf 99517145063587) (lf 999883789738131478) (lf 99517145063587) (lf 99517145063587)) (lf 114912858300615) (lf 210015244730478) (lf 835628))) (node (node (node (lf 1171591) (lf 123157785346106) (lf 1171591) (lf 1171591)) (node (lf 7583703085) (lf 8117504229121800667168) (lf 7583703085) (lf 7583703085)) (lf 122060489179290) (lf 3457357)) (node (node (lf 9731956877) (lf 16912466044) (lf 9731956877) (lf 9731956877)) (node (lf 68723570810925) (lf 12752224316) (lf 68723570810925) (lf 68723570810925)) (lf 13208364209916567371814) (lf 1105925)) (node (node (lf 14832378011) (lf 7231844330904412749838) (lf 14832378011) (lf 14832378011)) (lf 14564270277) (lf 13577312605488510992432) (lf 16912523388)) (node (node (lf 3288670247) (lf 96767089967126) (lf 3288670247) (lf 3288670247)) (lf 8781650092016033906830) (lf 3195149) (lf 123156980039726))) (node (node (node (lf 1253521) (lf 927853681880711244) (lf 1253521) (lf 1253521)) (node (lf 64325255864357) (lf 999902482375606308) (lf 64325255864357) (lf 64325255864357)) (lf 16980386013) (lf 3490139)) (node (node (lf 10403111059) (lf 78074720927756) (lf 10403111059) (lf 10403111059)) (node (lf 175925887434784) (lf 990906279982235728) (lf 175925887434784) (lf 175925887434784)) (lf 909421) (lf 810743599498428462)) (node (node (lf 846764701211852940) (lf 990896381156360206) (lf 846764701211852940) (lf 846764701211852940)) (lf 14698537163) (lf 958547) (lf 138547525812326)) (node (node (lf 12416589993) (lf 999913476552523798) (lf 12416589993) (lf 12416589993)) (lf 123709085573321) (lf 3359007) (lf 8043699249423435006004)))) (node (node (node (node (lf 286731) (lf 1080962875072053300) (lf 286731) (lf 286731)) (node (lf 90673421184014633310388236) (lf 8117504225823265783834) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 6107586579) (lf 3359031)) (node (node (lf 9887652990688889487364) (lf 1008919574685155406) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11511025036863824265240) (lf 855785096081768496) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 123710025179297) (lf 3539307)) (node (node (lf 5972893719) (lf 96766418878476) (lf 5972893719) (lf 5972893719)) (node (lf 1026932878649892996) (lf 120959567364166) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7315693645) (lf 12482723845)) (node (node (lf 2617548835) (lf 122058542579732) (lf 2617548835) (lf 2617548835)) (lf 121510062301325) (lf 68727329235005) (lf 13690830892))) (node (node (node (lf 106501) (lf 1032246) (lf 106501) (lf 106501)) (node (lf 105015105872015) (lf 855787294031314976) (lf 105015105872015) (lf 105015105872015)) (lf 12765696388745191374922) (lf 3408193)) (node (node (lf 927837190347636870) (lf 15033221216) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 103366643761306) (lf 127555160834096) (lf 103366643761306) (lf 103366643761306)) (lf 107598678076773038304280612) (lf 3441021)) (node (node (lf 14564139161) (lf 855766402102116366) (lf 14564139161) (lf 14564139161)) (lf 7047028807) (lf 8523735143) (lf 15033171973)) (node (node (lf 810740302977712260) (lf 7231844335302459260950) (lf 810740302977712260) (lf 810740302977712260)) (lf 114912858267791) (lf 3162371) (lf 138546787303468))) (node (node (node (lf 139271) (lf 138550948364346) (lf 139271) (lf 139271)) (node (lf 97318457376912) (lf 999917875270189088) (lf 97318457376912) (lf 97318457376912)) (lf 68725718605901) (lf 3244369)) (node (node (lf 10805715085) (lf 9298167939321234718810) (lf 10805715085) (lf 10805715085)) (node (lf 16980091061) (lf 114361826410556) (lf 16980091061) (lf 16980091061)) (lf 57731273498665) (lf 102263641554988)) (node (node (lf 12684845197) (lf 87970459942926) (lf 12684845197) (lf 12684845197)) (lf 15638143177) (lf 132507191877809) (lf 1032199)) (node (node (lf 3825541157) (lf 8117414151631694954518) (lf 3825541157) (lf 3825541157)) (lf 62127843434569) (lf 3326221) (lf 9298167915131978907694))) (node (node (node (lf 1646745) (lf 125358016593996) (lf 1646745) (lf 1646745)) (node (lf 93091568025196665124454420) (lf 8117540260117842952228) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 123160269373646) (lf 3375457)) (node (node (lf 1243022086067363844) (lf 82472767504396) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 4765294659) (lf 1044953873557291096) (lf 4765294659) (lf 4765294659)) (lf 909355) (lf 837768495797583924)) (node (node (lf 990895282450497676) (lf 108861181181966) (lf 990895282450497676) (lf 990895282450497676)) (lf 1679437) (lf 679987) (lf 918833285130780716)) (node (node (lf 3154485291) (lf 120956346138646) (lf 3154485291) (lf 3154485291)) (lf 132505178595473) (lf 3195173) (lf 8265069185507607035956)))) (node (node (node (node (lf 1204357) (lf 1008908577555300406) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 120956614574106) (lf 1433647) (lf 1433647)) (lf 1540279456911376406) (lf 3522871)) (node (node (lf 13758472331) (lf 15033172054) (lf 13758472331) (lf 13758472331)) (node (lf 1531963) (lf 855787295105056816) (lf 1531963) (lf 1531963)) (lf 123709890896033) (lf 3457393)) (node (node (lf 3825475609) (lf 103363488743436) (lf 3825475609) (lf 3825475609)) (node (lf 98531217785703672605851654) (lf 118761215164496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315497005) (lf 1135009369739460666)) (node (node (lf 93469629776035) (lf 108861583835156) (lf 93469629776035) (lf 93469629776035)) (lf 8707854109071898132676) (lf 14020088513050675216444) (lf 112158642372652))) (node (node (node (lf 1155205) (lf 8265060181606887161914) (lf 1155205) (lf 1155205)) (node (lf 8781505959233624260750) (lf 990896382364319776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 12765696388194831515674) (lf 3227973)) (node (node (lf 3288473615) (lf 131956697071716) (lf 3288473615) (lf 3288473615)) (node (lf 4094124077) (lf 103366441533496) (lf 4094124077) (lf 4094124077)) (lf 128108474179749) (lf 3359103)) (node (node (lf 14698111123) (lf 999881590177972238) (lf 14698111123) (lf 14698111123)) (lf 5973352521) (lf 8523735087) (lf 15301910628)) (node (node (lf 56628540203047) (lf 999887088273063958) (lf 56628540203047) (lf 56628540203047)) (lf 113813078204559) (lf 3383707) (lf 8456552492))) (node (node (node (lf 598033) (lf 8855446063959214129210) (lf 598033) (lf 598033)) (node (lf 1080961229026295952) (lf 120957017227296) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 123709890977997) (lf 3473751)) (node (node (lf 14027071633) (lf 1135030259722010720) (lf 14027071633) (lf 14027071633)) (node (lf 12819316910) (lf 8560280145480326545468) (lf 12819316910) (lf 12819316910)) (lf 13282128667113555558440) (lf 360455)) (node (node (lf 12684894357) (lf 8117360104038119899150) (lf 12684894357) (lf 12684894357)) (lf 6107537483) (lf 132506789224625) (lf 119855827959898)) (node (node (lf 7046897705) (lf 122058542596118) (lf 7046897705) (lf 7046897705)) (lf 53331750395921) (lf 3178773) (lf 102266661453876))) (node (node (node (lf 1812045835) (lf 13691240524) (lf 1812045835) (lf 1812045835)) (node (lf 103366442524820) (lf 6789194543922755797030) (lf 103366442524820) (lf 103366442524820)) (lf 14967062734) (lf 3375461)) (node (node (lf 1237015) (lf 6936696424625011425292) (lf 1237015) (lf 1237015)) (node (lf 111063963566275) (lf 1818814) (lf 111063963566275) (lf 111063963566275)) (lf 1958125) (lf 12080701492)) (node (node (lf 2214780943) (lf 118756785979406) (lf 2214780943) (lf 2214780943)) (lf 44535388872717) (lf 7852564533) (lf 102258474139692)) (node (node (lf 11745452195) (lf 7674566195271317061658) (lf 11745452195) (lf 11745452195)) (lf 123709085556881) (lf 3162407) (lf 123157382692916)))) (node (node (node (node (lf 1597575) (lf 13825065014) (lf 1597575) (lf 1597575)) (node (lf 105015240155307) (lf 7674638256163890004000) (lf 105015240155307) (lf 105015240155307)) (lf 1549287205854838808) (lf 3359035)) (node (node (lf 5301985295) (lf 1032278) (lf 5301985295) (lf 5301985295)) (node (lf 94905178115550791936065562) (lf 107763951239216) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1013431976714698912) (lf 3424627)) (node (node (lf 10805780631) (lf 107761535320076) (lf 10805780631) (lf 10805780631)) (node (lf 927851487757353094) (lf 127557308317776) (lf 927851487757353094) (lf 927851487757353094)) (lf 16980484325) (lf 981896878013235276)) (node (node (lf 88255274378863047984037892) (lf 855768601662275606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8707854109071898083468) (lf 16980476092) (lf 704556))) (node (node (node (lf 122887) (lf 8265069188806141919290) (lf 122887) (lf 122887)) (node (lf 3288719401) (lf 8117450185926272122912) (lf 3288719401) (lf 3288719401)) (lf 122060556427466) (lf 3211591)) (node (node (lf 5435957261) (lf 16912449638) (lf 5435957261) (lf 5435957261)) (node (lf 68723570860077) (lf 120958627840056) (lf 68723570860077) (lf 68723570860077)) (lf 127558718357668) (lf 3473791)) (node (node (lf 981886983751221386) (lf 7674539167076483022862) (lf 981886983751221386) (lf 981886983751221386)) (lf 14027399367) (lf 16040714415) (lf 16107044869)) (node (node (lf 92370185240710) (lf 8117315072439892623382) (lf 92370185240710) (lf 92370185240710)) (lf 8191291231262545068174) (lf 3260681) (lf 112161863598126))) (node (node (node (lf 1187975) (lf 9298185936127558189114) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 999895885305741348) (lf 3959873587) (lf 3959873587)) (lf 14832853197) (lf 3342681)) (node (node (lf 1812111379) (lf 1080989263351119972) (lf 1812111379) (lf 1812111379)) (node (lf 4094107681) (lf 990899682912469060) (lf 4094107681) (lf 4094107681)) (lf 15638241481) (lf 9060532268)) (node (node (lf 14832607393) (lf 855787292823355406) (lf 14832607393) (lf 14832607393)) (lf 13758980291) (lf 1085498367919390896) (lf 1135032458745249799)) (node (node (lf 15637749927) (lf 8117450180428713984022) (lf 15637749927) (lf 15637749927)) (lf 101553901350691461298454544) (lf 3293461) (lf 8855274923874838855732))) (node (node (node (lf 9597722763) (lf 1008918475173527628) (lf 9597722763) (lf 9597722763)) (node (lf 1396146674501828646) (lf 8560118003799113007142) (lf 1396146674501828646) (lf 1396146674501828646)) (lf 53332555735073) (lf 3424615)) (node (node (lf 5838921751) (lf 87970325725196) (lf 5838921751) (lf 5838921751)) (node (lf 11953940561512800755716) (lf 114362363281476) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1958059) (lf 98964502642695)) (node (node (lf 157231907782670) (lf 127552879132686) (lf 157231907782670) (lf 157231907782670)) (lf 100344827939107644646129676) (lf 15638143161) (lf 12482723884)) (node (node (lf 12550758539) (lf 8117360110635189665818) (lf 12550758539) (lf 12550758539)) (lf 8855446076609906966728) (lf 3522861) (lf 138550545711156))))) (node (node (node (node (node (lf 90119) (lf 8855446060660679245876) (lf 90119) (lf 90119)) (node (lf 33538124849165) (lf 122058542628890) (lf 33538124849165) (lf 33538124849165)) (lf 8855446076609772716176) (lf 3375413)) (node (node (lf 11476787339) (lf 138552290541646) (lf 11476787339) (lf 11476787339)) (node (lf 3825655849) (lf 114360350015526) (lf 3825655849) (lf 3825655849)) (lf 123710025212113) (lf 3359083)) (node (node (lf 1677910037) (lf 7674638245168773726220) (lf 1677910037) (lf 1677910037)) (node (lf 8412634141899923931268) (lf 8117540278809540624454) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7584194637) (lf 1105974)) (node (node (lf 15100813465) (lf 96766955749396) (lf 15100813465) (lf 15100813465)) (lf 130306155323589) (lf 1007675) (lf 1135009369000722476))) (node (node (node (lf 1597587) (lf 835638) (lf 1597587) (lf 1597587)) (node (lf 131404458762415) (lf 7969822190140798730272) (lf 131404458762415) (lf 131404458762415)) (lf 123159866572952) (lf 3522875)) (node (node (lf 927820697673220230) (lf 138553095848026) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 104466222637226) (lf 999920075367219248) (lf 104466222637226) (lf 104466222637226)) (lf 1876069) (lf 3375485)) (node (node (lf 14563877013) (lf 14899314700) (lf 14563877013) (lf 14563877013)) (node (lf 4899528773) (lf 14899970140) (lf 4899528773) (lf 4899528773)) (lf 8523751535) (lf 1106006)) (node (node (lf 125905424130211) (lf 84672461881366) (lf 125905424130211) (lf 125905424130211)) (lf 114912858300559) (lf 210015244730478) (lf 16107044908))) (node (node (node (lf 1237127) (lf 125356808634426) (lf 1237127) (lf 1237127)) (node (lf 91882494582086001678942224) (lf 999913477223612448) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1810525) (lf 3457359)) (node (node (lf 10805715087) (lf 1135030259721961558) (lf 10805715087) (lf 10805715087)) (node (lf 12685107381) (lf 107764756545596) (lf 12685107381) (lf 12685107381)) (lf 13208364209366475784230) (lf 95666571690028)) (node (node (lf 10403094669) (lf 7674566188674247294990) (lf 10403094669) (lf 10403094669)) (lf 15638012101) (lf 13577312605488510795824) (lf 16912539772)) (node (node (lf 3825541159) (lf 7969822184643240591382) (lf 3825541159) (lf 3825541159)) (lf 1712209) (lf 3244301) (lf 11677777966))) (node (node (node (lf 1384593) (lf 13690912844) (lf 1384593) (lf 1384593)) (node (lf 33538661720085) (lf 103365099356196) (lf 33538661720085) (lf 33538661720085)) (lf 16980353229) (lf 3539291)) (node (node (lf 84672462880915) (lf 7231799293808627335180) (lf 84672462880915) (lf 84672462880915)) (node (lf 175925887369248) (lf 122059750883408) (lf 175925887369248) (lf 175925887369248)) (lf 893003) (lf 837765197262700590)) (node (node (lf 990879889287708812) (lf 122058542530574) (lf 990879889287708812) (lf 990879889287708812)) (lf 13893197963) (lf 958515) (lf 1135039056553410672)) (node (node (lf 15637815465) (lf 114359276273686) (lf 15637815465) (lf 15637815465)) (lf 132505178595529) (lf 3490079) (lf 8265060178308352278580)))) (node (node (node (node (lf 548875) (lf 1135006070600597556) (lf 548875) (lf 548875)) (node (lf 90673421238059478307651596) (lf 114359544709146) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 48934106488855) (lf 3408183)) (node (node (lf 9887797105876965343236) (lf 8855464089352839921742) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12416622761) (lf 999900284157624368) (lf 12416622761) (lf 12416622761)) (lf 123710025113761) (lf 3285391)) (node (node (lf 2214797333) (lf 6936804511016068513804) (lf 2214797333) (lf 2214797333)) (node (lf 1630279) (lf 14899789894) (lf 1630279) (lf 1630279)) (lf 7315693613) (lf 12483338298)) (node (node (lf 11208532131) (lf 1044939577087557652) (lf 11208532131) (lf 11208532131)) (lf 130306155323533) (lf 68726792364093) (lf 981896874993221676))) (node (node (node (lf 172037) (lf 123153758814262) (lf 172037) (lf 172037)) (node (lf 131404458745999) (lf 8117414157129253093408) (lf 131404458745999) (lf 131404458745999)) (lf 12765696388745191374874) (lf 3473729)) (node (node (lf 1187857) (lf 131956428636256) (lf 1187857) (lf 1187857)) (node (lf 104466155389082) (lf 855787295641927736) (lf 104466155389082) (lf 104466155389082)) (lf 107598382910851810972958756) (lf 3473789)) (node (node (lf 1269787) (lf 7231799294908138962958) (lf 1269787) (lf 1269787)) (lf 5436416069) (lf 7449927759) (lf 15033171975)) (node (node (lf 1026913085091496068) (lf 7674566193072293806102) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 122609573945487) (lf 3416479) (lf 1080987063388209196))) (node (node (node (lf 335879) (lf 12483280954) (lf 335879) (lf 335879)) (node (lf 131953275027624) (lf 118757993938976) (lf 131953275027624) (lf 131953275027624)) (lf 68725987057741) (lf 3260753)) (node (node (lf 11879456909) (lf 1135026961321525338) (lf 11879456909) (lf 11879456909)) (node (lf 138551150198964) (lf 8117540273311982485564) (lf 138551150198964) (lf 138551150198964)) (lf 62129454243913) (lf 113258757996588)) (node (node (lf 14832328845) (lf 90169483231246) (lf 14832328845) (lf 14832328845)) (lf 8560262142083443769540) (lf 132507057856721) (lf 1106046)) (node (node (lf 7046766629) (lf 999902481436082198) (lf 7046766629) (lf 7046766629)) (lf 62128917192783) (lf 3162383) (lf 9298239972726016966702))) (node (node (node (lf 1646761) (lf 13691043916) (lf 1646761) (lf 1646761)) (node (lf 101716973625493) (lf 999920074561912868) (lf 101716973625493) (lf 101716973625493)) (lf 15034212570) (lf 3408225)) (node (node (lf 12147925139) (lf 8117261023746805940236) (lf 12147925139) (lf 12147925139)) (node (lf 13356277955) (lf 14497071192) (lf 13356277955) (lf 13356277955)) (lf 811051) (lf 918833285130780679)) (node (node (lf 990895282853150860) (lf 8117504219226196017166) (lf 990895282853150860) (lf 990895282853150860)) (lf 44535388921869) (lf 13651140117477859147826) (lf 12080021548)) (node (node (lf 3959791659) (lf 14899396630) (lf 3959791659) (lf 3959791659)) (lf 123709085556937) (lf 3227941) (lf 8855364995867386429492)))) (node (node (node (node (lf 1138823) (lf 1080966172666970166) (lf 1138823) (lf 1138823)) (node (lf 11142328842871013457958) (lf 14899429402) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 1540278906820018198) (lf 3277113)) (node (node (lf 13758505101) (lf 15301640278) (lf 13758505101) (lf 13758505101)) (node (lf 11585104750433446281258) (lf 999902483180912688) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 123709622460577) (lf 3482023)) (node (node (lf 5972959257) (lf 990896381022142476) (lf 5972959257) (lf 5972959257)) (node (lf 98531217821732469624815622) (lf 999920077514702928) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175177957) (lf 13690830853)) (node (node (lf 1351717) (lf 8117540251321749930004) (lf 1351717) (lf 1351717)) (lf 8117504253868195217548) (lf 14020088513050138345532) (lf 13825065004))) (node (node (node (lf 1220741) (lf 8855355991966666555450) (lf 1220741) (lf 1220741)) (node (lf 1450033) (lf 122058542678048) (lf 1450033) (lf 1450033)) (lf 122610379350219) (lf 3260741)) (node (node (lf 5435957263) (lf 138553766936676) (lf 5435957263) (lf 5435957263)) (node (lf 8389107771) (lf 1044939579503476792) (lf 8389107771) (lf 8389107771)) (lf 130307497435301) (lf 3383707)) (node (node (lf 12550627467) (lf 82472901722126) (lf 12550627467) (lf 12550627467)) (lf 7047094345) (lf 7449731119) (lf 15301927012)) (node (node (lf 88858040197222780681601030) (lf 87970996813846) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 122609439694991) (lf 3178761) (lf 1135039055815114796))) (node (node (node (lf 335897) (lf 9298167921729048674362) (lf 335897) (lf 335897)) (node (lf 131953274978448) (lf 14899478560) (lf 131953274978448) (lf 131953274978448)) (lf 139103322218715) (lf 3211609)) (node (node (lf 14027202705) (lf 9298240000213807661152) (lf 14027202705) (lf 14027202705)) (node (lf 1564846) (lf 120958896275516) (lf 1564846) (lf 1564846)) (lf 13282160193960214593576) (lf 1105964)) (node (node (lf 14832378005) (lf 999895883829346318) (lf 14832378005) (lf 14832378005)) (lf 6107553867) (lf 1085498367919587536) (lf 1080983766396960858)) (node (node (lf 11342766245) (lf 1044939577221775382) (lf 11342766245) (lf 11342766245)) (lf 62128917192721) (lf 3195157) (lf 8043618184630142189620))) (node (node (node (lf 2885787659) (lf 8265123241897275113548) (lf 2885787659) (lf 2885787659)) (node (lf 101167217803412) (lf 8117360117232259432486) (lf 101167217803412) (lf 101167217803412)) (lf 1843297) (lf 3391845)) (node (node (lf 3691192343) (lf 7231844329804901122060) (lf 3691192343) (lf 3691192343)) (node (lf 1613893) (lf 15570813032) (lf 1613893) (lf 1613893)) (lf 1941707) (lf 1026919677798285319)) (node (node (lf 1812127759) (lf 999920073085517838) (lf 1812127759) (lf 1812127759)) (lf 51132727140365) (lf 1908953) (lf 442412)) (node (node (lf 12550791339) (lf 8117288053041151606810) (lf 12550791339) (lf 12550791339)) (lf 132505178579089) (lf 3375405) (lf 125356405981236)))) (node (node (node (node (lf 1204363) (lf 704566) (lf 1204363) (lf 1204363)) (node (lf 97318524510351) (lf 8117360113933724549152) (lf 97318524510351) (lf 97318524510351)) (lf 12691792317210438467608) (lf 3391803)) (node (node (lf 81605370723237347941498886) (lf 123159932829786) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11585104749883086422042) (lf 8117459201921619902512) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1013431976446263456) (lf 3252619)) (node (node (lf 12416393367) (lf 999913475881435148) (lf 12416393367) (lf 12416393367)) (node (lf 109964519030918) (lf 999920078051573848) (lf 109964519030918) (lf 109964519030918)) (lf 15906676941) (lf 1008918475777507404)) (node (node (lf 88255274414891845003001860) (lf 7231817313704694988822) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1695823) (lf 16980345020) (lf 14630469676))) (node (node (node (lf 188423) (lf 8855364999165921312826) (lf 188423) (lf 188423)) (node (lf 7583703087) (lf 107762877497376) (lf 7583703087) (lf 7583703087)) (lf 122060556427418) (lf 3227975)) (node (node (lf 3288604689) (lf 1032294) (lf 3288604689) (lf 3288604689)) (node (lf 4094074925) (lf 14899675192) (lf 4094074925) (lf 4094074925)) (lf 129757741613220) (lf 3506559)) (node (node (lf 10805797013) (lf 8117261024846317568014) (lf 10805797013) (lf 10805797013)) (lf 14564270279) (lf 1974385) (lf 16107217008)) (node (node (lf 95668787273862) (lf 855780696290361366) (lf 95668787273862) (lf 95668787273862)) (lf 8781587041621250719886) (lf 3293449) (lf 113261375242286))) (node (node (node (lf 1253511) (lf 1026922978078392378) (lf 1253511) (lf 1253511)) (node (lf 1482805) (lf 96768029491236) (lf 1482805) (lf 1482805)) (lf 16980353243) (lf 3359067)) (node (node (lf 1812127763) (lf 11811971120) (lf 1812127763) (lf 1812127763)) (node (lf 4094042145) (lf 13154893892) (lf 4094042145) (lf 4094042145)) (lf 15638241449) (lf 131950455947308)) (node (node (lf 12684796045) (lf 8117414147233648443406) (lf 12684796045) (lf 12684796045)) (lf 14698520779) (lf 1085498367650955440) (lf 1135032459483644004)) (node (node (lf 11879653541) (lf 8117459187627968741398) (lf 11879653541) (lf 11879653541)) (lf 101553901350691461164236816) (lf 3326229) (lf 837768495193604148))) (node (node (node (lf 10403029131) (lf 1080976069211586636) (lf 10403029131) (lf 10403029131)) (node (lf 1396146674501828630) (lf 101166210285606) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 53332287299617) (lf 3457383)) (node (node (lf 84023517546404981246148614) (lf 999889286625263628) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 125907571876035) (lf 999920076709396548) (lf 125907571876035) (lf 125907571876035)) (lf 1663147) (lf 112159246352438)) (node (node (lf 1318945) (lf 5903633724897170210836) (lf 1318945) (lf 1318945)) (lf 114912724082885) (lf 15571026104) (lf 102260353220652)) (node (node (lf 33538124898317) (lf 999895884634652698) (lf 33538124898317) (lf 33538124898317)) (lf 8265082710607389065360) (lf 3408175) (lf 12080627764))))) (node (node (node (node (node (lf 548871) (lf 9298167918430513791028) (lf 548871) (lf 548871)) (node (lf 90671650296583557193433100) (lf 12751945754) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 6107619411) (lf 3424565)) (node (node (lf 13624270987) (lf 13825458254) (lf 13624270987) (lf 13624270987)) (node (lf 3825655833) (lf 120957419880486) (lf 3825655833) (lf 3825655833)) (lf 123710025212065) (lf 3391851)) (node (node (lf 2214797335) (lf 8117360102938608271372) (lf 2214797335) (lf 2214797335)) (node (lf 1026930679425286276) (lf 118760544075846) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7584194605) (lf 123154362794038)) (node (node (lf 15100813457) (lf 101165002326036) (lf 15100813457) (lf 15100813457)) (lf 114912724033677) (lf 2072701) (lf 102263037575212))) (node (node (node (lf 1597603) (lf 16107044918) (lf 1597603) (lf 1597603)) (node (lf 131403519221903) (lf 999900283083882528) (lf 131403519221903) (lf 131403519221903)) (lf 1794139) (lf 3350935)) (node (node (lf 7600842263877932630150) (lf 14630764634) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 104466222637210) (lf 120958090969136) (lf 104466222637210) (lf 104466222637210)) (lf 57731139018789) (lf 3391869)) (node (node (lf 12416458905) (lf 81373390077966) (lf 12416458905) (lf 12416458905)) (node (lf 5436416071) (lf 127558113624156) (lf 5436416071) (lf 5436416071)) (lf 7584211023) (lf 14630469637)) (node (node (lf 125906229436579) (lf 6789122477532624715798) (lf 125906229436579) (lf 125906229436579)) (lf 122609573945543) (lf 25636626554) (lf 16912449580))) (node (node (node (lf 1368199) (lf 12483084346) (lf 1368199) (lf 1368199)) (node (lf 132503030849705) (lf 114359947362336) (lf 132503030849705) (lf 132503030849705)) (lf 53332555817037) (lf 3539279)) (node (node (lf 11879456911) (lf 123153758814294) (lf 11879456911) (lf 11879456911)) (node (lf 139100906021045) (lf 108864268189756) (lf 139100906021045) (lf 139100906021045)) (lf 1908841) (lf 98965106622508)) (node (node (lf 12684845205) (lf 8117288046444081840142) (lf 12684845205) (lf 12684845205)) (lf 14564335817) (lf 132507192074449) (lf 1032197)) (node (node (lf 7046766631) (lf 101165136543766) (lf 7046766631) (lf 7046766631)) (lf 53331750412365) (lf 3260685) (lf 138550143057966))) (node (node (node (lf 1646737) (lf 119860458373196) (lf 1646737) (lf 1646737)) (node (lf 93091568025198314593337380) (lf 12752027684) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1135030266232520908) (lf 3342685)) (node (node (lf 1243006692703223812) (lf 7674521151578461880332) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 175925618933792) (lf 13960200272) (lf 175925618933792) (lf 175925618933792)) (lf 892971) (lf 11678048302)) (node (node (lf 990895282853200020) (lf 12751847438) (lf 990895282853200020) (lf 990895282853200020)) (lf 14698504387) (lf 811091) (lf 1135002771930857516)) (node (node (lf 15637881001) (lf 999920073622388758) (lf 15637881001) (lf 15637881001)) (lf 132506252353743) (lf 3522847) (lf 8855355988668131672116)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12482723894) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238057828838834188) (lf 999920073890824218) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1540279456911474758) (lf 3424567)) (node (node (lf 9887797121270128132100) (lf 1080977168723214414) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12416622745) (lf 8560118009296671146032) (lf 12416622745) (lf 12416622745)) (lf 123709890961617) (lf 3375473)) (node (node (lf 3825410069) (lf 8117414146134136815628) (lf 3825410069) (lf 3825410069)) (node (lf 56630687948871) (lf 127556637229126) (lf 56630687948871) (lf 56630687948871)) (lf 8389501005) (lf 12482723847)) (node (node (lf 11476967587) (lf 12751896596) (lf 11476967587) (lf 11476967587)) (lf 130306960629957) (lf 14020088513050675347548) (lf 1008918473160097836))) (node (node (node (lf 303109) (lf 7600977394952135344186) (lf 303109) (lf 303109)) (node (lf 8781505959783715651750) (lf 999902482107170848) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12765696388745191309338) (lf 3522881)) (node (node (lf 1140973581) (lf 138553498501216) (lf 1140973581) (lf 1140973581)) (node (lf 1548349) (lf 999902483717783608) (lf 1548349) (lf 1548349)) (lf 107598678076771388835266596) (lf 3506557)) (node (node (lf 6107389979) (lf 7674521152677973508110) (lf 6107389979) (lf 6107389979)) (lf 5973286981) (lf 7449927727) (lf 15033491552)) (node (node (lf 8412526037914533249156) (lf 7969714098252183502870) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 131405666967695) (lf 3514795) (lf 1135030259721961516))) (node (node (node (lf 335877) (lf 8855419042361449857082) (lf 335877) (lf 335877)) (node (lf 1080961229026295952) (lf 999920074293477408) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1567305453124927564) (lf 3342673)) (node (node (lf 14026940557) (lf 9298185957018279116896) (lf 14026940557) (lf 14026940557)) (node (lf 12819316910) (lf 118759872987196) (lf 12819316910) (lf 12819316910)) (lf 62129454227497) (lf 360453)) (node (node (lf 14832607387) (lf 91268994875406) (lf 14832607387) (lf 14832607387)) (lf 1663051) (lf 132507057856689) (lf 138546787303431)) (node (node (lf 3825606697) (lf 103364159832086) (lf 3825606697) (lf 3825606697)) (lf 53331750412305) (lf 3211535) (lf 1135006070465806388))) (node (node (node (lf 7379454317793767374980) (lf 131955086458956) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 846777897163456660) (lf 120957285662756) (lf 846777897163456660) (lf 846777897163456660)) (lf 123160269373646) (lf 3490145)) (node (node (lf 12147957909) (lf 6493974566855176880140) (lf 12147957909) (lf 12147957909)) (node (lf 13624713411) (lf 122060556189788) (lf 13624713411) (lf 13624713411)) (lf 614443) (lf 12080021509)) (node (node (lf 2214813719) (lf 999913476015652878) (lf 2214813719) (lf 2214813719)) (lf 51132458688525) (lf 8389566565) (lf 1008905279020367916)) (node (node (lf 3020251147) (lf 855771900465643546) (lf 3020251147) (lf 3020251147)) (lf 132505178579145) (lf 3260709) (lf 12080300084)))) (node (node (node (node (lf 1204359) (lf 13690830902) (lf 1204359) (lf 1204359)) (node (lf 11142328842871013457934) (lf 90170691190816) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 1777753) (lf 3309881)) (node (node (lf 918813498284261508) (lf 16107044950) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11585104750433446281242) (lf 103365904662576) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 1013431976714764496) (lf 3539313)) (node (node (lf 5973155865) (lf 12751831052) (lf 5973155865) (lf 5973155865)) (node (lf 113812943986883) (lf 120960238452816) (lf 113812943986883) (lf 113812943986883)) (lf 16980517101) (lf 13690830855)) (node (node (lf 55528894341157) (lf 120956211920916) (lf 55528894341157) (lf 55528894341157)) (lf 8707800064226900869260) (lf 114852565098911132447113276) (lf 1008919572671741996))) (node (node (node (lf 1351813) (lf 918836587021303866) (lf 1351813) (lf 1351813)) (node (lf 3288719405) (lf 12751994912) (lf 3288719405) (lf 3288719405)) (lf 122610379350171) (lf 3342661)) (node (node (lf 2214731789) (lf 15301853284) (lf 2214731789) (lf 2214731789)) (node (lf 33539064504365) (lf 12752191544) (lf 33539064504365) (lf 33539064504365)) (lf 129757943210180) (lf 3408255)) (node (node (lf 14698111115) (lf 855768601125404686) (lf 14698111115) (lf 14698111115)) (lf 7047159881) (lf 16175194319) (lf 835589)) (node (node (lf 783718705347707014) (lf 8117306065240637866006) (lf 783718705347707014) (lf 783718705347707014)) (lf 122609439662223) (lf 3211529) (lf 131949851967532))) (node (node (node (lf 598057) (lf 1008908579568877626) (lf 598057) (lf 598057)) (node (lf 3691421747) (lf 8560036937906308562980) (lf 3691421747) (lf 3691421747)) (lf 15101305051) (lf 3227993)) (node (node (lf 1204243) (lf 1080987064327864416) (lf 1204243) (lf 1204243)) (node (lf 12819316910) (lf 14899707964) (lf 12819316910) (lf 12819316910)) (lf 16175145189) (lf 119852807585797)) (node (node (lf 12684894349) (lf 96766553096206) (lf 12684894349) (lf 12684894349)) (lf 6107521035) (lf 1085498367919587504) (lf 1135026961925505114)) (node (node (lf 11879653543) (lf 12751912982) (lf 11879653543) (lf 11879653543)) (lf 101553310987325458780586000) (lf 3227925) (lf 8264979113515059462196))) (node (node (node (lf 5033271307) (lf 8412724216084984234060) (lf 5033271307) (lf 5033271307)) (node (lf 103366241058964) (lf 8560081975002093977638) (lf 103366241058964) (lf 103366241058964)) (lf 53332555800657) (lf 3424613)) (node (node (lf 5838675991) (lf 7674566187574735667212) (lf 5838675991) (lf 5838675991)) (node (lf 11953832472922519257092) (lf 8117459212916736180292) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1941675) (lf 1135006071204577332)) (node (node (lf 157232310468630) (lf 120955809267726) (lf 157232310468630) (lf 157232310468630)) (lf 51132458639373) (lf 1908921) (lf 138546787041324)) (node (node (lf 11745452171) (lf 999887088541499418) (lf 11745452171) (lf 11745452171)) (lf 132506252353737) (lf 3440941) (lf 12080431156)))) (node (node (node (node (lf 1335435) (lf 14630469686) (lf 1335435) (lf 1335435)) (node (lf 105015240155303) (lf 999895885037305888) (lf 105015240155303) (lf 105015240155303)) (lf 1549291054346862616) (lf 3440955)) (node (node (lf 113811198713999) (lf 125358956118106) (lf 113811198713999) (lf 113811198713999)) (node (lf 105016045559979) (lf 108863462883376) (lf 105016045559979) (lf 105016045559979)) (lf 1013430876934635680) (lf 3449251)) (node (node (lf 14563877015) (lf 114358605185036) (lf 14563877015) (lf 14563877015)) (node (lf 113263121064070) (lf 120960775323736) (lf 113263121064070) (lf 113263121064070)) (lf 16980484301) (lf 1135019265344110668)) (node (node (lf 88255274414894044026257412) (lf 7674539171474529533974) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 44535523106831) (lf 139104060407996) (lf 15033172012))) (node (node (node (lf 319495) (lf 12482953274) (lf 319495) (lf 319495)) (node (lf 3288703017) (lf 999907979665391648) (lf 3288703017) (lf 3288703017)) (lf 999920078253801626) (lf 3260743)) (node (node (lf 5436088337) (lf 138554572243056) (lf 5436088337) (lf 5436088337)) (node (lf 8389107765) (lf 122058542907452) (lf 8389107765) (lf 8389107765)) (lf 57731273252903) (lf 3539327)) (node (node (lf 10805797005) (lf 84671925010446) (lf 10805797005) (lf 10805797005)) (lf 15638012103) (lf 62129454063665) (lf 16107233392)) (node (node (lf 1384489) (lf 8117360108436166410262) (lf 1384489) (lf 1384489)) (lf 8781650092566125297806) (lf 3326217) (lf 11677646894))) (node (node (node (lf 1384583) (lf 1135009369135480890) (lf 1384583) (lf 1384583)) (node (lf 33538930286613) (lf 855785095276462116) (lf 33538930286613) (lf 33538930286613)) (lf 139103322218701) (lf 3391835)) (node (node (lf 10134659219) (lf 11812167728) (lf 10134659219) (lf 10134659219)) (node (lf 3825606689) (lf 1044943977952641094) (lf 3825606689) (lf 3825606689)) (lf 16175145161) (lf 138547525812268)) (node (node (lf 14832607381) (lf 999902480899211278) (lf 14832607381) (lf 14832607381)) (lf 13758980235) (lf 1085497268139327664) (lf 125352782102533)) (node (node (lf 12416524453) (lf 108861718052886) (lf 12416524453) (lf 12416524453)) (lf 123709085573325) (lf 3162391) (lf 7600977391653600460852))) (node (node (node (lf 11476770955) (lf 119860592590926) (lf 11476770955) (lf 11476770955)) (node (lf 1396146124410372118) (lf 103365233573926) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 1585320401323098144) (lf 3260777)) (node (node (lf 83573018345606) (lf 90169349013516) (lf 83573018345606) (lf 83573018345606)) (node (lf 125907840311491) (lf 120959433146436) (lf 125907840311491) (lf 125907840311491)) (lf 130857723052202) (lf 113258757996598)) (node (node (lf 270361) (lf 7969669061156398088212) (lf 270361) (lf 270361)) (lf 121510062301387) (lf 1024123) (lf 981886979388424236)) (node (node (lf 33538393350181) (lf 96767358402586) (lf 33538393350181) (lf 33538393350181)) (lf 8855378520966094717072) (lf 3457327) (lf 1026919677798563892))))) (node (node (node (node (node (lf 155659) (lf 9298185932829023305780) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651620) (lf 8117450182627737239578) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6107586627) (lf 3473717)) (node (node (lf 1155085) (lf 9298167932724164952142) (lf 1155085) (lf 1155085)) (node (lf 3825639465) (lf 14899527718) (lf 3825639465) (lf 3825639465)) (lf 123710025179345) (lf 3457387)) (node (node (lf 3825410071) (lf 999895883695128588) (lf 3825410071) (lf 3825410071)) (node (lf 1026932878448541828) (lf 999920076843614278) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8389501029) (lf 131950455947318)) (node (node (lf 123156108083344) (lf 103364025614356) (lf 123156108083344) (lf 123156108083344)) (lf 130306960662733) (lf 68727329366109) (lf 927853678659469356))) (node (node (node (lf 7158066364012550996100) (lf 16912449590) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015105904783) (lf 101165807632416) (lf 105015105904783) (lf 105015105904783)) (lf 51133398212635) (lf 3375425)) (node (node (lf 927837190414786694) (lf 125359358771296) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 855787295844155546) (lf 14899609648) (lf 855787295844155546) (lf 855787295844155546)) (lf 107598678076773038304280644) (lf 3416479)) (node (node (lf 14563942553) (lf 5903633721598635327502) (lf 14563942553) (lf 14563942553)) (node (lf 5973286983) (lf 15571075176) (lf 5973286983) (lf 5973286983)) (lf 7584210991) (lf 14630838362)) (node (node (lf 125906229469349) (lf 855771900197208086) (lf 125906229469349) (lf 125906229469349)) (lf 131405666967751) (lf 210015244730478) (lf 1032236))) (node (node (node (lf 1630343) (lf 131953878499386) (lf 1630343) (lf 1630343)) (node (lf 132503030849681) (lf 8117540257918819696672) (lf 132503030849681) (lf 132503030849681)) (lf 68725987057755) (lf 3211601)) (node (node (lf 14026940559) (lf 131949851967574) (lf 14026940559) (lf 14026940559)) (node (lf 16980091067) (lf 8117504244514963456060) (lf 16980091067) (lf 16980091067)) (lf 62129454243941) (lf 102258474057733)) (node (node (lf 14832328853) (lf 999887087736193038) (lf 14832328853) (lf 14832328853)) (lf 15638077641) (lf 132507192074417) (lf 1089662)) (node (node (lf 3288670245) (lf 855787293360226326) (lf 3288670245) (lf 3288670245)) (lf 62127843434573) (lf 3293453) (lf 11677974574))) (node (node (node (lf 1384601) (lf 123158993305676) (lf 1384601) (lf 1384601)) (node (lf 93091568025198314593337364) (lf 8117459195324550135844) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 123710025195727) (lf 3318163)) (node (node (lf 10182836929063844724740) (lf 8117243009348296425484) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1597507) (lf 122060287754328) (lf 1597507) (lf 1597507)) (lf 909387) (lf 1135002772669693998)) (node (node (lf 990895282853200012) (lf 107761669537806) (lf 990895282853200012) (lf 990895282853200012)) (lf 14698504331) (lf 811059) (lf 837768490630152236)) (node (node (lf 1400875) (lf 8560280124589605617686) (lf 1400875) (lf 1400875)) (lf 123709085573265) (lf 3178789) (lf 113261777895476)))) (node (node (node (node (lf 1138821) (lf 102260353220662) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307602444) (lf 8560280126788628873242) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1540279456911474710) (lf 3473719)) (node (node (lf 9887797121270329483268) (lf 14630469718) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101716906541208) (lf 101166881374256) (lf 101716906541208) (lf 101716906541208)) (lf 123709890961569) (lf 3408241)) (node (node (lf 5972893717) (lf 999902480764993548) (lf 5972893717) (lf 5972893717)) (node (lf 98530627489893313900199942) (lf 999917878491414608) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8389500973) (lf 12483354682)) (node (node (lf 11476983971) (lf 8117459186528457113620) (lf 11476983971) (lf 11476983971)) (lf 130305886822541) (lf 14020088513050675347516) (lf 1080976068271767596))) (node (node (node (lf 565253) (lf 112162668904506) (lf 565253) (lf 565253)) (node (lf 8781442908838841073806) (lf 103364830920736) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 104576584816600607743361050) (lf 3547567)) (node (node (lf 2214731791) (lf 15033417824) (lf 2214731791) (lf 2214731791)) (node (lf 4094124085) (lf 8560136028093227171896) (lf 4094124085) (lf 4094124085)) (lf 130307766132933) (lf 3539325)) (node (node (lf 12550627475) (lf 8117243010447808053262) (lf 12550627475) (lf 12550627475)) (lf 7047028805) (lf 8523735119) (lf 15301640197)) (node (node (lf 1026919682362613892) (lf 8117288050842128351254) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 122609439695047) (lf 3547567) (lf 123153758814252))) (node (node (node (lf 335889) (lf 8412724206189379584058) (lf 335889) (lf 335889)) (node (lf 131953275027600) (lf 8560280130087163756576) (lf 131953275027600) (lf 131953275027600)) (lf 1567320846489067596) (lf 3424599)) (node (node (lf 11879587985) (lf 1026943868799320160) (lf 11879587985) (lf 11879587985)) (node (lf 1564858) (lf 999920076172525628) (lf 1564858) (lf 1564858)) (lf 108807456308923179341512744) (lf 1089580)) (node (node (lf 10805747853) (lf 855780695753490446) (lf 10805747853) (lf 10805747853)) (lf 5302231115) (lf 132507057660081) (lf 1008926172358901850)) (node (node (lf 7046832169) (lf 990896381693231126) (lf 7046832169) (lf 7046832169)) (lf 62128917192781) (lf 3244303) (lf 7527109350565335220276))) (node (node (node (lf 1006739467) (lf 138552156323916) (lf 1006739467) (lf 1006739467)) (node (lf 103366442524836) (lf 14899511332) (lf 103366442524836) (lf 103366442524836)) (lf 15034212558) (lf 3514795)) (node (node (lf 810731505810817156) (lf 6789122472035066576908) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 13624729795) (lf 14765506652) (lf 13624729795) (lf 13624729795)) (lf 109412288176133264657432618) (lf 12080685108)) (node (node (lf 2214813711) (lf 114358739402766) (lf 2214813711) (lf 2214813711)) (lf 51132727140421) (lf 8389566517) (lf 1135006070465789996)) (node (node (lf 3959808043) (lf 7231844337501482516506) (lf 3959808043) (lf 3959808043)) (lf 132506252353741) (lf 3309861) (lf 119858847760436)))) (node (node (node (node (lf 1335431) (lf 1008918473160097846) (lf 1335431) (lf 1335431)) (node (lf 11142328842320922066958) (lf 855780696961450016) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 12691792317210438467608) (lf 3326265)) (node (node (lf 1171471) (lf 16912449622) (lf 1171471) (lf 1171471)) (node (lf 11585104750433446215706) (lf 12752126000) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 1013431976714764448) (lf 3391859)) (node (node (lf 10268893333) (lf 999906878811570188) (lf 10268893333) (lf 10268893333)) (node (lf 927851487757353094) (lf 14899871824) (lf 927851487757353094) (lf 927851487757353094)) (lf 16175177933) (lf 13691314252)) (node (node (lf 88253503491431971867082756) (lf 14899380244) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8707854109071898132620) (lf 16980476124) (lf 1080977167783411756))) (node (node (node (lf 1613957) (lf 113262180548666) (lf 1613957) (lf 1613957)) (node (lf 62125695688749) (lf 7674728328156437577760) (lf 62125695688749) (lf 62125695688749)) (lf 122610245001371) (lf 3162439)) (node (node (lf 3288473613) (lf 16107044966) (lf 3288473613) (lf 3288473613)) (node (lf 68723570860085) (lf 999920075904090168) (lf 68723570860085) (lf 68723570860085)) (lf 129757943210148) (lf 3441023)) (node (node (lf 14698373275) (lf 7231817309306648477710) (lf 14698373275) (lf 14698373275)) (lf 13490512069) (lf 16175194287) (lf 1106022)) (node (node (lf 783718705347707014) (lf 7305658333195195957270) (lf 783718705347707014) (lf 783718705347707014)) (lf 8781650092566125297862) (lf 3227913) (lf 138546921832492))) (node (node (node (lf 79791760605869320014184452) (lf 8855464078357723643962) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959857203) (lf 8117360116132747804708) (lf 3959857203) (lf 3959857203)) (lf 139103053766861) (lf 3277145)) (node (node (lf 1543675923) (lf 1135030259856408672) (lf 1543675923) (lf 1543675923)) (node (lf 4094107697) (lf 127555966140476) (lf 4094107697) (lf 4094107697)) (lf 132506789388489) (lf 119855827861548)) (node (node (lf 14832377997) (lf 101164599672846) (lf 14832377997) (lf 14832377997)) (lf 13893214411) (lf 8892402629997261095088) (lf 1135030260460388448)) (node (node (lf 12416524455) (lf 7674728322658879438870) (lf 12416524455) (lf 12416524455)) (lf 101553901283135817486237712) (lf 3277077) (lf 8412553066105004310580))) (node (node (node (lf 1812062219) (lf 1008918473562914892) (lf 1812062219) (lf 1812062219)) (node (lf 31339772698647) (lf 96768163708966) (lf 31339772698647) (lf 31339772698647)) (lf 53332555800609) (lf 3457381)) (node (node (lf 3691175955) (lf 8117288045344570212364) (lf 3691175955) (lf 3691175955)) (node (lf 11953940559313576148996) (lf 999913479639531588) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1958091) (lf 98964502642693)) (node (node (lf 157232310468622) (lf 14899331086) (lf 157232310468622) (lf 157232310468622)) (lf 100344827939109294114947140) (lf 1777849) (lf 927843783054671916)) (node (node (lf 12550758563) (lf 87971265249306) (lf 12550758563) (lf 12550758563)) (lf 132506252353681) (lf 3457325) (lf 131953475846196)))) (node (node (node (node (lf 1597579) (lf 15033172022) (lf 1597579) (lf 1597579)) (node (lf 97318524477583) (lf 96767761055776) (lf 97318524477583) (lf 97318524477583)) (lf 15101272265) (lf 3473723)) (node (node (lf 113811198697611) (lf 14630568026) (lf 113811198697611) (lf 113811198697611)) (node (lf 105016045559963) (lf 114361021104176) (lf 105016045559963) (lf 105016045559963)) (lf 827491) (lf 3187075)) (node (node (lf 10805780629) (lf 999920072951300108) (lf 10805780629) (lf 10805780629)) (node (lf 113263053914246) (lf 14899937368) (lf 113263053914246) (lf 113263053914246)) (lf 1957999) (lf 13825531982)) (node (node (lf 88255274414894044227608580) (lf 8117261029244364079126) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 12322920481182758551622) (lf 139104060407996) (lf 15301640236))) (node (node (node (lf 581639) (lf 119859250413626) (lf 581639) (lf 581639)) (node (lf 3288702993) (lf 108862389141536) (lf 3288702993) (lf 3288702993)) (lf 120960977551514) (lf 3342663)) (node (node (lf 5436219409) (lf 16107159664) (lf 5436219409) (lf 5436219409)) (node (lf 8389107757) (lf 1044939579771912252) (lf 8389107757) (lf 8389107757)) (lf 13208364209916567371846) (lf 9060139013)) (node (node (lf 12684894363) (lf 855771899660337166) (lf 12684894363) (lf 12684894363)) (lf 14027399365) (lf 13577312605488510992464) (lf 16912449541)) (node (node (lf 2751782949) (lf 999895884366217238) (lf 2751782949) (lf 2751782949)) (lf 8781650092566125265038) (lf 3178765) (lf 119858445107246))) (node (node (node (lf 1646727) (lf 113263388508236) (lf 1646727) (lf 1646727)) (node (lf 31339638464533) (lf 8117414159328276348964) (lf 31339638464533) (lf 31339638464533)) (lf 15101305037) (lf 3473755)) (node (node (lf 10403094675) (lf 12617277500) (lf 10403094675) (lf 10403094675)) (node (lf 175925887434800) (lf 13289111622) (lf 175925887434800) (lf 175925887434800)) (lf 16175145129) (lf 9060728876)) (node (node (lf 14832607373) (lf 103363622961166) (lf 14832607373) (lf 14832607373)) (lf 13893198019) (lf 958563) (lf 131950455947366)) (node (node (lf 15637749925) (lf 8117504223624242528278) (lf 15637749925) (lf 15637749925)) (lf 132505178595533) (lf 3211543) (lf 112162266251316))) (node (node (node (lf 13624254603) (lf 13825261646) (lf 13624254603) (lf 13624254603)) (node (lf 1515577) (lf 12752044070) (lf 1515577) (lf 1515577)) (lf 1585320401323032608) (lf 3309929)) (node (node (lf 10201784454) (lf 6789194529629104635916) (lf 10201784454) (lf 10201784454)) (node (lf 125907840344261) (lf 8117504250012521594950) (lf 125907840344261) (lf 125907840344261)) (lf 7584194661) (lf 442373)) (node (node (lf 270353) (lf 82473304375316) (lf 270353) (lf 270353)) (lf 114912724082829) (lf 1040507) (lf 1008908577555300396)) (node (node (lf 26941055082509) (lf 103364428267546) (lf 26941055082509) (lf 26941055082509)) (lf 8855446076609906966672) (lf 3244337) (lf 1135006070466068532))))))
set_option maxRecDepth 524288 in
private def p20044 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc1834305806e0c12184c03706112d2e2be8b4a8633010418c48cb8afa232a0d6c0350359308e2898c22977706045dd48fd857204b45af8b328b5308040fe88fc801b16a40064c4d8912108a3e5c325183d1ece0508083010b021427e47658f6608ec12087648f671f2c11a87b2989728bc564847b15993066087802f183131265178ab105ba2a52260c16b02ca01ec04a43a18a52130218cc0c70746311a177c3a105de0c62623c08501452e0e0208045045d026629880990b4e2e0c10b4b218a16065410348cb8b0215fc4654a6b95760b7452944a5964229ac2528afa980712744f7c41f180526a629a8357077906b602e8017035925064a089a902e627ba4f9c9f3135e05cc4a24c458a6a0f7c2ac4c338c4618bc6194be5965a19c25e6c4a10a5a2f32352cbe50d492f360d884c0970b15f45c24619979a1862621c56d0a0e163e2be858e8bef1a4c2fb4c418a6a155261fc033006a09d261ecb2f05c130ee0f78b8c8b2315f42c84b4383de2d0a61cc40508552e162c786b1970a1ac2321c6930c8530de0c082e08d0b15f4342858e986b160c0f7829298671af42d14c3184aa0a0413c4c2f89f21562616c5fd0c3d305660a80569857086c11082aa9853015c60a808e984f14d41f28552984b2d5c3134c2389aa12d2610c18114a519de3498676897f14a425f45b78d3616dc02b4c1f87b22ff65fe80568bd3015c2f48196983b19d434e86a88cab1a6c32a841c9837046c03645dd8d3e1772601c42100d91a5e0928c028ad71a9c34b856a8b7316e402b4c19982e0394350c6530ba71a842e94c17865a107260ac5c10b69304e223844910cd304645188ad088a21ba607c421181b0fdc0364c0b84f61adc306c69d0c1930262b886998d3a1a642b54c078d3619522e5c69f0b9519460f582b1171910362068651097d170635085c0980b049c601c0cf00d917a62f485b48b7316e4072868b0bad300620e8b7f80ae2dfc32b4bfd97fa16da5ffc331022611ec20e83db0caa2ff634d86488bd71a6c2f54bfb965e0b7a094c12900d92d560f582b9052d196e5aa865a97f32ca45fbc0cf030d193e34e864e97eb034c0364bf38c5e188a33dc6930cf52fc611a821497df1acc358c6b10b4d2fb65ab86a2971b160c5c6442f8b0604b4599829509da10ba5f5c40508512fa62c1812d08592f9e069840300d6094a2d8c65b030216c4334847e97cb1a9c3354b8f89422e3a5f1c0c501452f8607c827c97bf0c3425f4bdd87be0eea5edc2bf046a0b8a5ecc35707212f5e1a1806c97ab2f441544bd396fe015a5e8c4fb087d18563338614979f10142074bcd8b6217ca5e5c5170aa52f0e2918bc28d0f1a1c2774baf86c22eba5e4c4530b3516962be85a48b5716ac3524bc7878e150a5cec58106a214345ce4bc583e613f25e1c66d0b4d2eb65d6864e9783189c1714bbf8d66196a273c4e70b4d2ef60c0847e977715f428782bf046a164c5dcc2e3176f1a9435386288cdb15f435886b50b6216ac351865d176d16b62d6866c976f10b421584e30ac216325dac0e10201093e0f182488497093c031824a9767025c1de4bb18a62169a5d7c53509f92eb634e86b697570d8c1af80268d0b2e4c2d1c57f0a52168a261c4a109851a0e2d8868309dd17ee27782130d0a1a9c2fd46618b5a19825d4c50d089215fc5d4858d0d4616c435885a097530d4c297857f0ac2169c1ff8428974f1a9c32e4ba586ba0d6401343ff87fe19725d1c2410a8119e633c86b68c831a4c3204ba18d4a1a9c3474a5d83a2072c52e4b9f965a1a325cec6b50b56197435885b10d4611242c6856108512e6e29185a6973309042a14b978a3212da5cac09707752e4e5c286b08cf31a7433c4b9183d208dc1094b35966a13ba5c7c30d0985194633d86930ca12e3612c8292971707bc12c829a9713047407e4b878cb62e1635986a28bfb1a4c2fe4b838bfa1a4c35c4b8181ba03ba5bfc68b0b712df61758318836b01140ea821d03690136027804d00e202225bdc033024201b25b7c33d16dd2de60c581aa96ef011c1778357062d0ebe15c861a863f0c7c1d7831d06360e941758390875f0cdc19c8390863f0ebc18f4b7586ae13f2000c00b00020bd25b7c04516dd2dce21b84fc96e30d6c27e4b6f8372009418d4b6d808e0cf40364b6b84ea0a3a5b4c13b027e09d25b3c14f02aa09d22f4c6a10bd12d8e0e98b6296cb04940c34b63808a062c0dc46378d3e18da5b0c497092a060c0c283eb87d601b25afc57d0c3218842d885ad0d461984215842d0ac2138c2ca442f8ad210ba5aec5190b31169e2bf85a696b70d1c0364b5980c2108a5abc6b30c312d56359866887ff16ac35a43f987f201941ff4b41893e15c42858b4096a70a041704b5186b610fa2d0c57f0a5e1682316c51d0b3d16be2d7862c969f04b414d4b4d965a19a20bac0f902e90bf617e8026969715bc28782c10b1d2d162bf85a48c3715fc5a285b10d462cfc30d85ab0d6a169259fc2950ac62cfa5a4c6b5168f1a9c30d4b458afe1ac42d24b4384ae0a4a5a0c19509592cfe14b84e50b1d2cf62bf85a50d6a16ac32e83510a222cec2b28428967715fc2988b3983d22cde2d184ef0d6a2cd63538684966716040968296966308d429882df0b462cbe3138b2d8d661ac2595c50f057e164a18fc2ef063d2ca6030806704a5) (ReplayFast.packedGroup 6 0xe521ccc39909e60e4a694c1f70551349e19182e901ca342417a4d25817a19241ea839b19d12dd618283010a362dd2691c5bd036608440504d21805202e42d944af895e0e0c1814d1f868e100c68ec54b0a8a13f21dfc26b01dd0ee61dc83be8be316ec2f882429a3711ec58f463585ea18d42e44d198302291268bc0d30805345603580670845344e09381869a1711cc6854d118b86022a687c33d0639343627884f7072d342e03481869a1318d42ed4d078a7a2c9a682cb53176e340e280856f057a163a680c37f071613f267fc1c9005a00ec0838bd299fb00640364cd98182336267dc0d701c917fe2ea85fe99f3039c00380888bdf17bc2e34cf7998a039267ac4b1060933ce06c80e499e30e9418b4cef8ba60392676c007011517662f785d899d701bc04d4ce980f2030404a4ce797de189a59bc583166e159c672c5a719c72d241494ce184aa337e140826499bb111c3364bd7806e2f5a66dc4b10611336603c803099af02741684cd5880a228a3bfc77f057e214a300c22905a5134e2dd860109a5334e03c80a0967f0cdc59f41978312065a668c221018a0922667c2bf05660af43b34ccd8d462cb42d24ccb8302169c5a6cb4d08fd02660d88098993307cc15442a5855232641524cc98232029a663c0c30145177e07385d30bbd24fe0b9893e998b17142eb4cc384ae0abc14a4cbf97a632fa660c0f9196d32fe32b8418907704b441d4cbd8a1a164a65bc28104aa09ea5afc1f3196e31c241dc2b316bd20ce41d83c510651a7e159869e895306542b884a8997302d40474c9b8586326c65c4cbb85860a8a3f5c7e5078a1faa65cc2c305492d4e15e8b52996f0534155469784b21a5a65acb9316891a6629486990d6e169a635c50d18d532ce08b80fc8d2f198c3308bf30d761a5c27485a6968706c4109469989421a62336c66d168914ce2998b42996315bc2c84caf836229fa656c40511292f3e07c8bce9957096414a4b5f96be0a52654c11d014d329e0eb81ba994b04dc16744ed89da10c2651c11901f92f5609b8bd4993b04dc64e4297856207ac14b4ca18a7213f223ecb45169a11f264fc29f059d32761ad8459087d326e1548c9983e60b4a5fecbfd07ad325e35a85ab0b19325604180a89927143c15f858e992319845d6c6bb1689103e5d6840e8c5f18bc32444e7965a139c2144c8f8b1e2fb414a4c8d88ba318a645c185093932260b689d4990f11842cb4a3f948a28fc1ce8948990b2e9c2144c8385ea18d402b4c818a32165a63fc6b307750bfe28d82ff096931f628c84b498f702040504c7981c231de08d80fc98eb0b0c1544c7383c20a3a638c1f3054531be635842c98db02040544a6b94d62a9a635cb870b2931a622f849c874307440e183a098cf03ec2ee85b298cb11842cd4c638a3a165a630c08117c5317e040809498bb10e427985968d0f11141a8868698b711146144c598a3a115c2cb4c0f86c2303a62bc0c701453156231862c98a714742318596987310142248c2986a210a2607c45508712ffe509816d13d52fae0c0847c97230d4c2144b6181c203f214dc1ef05352d560ed81a8969f03140514b4383d219fa1dcc4f707712cfe175831a96630b4c57847cb807e1f2a595c029185123f622f8b608f6707ac47e46b380821eca206c4a108191a9e1fa8c0e8d3f15f459f469d8afe2cc234dc0bd17fd0c7e023831e8d2f160c5a743a189420e82349c583168512fe25084be8d23078434b468b8afe30e2344c58316a91a1e2c08bea8d0315f4595467d8a4e2e42339c0cb04a50a5e2c18296894f127c253419d805a06720ccc02d0331066e016819a832f00b40cb42f5805e0bd217bc02f05ed0236014808c811300a4044408b8052022a047c029011d03ee01d80fa81cf00ac073409b8072026a0d9c03d036503a601580e885f300bc17c419f805a067a072c02b01c90c4601f8310862700fc189430f807e0c3a337c6a70ce5182635986088bc31acc2f046338d1618ca2f6c68b0bd9171634585c48c971a2c33e463d8d16192a31dc68b0c7918c634d86308bab1a6c2ea462f8d3618ea308c62f0c2117e631785f88bcb18bc2f245e38cde178a33fc6930d0d19d634986908c0b1a7430246658d3a19d2312c6250cc918d631286348ccf189434046598c4a1962326c6250c9918fe312863e8c03199c33f45f18cce18022f7c6670bdd003634f800c8b7b1a7c2f844ef8d1213ba02bc5bd00ad16ee2dd80568b6b16d402b45b38b66015a311c6230c5e314635e85a6989f04b414a85690afe0a5c27684e9188f169c32ec6b50d4e197421842938b060a4a14dc58305350a562c182948533160c14c458d8afa16322cac57d0b29164e2be8592885b160421644318b0210c2214c581085110ae2c0842a8953127c25444ab893e12aa256c49f09590bbe02382ee988b01046234b8980862e225f1c04117c526a61ef89a89703145c622403380662e025bec04716f92ed60218bb496f3074c5bc4b6f83b22dba0dbc045036d06e602281b88637011c18d4317808e0c5a18ec047063906ee02281ba835700d40d5410188ae18b2052c041014902a602080a881ff010c08040a7808603fa051c041014d028602080a0812b0104051403180620252077c03301dd03f602180fc835300d40d441af806a06ba181c03706050c0601b8300860f)) (q (ReplayFast.packedGroup 6 0x26ea1c0c381071e13f2510caab15120b6c5104e5d89e213dc1c842ed85da0c1a72dc341060928ae0b580cb0981256e4ad8a2b02e227220d2c51b096a069425b4e5985da0c0272bc0570c9a0f5272ac16d1435394e09180ee9ca3076c17e4e4f89fe131c6ab866f095131fe27c84fb18fd39360698252845b08b45f182309c97007c04a4e498a0a082a5d2c399072e00dc5d242fd818a094a0d2c1a505f932162d38405190a1ad2341cba30d061a32307c1ef04b206c413c82130bfa183a723ca65040624525c6cb2d16ae169c2748b8c9c8b1154721ce411ae210ea720c36508710fae1f883ea9c7f03ac0b24e3d855e13fc71b86191a7d38ee29182bb0482367271cc2bb046a07a45904e37832a07ac6a7433d867a0c5a71accb50b1d38ce22a8bd49c632d2c5c9cb93176131be1a8844918dd38be2fc86ae9c5b15ec249855a981b0fd46064d3f84ae0ad469f4c978a02325a715c501170933f601b8cfc9b8b043c6e2408d837e0232714c33906391a662bf86989adb0c9c6b64d458a5e3512713c2591a7d384e0848e129bff00d46ff42f5866a0bd26fcc33f1bf1367e1978d9e9b0b06fc6c240a5818a0292712c10b01c9385e0658e1698af0eac62b44af868e12ba1d3c33d074d37b61648dec822f045c6d54e23890e368a0dcc1d90371369e2498da6832f06fc0cb43bf82420efa5efc52b17bd33c619c8cf099d702b46754e1183b606aa5c5c583171534f60608e1083a7074c69e41d78072075a6b7c3371add35fe0608d7e85df0ce41774b7d866e2df25bcc03516f138863118b8c992f325c2d34e1f974a04bc15444d789ae0bfa70ec79d0a16229c28788ad0a22219c70dc4631901139627084e519c904a60f081289c330c0c00f80309c2f076c1294d6d82120ba420582f71ada10626e1c4751b85385619c83a50639384e20580db01f5384603c8ce90a720282707c03b021216da706c06b00ca092429b82529c1714d41284e098016026a703c0c70756317a702c4f30779380e29c83ba99b70d0c66d4cfd87de0fdc67e83009c03036408780e49bff0bfc5bc42f5822a1072002c02f0c6216dc00282f49bfb031463d4dfb86d20fea6fcc037019a0e1403680190605376e0668dda96b7078c5ad43a7874e0c5a6fbc025035537d61d580c707f537ce29a83571be3145c27e4def8a1a0d4422483769b870cac1b78dc305e937b6231859e9353145c1ab89a91bd708945d0c0c50d65149e5d08542842b149c10a4de9894214843414c518a32167a2f2c1750bca31421c9c393072e146c6b74d3389fe34ca6f3c0c318bd379608c8b61087d378e5a281750bc61aea6f0c30d098e103267dc10319f5377e2ed8659083937762e08db49bb70e140184dd986e637560378dd49baf019c03181869bab02b40454dd3867601b26e8c48b030d0ea619c83a9062d373e1da8ce89b93031c6e44dcd8756031c04a4c4d8676049c6264dcb86d20c0260ac071017230546dc4dc9875202526e3c021036d371620c8cef0ca5370e6b684169b830d0c1824dbf867a0c6a6dec2eb066e0c026ddc341084536e605c8371011536de05c83731b6b01c40454db383ca01b26d8c1270186061a6d7c4d50a2615526d6c39b07a936ae06e80fc8023004400a806c801f003c009806c9b530dd40454da7868a03441fd4da585da0c0a676c6490c8e17542e08ced01cd01fe0858cf280fb01f403f84fc9b470d1408e842299eb0d0c67a4d6983a635a22dcc02b0b713686015810f066216e26cfc2e9097a0c421d6c3a3075a13f2349c2af0d2536761408c1397f6169a608cc131821309e2898c269823304444d844b10c9304e6098c10844b086c11284fc8bdf0364693420f819a0dfc03f8030811b02342f78196840b0814272820e9b370364350c10f01ca1a8420b43b3876631126ccc0e11711365e1da831696b301945ac4d95837e06240cd4d93876a317a6c8c337076a2df25adc0d316b5029610f81b7003a02926c7c02f065a2f4a6c6c6271b172cb45a24d8986e202e40474d8784ba04340734d8584c6065a669c0c119a5360e05a8d8180e202222f4c1890bd133e62db85b50b86174c67c4d7f80f202926bec0d9183135ee1d58ce89af30cfc0668385080535de35a8b47052935d606683fa9ae70d1c2a880d3080135c609a8131004d2dfe61282e283af00ec0eb89328caf2dfc20b463b883218ec32b4d6f85d60c126b6c6330cad075e01f896903ae047419d80fd00460c6a6b5c3610779075e01e894d007e25a45b781d7023615ea0ebc0fd16de00842bd81d7037100ce08b80329ad3062c0d44a6183ee0a8a487c90f14c207fc5494d67818631ea6b2c54f0a9213f26b1c405086131ae28a82c50b31157661c844918d5156e2ae84f10ab5358628b83ef0aa52f7e2508bde9abf324c5d08ba29abb046c0534d5b8b56163a6acc361076d355e2638521174535560ed82489aa703e44e34d518b4e13a41494d4f8482081a5d1c505174535360ef81ae9a970d0c1844d4986860c0a6a3c523166d351618686438b421ae4321839e9a87144c26a84b704d615ea6a0c24105bd34fe0f582929a7b062c0db4d3b87ba2f62337c66f0d1d34e60938d3781a2061a69ac0eb04e134ce26384a69a6315bc15b858e9a5f2e7c2d34d2d897a2c92691c79d0f36111c3d245b39a4616ca695c4f109ee) (q (ReplayFast.packedGroup 6 0x143c7914f85824e3e127c3c40b1b893e1605581869f0708840504f8185d20c3a003c5c10ba6001c0454f7f998a36d27bec32517a53dee1948bd29ecb03147b24ddd9bba16d27bcc0d90b712f5e29d825283cb07945eb4f7799360b3a7bacc4f119101e603c808102d13bc60818ef09ee704640c34f718a0e15b434244a78ada141c2534f6f82322d827b6c0dd17113dae03880b701113da624384389ecf01bc0444f65844231ea7b1c373011d3d8624384229ebf02e42da4f5d807a07142da4009801202220cbc203032d06ce0e1827703653d6e0938bf69eb301740d5460f8a5a183a6efc06900d60a3a074cddf01d13ace2548eb31a7d3d5e2bc849c9eab0c942dc485d8f6e0ac442e4d39892634e276ec44b10e13b4e5a58d310f09129e76984a684cb095c15b82649d0f05041544b2183d6095c16e8edd1641001e0038e248c073a1c3014f5389ea13e42aa4f51819e26ea537ca6f154e07fc4914f4f8d021e9a7a6ca51163a11ec58a4e4f8ff622ec3d388bf1c9e22d2702c4f11c092c4623c847716213d2e15985929e93137426f806c9e8f2c4c4b9839d160d3d164ba89e902e229427a1cb1716160e744bb4bdd8a6a011c020835717b93d0619d8345076d20ee287883a862f008c18b4b9388922e4c3404bf183d22fc25a4c13708aa39b214dcb4516920a6a79fc40b13d53cf616d8ac09ba7011c6e94f3b86ae0e14349c2eb0775186634986191c713ce60c08b529c130abc627463f80ae16dc31f85cf1c120c42616c52d18593cde0b789629cfb0d5c73e4f358ac6163a799c45b1e630b242cd46838a0a1a0a797c1eb0572338e5c285a70ac6338a796c5010b1d3ac62b18298987714547584c2d987606c4616821299cf077c0d545998a2a16625edc53119ce2f6a4e3c3591e1525664ac8a2902e2271a795c9cd02e2257a2fdc1e9046a17ea5c7c52b171d3ca6648842c9dcf07ac158829297db0d5c77349c592ae27140b88a268bd300f42f4442b825a10aa344c2b90d122fb46214f1b893e3c6a793c39102be0e52792c4fb07213a7e062821f1d3d3c8e15c8b849e430c2c78fc535076d083610680b7040d3c7658b849314a5139e5df84e69e37142c2994f1983ce31d278bc12b1935093e5e58e911702032c1274f158882121421f483b83d22cd2215c42b0ad220ea634c3ef18d1177e06b81030bbd3c4e06983fc9daf131c76b4f1184960afc54a4f0f8566313a65dc4f919753c362a684fc9e17145c5e2445188a22d42607c467181d3c265448bf69cd70d4c7354f078562313a782c4d50ab511f60c0847c9e0713542a94f0186760c6a334cd8b0cd13bfe06782529dfb331467d4645803603f2308c6110c893bee1ce89e29df315b46494db3868e36ca77bc97702e227aa735c52f1909253e120894e9c1707c473545e9837e17a25d0c0c51742382c0514ef586ae0f7c1c84ef38936054c24a4bcb87be14d45e54ca183e632826f7c32d066237ba778c0d70b7139de73b86509ddf0d4433f44a98a1612a2776c2c7026e0aa22d9c03d0b653bae08585b89dd30fbc1cb83991a1a0d646e08d609dcf0f7c1db4ee587860e5a76cc0691db13b8e10e8e9e9dc30b246324edf88c2320276ec61905253b6e03083fa9db301841fe4ed78a4214fa76ac2f3098a31f24a7c503129d3b4e60e858c9da30abc1324ecf8a6a0eea2b2c56518b53b361e785030a853b2e291853e84fb00f401d827c8fbb0f3c3ee4b91972216823d4c0f90f510d8e66c89cb06c60ef2764c6970859313e6278ec796922d12762c4fb045d3b0e27984f70aa93b06049816a9ca7037c7294ebf87de156a75ec09106ba0e5a4d4c53513513ade00a8eb69d7713cc21f4e2b8a4638aa75cc5010b193ade02d80ee96f707845bd4e2183d6388204cc1e90131325e2918c969d4f0b1c753468b8d160ffc2d34ce58a6207bc6724eb58592167a759cb570ce13ac616485989d5f05940b5807b027102960ea80a49d5b030c04a47e98fd21f8a401c0c718f51fa640183c70fd13aae5f785f29d5314542cb4e9d8a223a72275cb4709d62cd25a1c1e9046a2d0a753c45b0b353a76297834f166d0e3e1c78a168bf7128429681b10bf51dfe74e877e9d4b04dc15244c38362130a751c50517313546648868a97230ffc5c848058c3a1adc6a8476d8eda201415d87ac8edb0af415f876c978b14dc5e24ea18a1e0afc5c24e9f83aa09224d4c9a917013a761598e9b85621eb274cc2c702013a5e28e84631d2b0b1c2ce4e9399020c12748c51707be2f1a747c961139e05c45184e8d867e0c22304c6090c4d3a2e1a083088977146425d435b86b60e5a744c13703e631d2743cb571a7d3a163548c929d0714dc16945678baa1922275c4eb0ace0a4a21ec3610879171e14485c701153a0621080fc9cff0ccc2db4e7d8a720ef273dc1e91a9d39e61698cba8b8f18542e34e7797da324a73ac17312e539ce0c982069a830b0c7194bb799262edc6a04e7181b2039a6a0c2bf1a8139be0f58b329cdb0d84233843c885f2efc5ab842e9cd714e41b084fc9cd30c141cc4ded8a3a37b2105c5f70415399e66c81629ccb037c0774e6384820b8a730c36b0a85397e1ee8bc786ae0e5a5b8c02302712aae28b8b709513019c03082489397032c01849bb83c209224aec2db139605c44ae494f8a4a2f1a1c7c94f02e2) (ReplayFast.packedGroup 6 0x13546348ebf0d2215ea2bec7391ab21354360841f0842117c1f78ebf1ac2076c686809300d9109e39a8379005a109c2b782bd0cca340a102c029005a090410244278e261b042808521005200b437686cd057e19bc120872f040a146c2f985f70bf21aac34a85931746150c22184c507860bfc75e81a501d6109c38482c3025e34d454a869102c9109e5ab85010afa07ac3ad84271bd10de61bc82bf0d991b560ee828e8d8f0fdc64545f5895617d439287350d8e1c243a285290b461ad45a386d50ac60a4c0f586cc8dab3a8436646c79a8200b436686ed0ade2d2c332c6a90c0a338437f45f5855a0afc15986d51c661b1a1bcc50d0892320c1bc44ab8e6a1cfc3668bdf18de3b7c39c8029005a090410285f50be619942558b2d0b461d725efc2ad18c919be255866f1aad12ae27f84aa83b307645ef440f81f2103c2d34ca79d8a380a613c4d5184d31fe13f857a86f300a4017835108920de2255c02d005e131c2554c1d8a0e310c60e8c7e9907190466f4c7f805a00bc2b684ac981b361413185ed0bae001201ac0351e91301601a8dd2980700d472241a5806a0692515c03514550fae01a83ea97eb00d47214bab806a30325d0c0351c3d04a601a8128971f00d46b84b5b806a2d6a260c03509812e0e01a8c0293df00d44f74b6d806a3012348c0350d211a9e01a86a696a300d45d54b21806a2db247ec03511f9009e01a802680db00d40364261827609822aec37111cd098613080c3019e3a0c16782d305420a7c13a8b63045d0b9606b8dc484c304fc590859902f609d4138828d16ca00d4167813704fe07741728c0d04c2005c61181aa85cb3a0c6b0855b0aa608cc28982e5118221c445a88a511321e9c2b682bf0ab90b966c682e4964300d45908f49051a09c2590c4d5002e339c5b44679836219e24b6c91103fe298a33ccb8f03b319e42d041bb8376329c0ec857a92d7127c2b882550ad520ee01a834517e9082601f82088eb7143c5d04007816a001a399c2b116411bc62be883a8bd300b42f4400582060012374c0d91b0d1b9e1918f808dc703147c146e1807627aa34ec121024615ea2d6c5171dd1167e1618ea48a3f13d463f429b84ae3b42132c5051a9d09861fa8cfc800b035c073400386e200142e1808b0006002c641424d81be32ca104c0bd1ef90406020804712da0ee42358361077614d439e872d12da011c02083b908d60d84130874b0776147c104824d02021d0a130c041008e25b43a583b908d60d841dd851f04121cdc2d186b9049a19d400c805f06021c5c1e785030a7e1314263874318fa1cca126c6d31e462e0c38742098e6e1cb4023804112da0ee43a5846b06c20eec27c8e031c6e08245cd86bb0b5a093438b83cf089625aa126cb9b0d6a2d1c12686e71dda3ad437186e11a7e1b0a126cb9b0d7217dc2b187430b3e3bb475a82ad19ca1b24374869d04c20992104c047008225b41dc874b17361ae433a85f708d60d841dd85350a3e13e47018e37072e021c080824d0dce1b7428281e9046e08242a08193098a131c25b875a849b2e6c35c85010ade0a6c37286f10da631d40f4824d0e1e1624671429b8ac604ac5a8829b0dc904064b6804700820ee423583611c6e0e5c70181010082010c74c814902aa0b440c0893e91d70dc44754a9b93d205cc4ba492f82de24ba33ec2c718a1093637286750bfa0164023805d049a1b4c28282370cfa2a6c25e85409cf71c9c22387429c6f13c427983ba9487290c4f14df181ae040c6934db380b2004c018496b8082010c4ef896b02e211fa520c8f714820dc451c4b5196a204dc387496d8e3e25b439643af8e1e0ebc369496d88de016c02c896c970704dc21f4a4382e2291251ec253170525b66d9896d030e28f24ebc5191d69238e471837313ad278602d8059030d25b6020804308f225b40b889e0947b011c0208a43128e0e7451e4ddd88ea290a6d9c04700823d1a5d0c1eb05723ac42c74b4d844a2e825a0c0c316c918661008f6a88030c64051809508020fec04185371be1181e01a8db28a1700a46ee42f785d20c8c17b42b5806a2d6c2a88b28853306045a68b9a84d3080c04642658a0a39ea106c8b51d660ad40f588b5032a142c262820d0c321f1c13286070bee081c71b8233117e145429b855484cb22d42b88ce11051083645a850b11820a443a48ed3056a07ac12b81950ae2142c35586a90d4619dc2fb860516ae2d04103820d04ca09a414c832f039a04347bc4ef1946a0b7455a4839879e0f1c41c4eb9898e21126acc51309aa12da60dc0350086306a56ccae112260dc456c4c83805e0dc41958c8299bf1aac2c94c878ade3ae2616ca951212080c52d4be986a211145f441ef83de30b2637c515190d30fe29a83e508ce35623a3cbf30d7a2e6a3a0c2c70b311cee12a8a588e631af45a246ef84822fec5cd46cf8a46150225cc523174500de01d8ef0806b1bbc3a38035006e1cc4611873b09721314367870b8a461c065d18b9f17351bbe3858701187e1adc35a8605168e1b3c3778ef90e811bbe32886ef032a09542b882bb19bd30fe3518b2d0e172d143a346ef8dde30fc37782c50e15319e15e8b8498130d442248c84970f00ec6334a59893e30224fbc20114b126ce2868c6e936305cc4d849a7929226cc0b989f6927f27b449f89a6885710ac5c38f4a9e47)))) (q (q (ReplayFast.packedGroup 6 0x7fa39ac5370e69139628184e4982b040c60a497d821625f25f6c53517d92e8608c8bf68a1702d4285488989f62e8243cc889078e21e2624c97514a205bc5084747859e312454b42958e8e0a526edc7c10f8a111c3df48ef807e23ba683ce7b0e592e7e7788a9695ef37c454c4a4198a60b2a4a8c0b91efd247e58b8d07154d246e4f58a1302e625da48bc0af0176254247dc8fb1626247c1b88afa8d9f2e6c5cf86ce91e723cc52048fb91f6245c1b7891a91f70dcc1ba8af691e723cc47d4dd3826e11aa6c6c1db1b1934be69785429b7713fc282879e9b1b09c40d7457d86ae34342be839897ff36345264a3b97fe294a15cca5111f20dd451d41ef857207ba68bc0b3017e2552644c579134d2d2e5a586b2961b02dc05c8a9e8a4f14042938f2c930b042c0888984926324c450948f386e60dbc4794a9b9e5628ba259cc83096613f24e2c8f914a20dcc52249ab93562712513c29f05f1282e1148c6c93f302bc05a88e0933b345c522493986ae380a497c277156924b6497892d02de2672496c93902da24b24f9c2d91571278e4b78a0b02e6278a4f8ca9b142126f61108b4e93570b6479549a7944e2c324d1ca3512833224502493782de2592495c941126e05bc0b6892a933f269c4cf893d02e2268a4cfc16f02da24ca4a1c9bd1caa27e2497c9ab128605cc4f844cd899a27f2483c99f120e24bc4f94d8d941a05b44f24a8b85b22a2a6c4c29f098136161b0835708c901ee03d803091e310d423248ef8076276a3e7c7cf079e1f52476c8f111da0b5c477499f920e267a0dbc025036d36065ac8d1296a3078c419490b85ba242a09cc33b063900460f182fc801f0044007813887772d441dd4d7182163de2481c56f1e5923d648188f48fbb14ec3f483cb0fb9240e05d890291eb240c05f80b711e92dc600f8b709ad70d5c1dd499b89ea3c9249bc93702e2266a1afc3bd07720d7c18d403d807600f26b0c16d1405355e312844e936f007c18d403d807e00f44db43e787ce21d26a7c5211bc100e601d803883ab01140ea806c9a6b030c7b9492796c227f2318ca1f12aa05c44e044cd943e05b44e042f992ca28d40b889d480070dc46dc80030b86133431882f8807300e44934d09817202b44b74901817a342231ac32b0c6923fe47f82d9120124d649a8a769a3724747b3896e81133624044806f12cd20ce02088329633003c018493586663d72494c92912692c3650f8a9505b22a3a580c2770511286650c8b1906522c0250cc333064a2c32136c1db03c209b2481ca19016a02f44814a1991da02e450c4d1792de05c44f14d09815e25ba67ec1db03c209ca53dc33f14f533e60c1818500d9339e23c8a9e94f7033453d4ce5888e1a92624c2cf1de1289e1198c4905b60b5c5134a8d82162a320fac1f5010a08ba66fc047066e01b24cec171133932ce5b18274987b071c59541ff83fe023a616c1ff0f3d305606b80fa966b080461e4b3384023d9a58ac06f16292a360878103135925f6082811312f91b0e120823b0d8529ee0078dda94f300fc7bd4a758452074a538c5171de928b60938dba8bdf0dbc2f74a258656305250ec32b05d218d24faca25143a0b5c51649ed93da27d40e781c114f127d64f68a71038a2a324f6c1c303a2073453a499994f6070454749479a0200c249fcd0905ed18fe01c839d064a18fa49dc1d11cfd24d64cc89ed02e224d2494c93f02de05b44944931928e24ec0b68930928f27d449d8946962b3bf4044496d821a16e248cc96d162a24841b78918962b0dc41b98afc95f325544fe8173138125b657c891d06ea2c524b5c955073a2a722d4c32b0005159661685a912d90a4e15c81eb0a1e3cd414944ed825a2efc5ab84ed166514fe5a2896b0d69067e28186750c820ddc76a853e833b04940688606809f16041e783510a861a3c5d385651669002600285d70b8a17b40cf819d009e0022645c33f1a2d00061b7832b01720f5432486470c6217040008da8990706340d44c3d805633e260ec0c31b2e0ed47254b9981a615441a383fc946f12c45bc49f788160b924d8cd450a7a076249dc16f1361243e229843a920f03c44f9816d02e224ea47dca3706ea23d243bc3c50f2d20e626b86b88f2b0f3c3ca4833818a01b21f3c4c710ed0f861f383e100d90f0627984f10082011c1e041fd921e20cc0fe8203120d20ce4fb88fa9063346c58b4795878e1e52416c82d10662142416c83910620f2c416420d8ff61e9c106884a9697089c18c84fc8b0f0b1c632442989c615842c38428966f14d46b5475d879e0a623adccc913a91a9623f86a50b25182e0a08a1e8ad709542c0840501f215ac3058cb68953131c25444c38a5a130a39fc19304fe09ba272c52303d609041588bef0bea2cdc3468e6084b30acc12c8b8d09ca1a8c7a5473991f228ec1b88a448e6b0fa4123809d1c6e1562399c51117311cbe06b8d868e4b02b46c04713805202dc5e946ff8186364a376c109064e102c20d46c18a0619d4730867e8d2b02e46da466f987a2d1231acdb906e218d2332c1231b75180e0ed826e8bf315a414a45f583d6148c1208eab1c9101f603e80308be70d1c201429b8ae206543998603053515f659f83ba89af160477744ab86b20bc2213c35119090de625585f5084e0de439786cd057e30721bcc3790e2615f4360873909ae) (ReplayFast.packedGroup 6 0x2f0e417812d1785329e1a88ca7104a211c3dac12d1d911eae22f887108c2230435684430a1a10ac42546ad8d5a117c23084430f6a21bc3d5886d193604ac5e147b58d5a11842218351190e22f42918c850f69321e5ce8b448d5b22fc230845f10e2230441484430d5a1fec64382bd1a0a1aa46bb816d0c1a32da356c3510886326c095842d0cc21ab47a747b5912e329c44a47ab90de1f7c3d5886c8a07140c28887b4834713546ac8d610af6068c6ef8a229dbb2ab46b24c7f818e317a13ccbcd0362131463f82789db722747b8889e9b9321f43df889f103a02643cd442f885e212a643cc870ff530e66e48c389dab13d427c85529da703fc768c0a70036018404a4ebb976a0be2726c5a30b4221fa721ce4b169d38167218a32955f021c5574dc78566186a580c107160117d615885f499170dec6454ca7973a2e6a001c32b000514fe2c0853e809f140c027463f816618fa512c02b14492c060e18b0093ef0c9c4fb4c97823234da434c8691ee221aa094c0d3068a04a2524cccf149131f65878b84985f14e465348ff80be016420148ed91fe23b25d7c5911d9d11ee572847b15d5151e2a38f0c94ab0eac1fc499983a2070c0e48a54925f325c4cc462f88d62ebc2374311864a0c4431783d8925b29fc49789d49257241c495836f1259302e5698acd08ea2b225cacebb0b2d2a366e380fc94472e5c63e81a9004a0c024d6cb9515d5218628b835a8fd71fac43089ad144529e60e28a788a7b14f456b49a59c9a01ac789498187ca12524bec4f5185d25ee29a8e050ab123564be8a8d130204244bd47eb822626923f4cc0b0b4d0f161e288d488370cc420d47dd8fd211cc3ee87ea9d83144c7814ebd89b20bfa3e4c4050f913ac632683da9cfb092c54b4e6987de145c1cb4deb8d0232f43c44ddd88a63aa26a3cd470a86021c1a68ee4908715b44214dc987fe168a6bbc56f1365358626a8d59139e15ea694c4c503b12ab60f98248951735dc2d349f5951627d2549c4fb032113de27984f70aa526864d08a3295172a2c55682dd152526064be8a8d1301325e0e181cd14ed2abe4fc80ad129125b60e680b112d928060e681cf155d273e0ee81a892c325844e78173140120c64188a52831b06347084c8b867e396203bc07100ee2382623cd2903f2038c01346198c32284a501c3190a9e15246f54619954e248c4cb8ad515761ba4662861893a303445b2496392c6280c0b989d0972b2b9423a8aee8433086416843a99b92007c1d44a8b85b62a2a4d0cb951ac226822f9c0d30aa217ca3d6c7ad1451242e79e8a9691ff23fc16d890a98132b5416d8aa6972b05b44e84b0392c627440b88a328f5715bc64b47958f1a1e543d549c3866a0ca458149a5821204544d24861822204144e147a981ae3baa1e2c86107891dd63d4877480e701d4039867e96273b744604b11819a01ea4d6c10713592c3e2b6856f0fe519e644186790f8906860d0826e95eb143c7344679912e209c33c88b88f93148c62340918b360242263c4c70f9129361d58c8b045d1a2e291868a942f03bc260477f887e10ec1b0846e812302445ea8a170efe0b3c56048d590c2235250bc09117aa285c525ca49057e0acc3bc4a498f4a0ac44244a179da22b4a3b6c76d1e99235e75e8b2291a7143c79748d1968e16ac14948cd851a39f2464c2cf15dd1f263e48a4c91870fcc1f6806c910f01a476d47c9962611ec58d47ad94420b5c50b476d9622292c23a8a44898f131c6ee8a48898f11dc23c8b0e8123024475a4431819a01f20b2c5311811024657a816501223b4c46b88d30a46169c35c86751822235c3d6876d097213142bd828b051a234426388cd0a360bfc25b806d04d63b02048c09102cb0afc69140919da6304446188d71192101475888cb0eda1eb45ca888706a6168435c86b5174e10c4095816702ca31d404880eb01da07cc1ac87c9034a3c6c4664b958a2e14d41ab83df14e232845ca87c88cbb0d4c32e85a097e30afc3cd4b95968a14c435c85fd17e22cfc5ca4ed388d63af65298477163d3ac675a8ebd1d622122762c66108613ac67588ed10562348a75eceb11d8a2b4c75e82bf0ef13af676282b31d793b16223883f088e3b144524ed1959a11dc5174eb18efe3af43bf8ed11d62214a768c8af1d8a21021acc4dd06b13b162d286b5168e16ac1498d229d7b11ac5674eb588d62c8a73ac2cf15e12bd62358ad4911b34042ac43c590f60f144464401818e1002506c9e51cea28324a3c0cd128d28c65858b27097a2a1a197c329065e2bd2482ca31139e05b450048f7920a286c05b88f6920b02ec05a89049d670d241a2855a9d633dd446b4d2b8a2e34aa696c19519c12c265848d2d150935ae29a8d6a9d570914123806c96ff2dfc7734bc19b162f0274cc4651822241a2c8c4f309ee1562214c5930852164273fc56f0fe10d6628b84d5006a0fcc04983589a5734ac2ac4e7d851601b273dc2810cdd39a6283879e8c4714bc3118d3e9cc30d5c1128e7c9cab272c0b14e4b818a3114112435986b20e5a721cf37140521e6529897702de284a430ce4310f20f2c430435986b239a2722cb23162e11e452942198432088c27e4973949a27940b889729c870f3c43c4e1f92ca27540b98a0486270ba419183129c07317c6f4cef714a516a605c85a89bc302e47b141ff816e)) (q (ReplayFast.packedGroup 6 0x9b402e824884db3afc1f7845f093a107c27b8e690a2e0e4406589ef03b612dc182802309322f2c2a98537191a3a046bf847105a632742288143029209b4524895884f715ec7a8849c84cf14e45be4255929a09dc49942078132125a0f6c50f0f6a38bc103407f915e00360f688ad0f3a0afc00687c1046a07a4298807f108238745d88e3118261ae43f8827f0bee0b0c739826e83db1e740f686b90bee01fc4208ea7113600343e085311c3a07a412a88a7093e135c71c88671bda1fc212ac00d0f8201fc4208ea711360b1c6288c5508862cf443341ed8b4622a2006c3e70fe2003415d879c801b0f9c3f8807f108212e4456881f050222bc12a81f31dda226c163800d0ae2315445388670b3231441a888ab0886148c3378f2902da1fa2006c8a907ce1fc403f8841097222b440f8281115e09540f98eed113615fc70e87290e56128429486990b46101c20486b90d6e18143068ce104ce30c413d818919f6174400683550cfe07b43ce44b9903e22bc1f380f70fe10f9e03f884103e60f9c1628599115e0aa4455812b1d1237b444d886706a21f2444843e78f3a01fc42081f31c3a1cb445682bf115e3a2463a889b025604cc0978e35168a19b42b686b91822229c33a81a5098a135425c88aa80ff207c457807f11562e6c35a8b470ca21e72121c4e50bb101fe45783e700fe1fc461d88ac80ff1e7445781eb00fe22ac1578e1d0a461394671886718a622b203fc5831c3a01fc28a88af0f3a34fc0f58bf30b2e22a4250852918a6116c277886706a2226a03fc8ad04b639fc29d82af04ae387469886a90d461abc3028b570b5e30d440f82811cee2d4c6558ce104ce0b7c0e380bb048617fc03f43e789da1a8c1f38bf30d7a1692276c2b3171a207a1f3c2930f390a665ab812d0bf213b210ac2bf0ddd0666120878882eb06641638c65042a05d440b421582ea218c2c7819905320b1c33e844308c2116c10a88731c761a2c78b87e2853305d42c78b9b0d7219d40cc82c7042a12e41638c6507cd0856632878c82eb218c2c78b9b042a066427a86bb0bc60b1c0c082a9025605d440a42158dd60664753886308e6163c5cd86b90bfa0b1c74a84430d1639ac095846b10be326414c87b9078608ec10a82d3054d1bae0cc8ea710c9163e0cc82c70dd50666417858f03320b24375c59910d9163e4178b9b0d721ad435e85f70cea2d1c2d7858f0e2a17643c4458f97361ae433a84b90f1106660cc858f0fca2e6c35c86750dd612e43b446eb8332163c3f28b9b0d7a16bc35a8b470d7219d42fb86eb0ed217662918505056207ac2fa8241052e099416f854305c6072419981110a15163e0cc8ea90b32116c1568c4f0fc106663c48d3f186621aa07bc56f04aa0af41408929196a324c621858f09c2169c3f486b70d7a03dc302860d0b5e33841338c3116a6071c0c481990bb23892494c281057a15bc6ce82df09c2356c31448cb85621ef2054cb9b165e1ef2042cc95010a02a2434c5a3116d1ef60c08e628e7f1abc2d786ab0bee081c39f82de8f6b143c2c7451f857e324c1208bb887070f7427a845f1cbe34ec0498d6f0a3d0dee1c1837b09f91ece4be822e8e8f0d2427b8f40877b14d41de427984f21ab2378c2bd057e1daa2fdc53506bd09e604c84810842107c24685fb08be11543788eab04f214d41af80c516a2028427b801f1e023c7a13cc2d319521d1c0a68a6104f235647608cbb16a909e6221827910d11d1e5a782d312511bc604c848d0ab615e42408a6a8d2f0b4c5cf45fb81321204210841f0bf63aac1668af08bf70264246855b0af21d1a2cac50d18cd15ae6ae82f882cb045c6ae82708133118404c88c10132115422f84610886228c43783510f6a059464d812b1e51059604c846108aa110c41386ad0ff2228c0b28883184e22cc44b849f0ae215aa0b2c8a31722335444b409988aa110c0b28099196e229204cc1651cea1ab404c816508be120c221859508862f0c28683510a6e3b042fd88450ef2210c15f86848bf704b43d9842d0d2e1dca04cc1650d5a110c230845f08aa232c2ca8099184e1ef22cac84b0f661e9a0b2c6ad08aa117c0b2849b07ea165437885fb10d11bc62ca81650d5a115424d83e50de11656356816509360fd422f8b310bf616523decc870f7917ee2898c231cb22f120b2c6ad08aa120c0b285fb0a6e3b04434c8a50f360afc76d45fb82ca115416981bb0bf51f0e5448c728bf720743df8caf113d0596356848302ca14dc760845f0b2b110c13cc7c3190e143441488b50f4e15b415f859513661aa40958605193634b43fd416588aa1184465845f0886059404cc27910e202643dc427986a214342fd827917521eea13cc27917261e822fdc5fb0f8d0596356845508c2232c22f8c2702ca1f0e43887bd8f120afc43441658f7a14341a885fb02ca329a2fdc829117617ec3d346f19b92229204cc81510d6217c04c878884f314c41a884a10b461ae435b86b50cf618345d386f118521dcc2b482788f7b1f1c3e18c390f7908560f384f909f62ecc10a4cb7903a096441f4ca790c61e645c987bc9787205412c882e8f570b0c13846ad88c2115435688a30d5a115445087ab0d5a11542218b9b0d6a16ac340879a8f57115445286ad88be118422186ad0f562f0c43783510f692f0e6538bc310d91ed642487b5104d) (q (ReplayFast.packedGroup 6 0x24920d9c04712d2010c499840b12e2017c02d8f6112ed042e022894d0312010c499805900ba095408589251d6e096c6ca85e70bd616f42e181b303fe08440fdc2510001042e12f80f18bbe3052060c40b018103760e18277170d03062bc897080df098c00240098406098c00440079af214d46ba400389ee3c7a000c06f0002001c50f80c100062be4061811f030d03060008007143e000c0378af9138227f454b8b41151e2a9c4c180c1121205546e78cd3152a2a74114872f14ee174413b85dd1c2636c455040c19306001c50f800300de27f45538af90186000406081591a262a940c38aa11c0201a42eb80810b8a36dc54f40c1930600040038a1f000601bc57c89c116822a3c54a872f0ba2175c2ee80c1000e287c00189c100de27f45538af9018600046d88187154201a47098c1d153903060008007143e000c0378af913822a5c5a08a8f154e09dc53b822918ae074c54f8b0d14b614e467f406f954e0374552806f01822a740038a1f00062704000813b130603c454f8325021625546d88aa1081611d4350410b81ba2a940038a1f0006270409d8983027a24240788a9f020601bc0db40f1800e287c09d898300de030454e8003138234e455083271f0d01be003806f143d03060038a1f01ba01bc06040dd800e182a060c007143e03045528007143e1bfc4aa813b1306001c50f80031382040c00080e5036e175c54f85c501a20ce41d28dfb1ba9022e0648d1281030eac200406f8006270406d80d703f627f2005ccef0c71000e08c89270232000469a8f7300ca34dc54f80810016260c6eb8d5d151e04344aa80c9121201bc055802b01b2000c67582110116170c6ec86951b721c9455283691532056454a85651b0e336c2e98aa9151a24d2045c00b13063574547810d0baa33ca001c00b130600047b980c91212046469b8a9f1a6a25542e785cd0baa17040018dd9152a05645524081873625ac18b80fc8017037465140018102000466489c080071ba46ae8a8e800302041c0810b0726260c0008b0d07610006239810b00022a941438aa10726260c54f89fd00062a74005814f121201c404585c3180e1bb2005c3730761000e239810b00022a941438aa1092a0e4c4c1800300162a6419b89fc80172a7c198810901e2370c20b800b05d22be43298a9d1b9e17044848b0d1b51000e54f8331021227f42058a9d029e2424586807106e6022c2e4864d066e0f541ed8a99073618d400182e7067a2aa21d8c14f12110e4e00089fd154a040c06d810b153e11cc07285d70b8a0a1c550849506621a842058a9d066e2a641b78695121203246e78d170972127a19bcd9102e62552000c00103f704ec4c1400187022a940858a9f0002255408180d703f500060858a9f08e604f46f38909073604ec58689830206035c0008a9d064a0cdc0a08aa4866f0dcc1ea856701c9000609e8de70762000454c8337021605041c98dbc850f122455340018276260c06b810302162a7c2398287027a24240008aa50703121455342878736379c4aa8aa7090a2a940fdc0c1036f33dc6ec410b89162a9a060c13d1211020650f800781822424143817b0a2a133431889c1154e381c54f8539010213bc01d8a970216001c06f8147028a2a941b981b701be0efc52d81bf0c0229da0dbcb2b077e1592003c9830a2a2704553817b0c62133404084ef1c0e2a7c29c803b0f5214544e0898301ae0604060890902f618c455384cd1c0e2a7c29c808109de2a5c46e88db000e2a940a68a9507022aa471285d703f60da41b88a990ada0e045548a95037a242452d856504c606fc0048a77094608a40db8d4883f7171431e808f07aa0f6c04581fb0a4a01d4341456d86d20dc466d8a988703072c0e28a5b14ea29da003c5151382260c06b818101822424143827f02f618c455384cd1c0e2a7c29c808109de237446d844302d60ab416f862b06e6001c71286470bae0f541ed85c50a4a3784045850500e5030628a89c1154e05ec3188a97099a030469e8cd30286364c1138983153a01ec1b4838115ed0a1e0bd8515099a269c143814912110a1e28a89c1154e05ec31884cd0ada269c54b81451306035c0a68aa5151e381c54f8539010213bc01d810b06e63bac4978287141633b46d6456d951e05ec28a84cd0c6215b44e08aa71c0e2a7c29c808109de00ec0858ce7154a051c0a6898304e22a5439785d719fe2f4c52d8d69125d15b601580291306050c4844539864a0cac54e8d911531145628a8aa68a630bac678451581fe32a400d80d501ba03844fe816f12aa2a5c277851507560ed454f8a9d007e35740538983154201840508229125e368228ac0e113fa05bc768895489df02ac05e809507562a7a085c1050216270408b898289db01f42898e188973016c033806919f1127e08180d7006e03940de85db19be196460b8a988113342468d8d090111114623a8b1e885f05ec4d54409920e0a7c4ad4407885e22921f3c7ef01ee2072153c8c10b4622e2136c5a30e6d0926136824909ba137c2b983ef08be31a409e849519f211445ee847084f7010c4cf426d8492135422f85ac8493092475f83ef09ee117c73485170aa614dc646839104da055427c827b027a122416982a714922af21c8c0cb1aa909b61f784f708be39a45b382499d7e0fbc27b845f1cd2032c28b85530a6e) (ReplayFast.packedGroup 6 0x10c0208f4483f71d2c004848303f61d3c3368f290eae0d44231871a83f71d2c00483c3030219a423f40318062050459141018916267a022c4490e2d00c602080431bd1006679f8b0a8027016402f8ea90b2e32341e083fc80130024080873d00820164023804500ba094c00086c3048230bc13686ca8013040439e8059008e0114020805d0012004c129821500021b0c1208199185e1b2c5d486d708aa006402f830112320104021871f078e095409e89e280271cf402c80130032017402f82530062000412081990dba1184640830312310026080873d00b2006402e805f08be002412980010d8609040fd8e930db90026080873d0012085602c805d04a61b7c120800083f7016402e899b1cba28f2004c1010e7a07ec02080470dca24e438f825f00121c0c13b821484db278412a40098082002402380431df62772134cae5073a2b7a12fc0410012011c0228a81073a2a0a12ac041008e28fc0048043133a05c41ce89dc82031d2c023804102023d0c020804707721c7a080c2550492040212ac04700820954767836104be1d0c38b8727173a09b212fc04100861664754814d02b2267a12ac46f08e2115400c805f060236cc48c8716820309540238041020210cc767846e84ab2f742364215842a1b4a128c12b026e0eba121c04104f507ee29d805900ba084411d81fa83ff102c57f41f582ce394c0b541bf8566203a0d0c8cd034106ce092828e835b045c0b4419786a6065a0cdc5230a0a09040f58bef056217d43468d46832f0acc09682990d461a7c79686210ac23b12085c1cd03a21502083cb471dcd03ee23d8a3481e328d449b8a0481bb03240c34085810a07d404a40db8a46090c5d140c186a21f2203bc23503d900b667086051d09002603b802d0012257c021899f05f20a7c387408f864e1a8203bc0db12ae01645b2804712d200244af813f127a010c4998151124a01dc4bb402d8012257c0238969008624cc0168151027e249449e897713c201de239848b091225bc4b883250816366a016c0430522005e16782f8801301dc1598077057e005c01689490012053c492813d008e25a4021893300b6016402e805f16321b241b48c751be22ab40f9896700021b0c53d897d0db501de01689490012053c49280431266005c0ab8f31027a011c4b4805b00b2017402f8b1906d237c44b38a7b00ee1c4463a8aad12fa07cc046c765000101de158802d1292002400b81571e621b7200bc02d129200240a78925008a25340218933002e017403b8c0d04a101de01689490012053c49282ad01b6255c02d8059002e017402f89cf1632252c62a8263057e1bd2004c0091d6e238401689490012054c4ba808d12ce0dd409d893d00ee036c4ab8045129a096c1358269129502360168949001204ec49e807711c2036c4ab8045129a006402f808f04b609ac4a5830104060da4046408f9d6e002647080db12ae01144a680431266016c492808f1296002436a801900be0c1449280431266096c00285d70c9601144a6808f1296040c0168949008e25a402e81d7094612c44bc81c5097a0ca438984cf0002022629d8efe8013010c4998045129a2384047894b005a252402c801700ba002412d8089040206ac0008c2304a500260218933008a2534047894b001206b2044c04712d2259c19180431266040c47080050ba2175c2ed86370b8a196404480c112e2102c20c40c1808e25a41748323008624cc08180d701b6255c022894d1a4e0da46d3839b061e367c0608978811f080c6064009808624cc00b805d09460024128406f927e0392016c01700ba023c128808f008624cc082804712d201144a6805b00ba00b40df80dd12ce03c475b892500de175c53d820912dd03c6022894d011e010c49988e1040630340ff40dd808a25340df802d008624cc082804712d2075c19180dd11c227e41018b2b0b6a30341ba85c1124a25d46c181471279037606e8925011e3ada06ec0431266011c4b4805b00b2017402f8b1906d237c2047c04712d2010c499805b00b2017402f808f124a03744fc890114f62c641b48df112cd037612d80431266023c49280050bae18cc0158105008e25a4022894d003229e44bc80dd129633d44b380f109460bda078c0171eb1037612d80431266023c49280050bae17b40158105008e25a4022894d00b601740eb81bf0312065c0cd820917a62384251896f064637e44b3408f84b6010c499810501b6255c0238969008a253400c805f04d6252c07880dd11c2080c0cb85e90bd60c8c2e189671b96023a06ec04302f60372078c17b008627e406ec143133d036e0228043126609540d9825f01b603c449240db850e238401481b3008e25a400c805f01f6252455780db06520c8c4bc8967060233d46e083691296128c6ac810a81b706cc0228043129a24cc08380dd01b60b6449e814512bd03ee47081b3008a010c12a894d038624cc083805b03ae054409d895f127a036c4bb80fb0bba0b5c0008bf7091612244b7897106623482143c14f02b60a1c4a4431785ae0002143c2d912bd06ce0d9825f84b6005c02e8eb7124a097c128c1a9129506ce0218933008a25340d982510c262c02128c04712d225bc19280450086095435f893312ee102c4b8894d0386041c0eb820917a625242448705079a0f4c1e886fd0e0e35ac37d41ff9d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc0dc818f05de13f21e3ccfd04a50eee10f8dfc86a7280c52a8c5707560e1c72542c58046365a0b8c8e911c205c447c4237888a08da160c1eb05623a7215bc1110b8d079e31388ca805b128c21281a1005a212c3fd82b70a0e095c2b8812d191d00b63fd8829084a003446087a7058206542b8802c8343013c46040778c561ef2027c20d001b00343a088bf00ee161c03f8bad0cc20b1c62a81790d0e2252006c04f001a06843cf88b50fe638ec41041a1858e2d72027c1a100ee0034162879f116a0904291858700fe0d4c09582a903ce013c6f6817886a70d4c221868b11250d4e162859d0a3a05e45d683bb0cc20d4a006c00d0b0e01fa006c00d0f4e0cdc00684a30a76393c0f9807708e60b141548ded025605e41dd83cf0b620d4a006c077001a0f1c74b8178878f11cc1dd875c87830d5c650400d8b0e00320f4c1e910710e0624283808777111403f43b987d20bda1d8c03507d2027439a8b6f0f650e06240809881f704ac0bd816f1282259465483ab01f50db62238428866f14ec120833686ab0b4451a4353885a0d440bc4237879e2ef432d8be8842f221c69b419982ea21ea0bcc2370137084c438852301361f7c3588d02813720544388217105e084c0cc886301f208445cd86bb0bc61adc327852319363a24095820b0bca33743e48179080a2f3c0be817f06a60d5404d84130b9e0c9c32a41998332084a1acced90939066629d8199066d041e0c088cb0a3e18a42b18106867b031c5a542138f12084c3dc887110d614b42d386b90bfa2d0c40a429385862f52109c213046f0cf4437421384261f7c43582bd0ade1e24287868510e1084e11b882f042621bc10b88708427084c149886c867b05d4438429388b63aa211bce89042721c410981f310c6082c202886b10da14a40ba85a30d6a1aec1618c75174e178c0b2812b1ac620546a88de306a603e42078c1102f6217c0bc869b07ca290a109c82f10e2084c0ba886e842f08dc5a385ab042d08de35a85a310d5085e149878884273c3c10541a789b6069c25b420b80ee229400a838080ef005441f88a500ee0b243f7879b1a7e2fcc35e85a3113d01de10588a300ee166a105c015107e16141ac88a480ef005441f88a500ee082c451845d10ca1e6c27283b08417110c00a8cb680ef110c4528077114201fc00a883f06b21d74629886480ef229400a883f0b320d6200ac0150426085c2cc833c802b085c3df879b03d2228c11b801504161fbc2b782c1077201da105c24910ca1e6c28782170f7e07a41098235057e237c4528b450e7e2cec35c868106da082a00ac8a3042e1efc03f801511490ee60c981951ab2227211bc8a3042e1efc3cd88a1046e084c78843b18b3222821d7c23b066d0cf63df879b046a0cda10bc213075e228410b8c6500fe229462a8b450a46219435c83cf0cea1ccc3cd4217867a085a1d7c2170e820cf65f888a2842f229440e81f3042e01fc2c388a3067a3b6a10bc1811cf61fbc63a812b1bc6223a109c2c711460b0c1f388a4836319ec2fe85350a5207a40d884c3179a085c109830b098a025c1198e370aad0e4e2b78594867b161419e838186b220fa19ec81d0b0a07cc3cd82bf0702169c75086b70d6a15842b1860d0c9e16ac44f888f01f22f8420984bd061a1c2c43e88a11be6309c19e43818a52227a19ec33d11450d664518d8b0d462d1435a8b4705261e6a19ecc11197a219202bc62500ad0cde12580008647064c13241a1858a2d72004c009034109e6004827882530024094419d80120672187c00907750c0e0048c46860300245bd42f780122332048c00901210ba600488c2856b002475542b380120d62147c00917490a1e0048cf884f700241f041e580120792136c0091075097e00482b484ab00243034035801200d2128c0091805069600481a4848700241f5421580122fd20fdc009175504060048888818300245c7406d80122d6a02fc0091705017600489ee80b700245b6405980121a42023c0090d4d010e00488fc804f00240134041801201b200cc5231a5d005e5cd8868801f13fc76b40098e46005c00780090082010c080800f0082010c49880170012124c023804300322c7a022c51d033500c675481590b31005e004805b1a6e003c121401583022f6a009cc0914a5003e0098015001e00c4221800900b2017c74a8ea90a3a100a00ac031001e004c09b8d0680271c3c00a874b0062110c0958013002e2fcc35e80450a3a01742d1875f03361b6202ec1fb00250116009800f001207ec47f40158062110c79880138e9604ac6e386dd052e2fcc35e85a30ec1003e0188443002a003c0098008801f1c8c018812b0e960024007813700ba0f941ee80450eaa1d8c060871c80bb003c09b812b0e3e1d2c2d086b90cea01743a5852f00120f0c2718353069e1c641f787530a86090436b405d8e96168435a8ba700120f0c6b18d450ea1003e3a5812b001e017410a87110e42168435a8b47052e1b7210ac2510e950176607800f80b6016402e805f001d005e66182970d89005600a81370012122c0208043002d0056018805b00b2017402f800f042a00242458443002a1d0c022c0450e4d085600483dd08e1005602d8059002a0b1c7708e97142d07ee754814d0b3100c6018800900b601646e881fb0082010c01884351e8907ee018812b03f6) (ReplayFast.packedGroup 6 0x15602489cd005e261c06b810301ca176c32c802b159a015420e402b805601b4517806f00922734017898700762a6c0b689ff15823d94000809d0f5201b45178049139a05b44ff807115922b5454d832506562b146c88ac2813b07040e38a7d14ea298a036c0fd0055012e09e891080572b540578ac900922734017898701ae040c036809d0056359c09e895f122206dc025402b813a01b40578ac900922734017898701ae040c0158a2f153637f46368001076a039456285d7041207040e38a7d03a6298a04ec049139a27fc04e816d145d02764ff806d015e2b240938049139a00bc4c380d7020600ec0b9895f19a6331c5fb8b4112220ed40008ab101722b140e68f5480db043408980bd015e2b2406f809d00d9044e08980bd817a36c44af802f130e01244e68f5b1a260004064823d162a2442089c049153502f60578ac9017a3e14517410d821a3e140578ac900922734017898701ae040c01d85b9064a3134562410d815e2b2451780bd00922734017898701ae00ec775832506562b1459f8ac281bf01244e68a2f15822a6c0b689ff1eca000463d822914fa070456a8d93158a317c1cd80bd005e261c081802b0302269c3e585790a7902be1a280af13fe01244e68173073a2b52057cd3900e3012454d8e0715a900be01780711592034408f8dd115a901c60178049139a037c4ff8071018605cc4af407180e2257c06f89ff009205cc4e64071815e037c4ff83c3005e054c56a8489029e19944888ac30732246403880b9065636e443185c1005e12240a789110052047c02489cd007603d42da81bd17ee2d04020800106922802057c02f02a602bc5668331122202e456983730786302c06f89ff1b6a172432683d5073601244e6803b005204242e185b713fe00bc02489cd02e6257c663806d958226f4114806d000103f62448ad481bf04ec01740d5827a27fa057c14f005d022e2988ac2805f01244e68a2f00f200bc5668ad50092273451781050076037c0a38ad30286244405a8a9b1582381c7b28ac900020cc41b982dd15620efc5318565187900be5178049139a01e40458ac315aa00bc2438ac9145e01bc2408049139a041401d8143122207d4014825b0aee2ac41e8857304de2b5c5b1833314fa16ec30a8b00811728bc02489cd01aa2b54017848715921204569836f065628bc0378049139a041401d891102ce037c54d8ac11eca000416e8ab11eae0efc56b8565039e2caa017c049139a28bc045802f0aee2ac2017ca2f01fa2b2405e8ad3015e048c02489cd020a00ec211857300ca0c841a0833b15ae2b0c56281d1005e0dbc72b82ef15360e6c62f816681fb048c07e40af824628bc0578ad308f22b2407ec345084503560a18078815f28bc02489cd0117051c03cc16d13fd01be05e8ac9016a02bc037891112be0f7466c406f817602d40578a951222257c66c8d7f06fe0e2c112406d838229f2024c04915a9012e0a08ad28093012c6ae8ab102de27fc02484891eda261c0868c4d158a00fc7118ac900de01b4045891080df2ac40e181cd039229f40c58a9480db28945168ac28093012c0368049122202e4037404980da01e40248ac480f3012c08c8dcf01fa257c01180b3065101260248ac300963574558816f02ae053c4ff8987159a2b4c08a85ef00df01bc564404980963574558816f00da055c0a789ff130e03645668049152a38042ed8659023201bc5648c0b01660bd44af8ad706862d42037c48b192d01264c3804900a225b405f895f159201e41d58eac80db2b34025806d1222053c0b789ff130e03646ae8ab1022a0354562803f064e16e40e681c907a22a545318ac31b1a128c03740d582de27fc06c804b0192357455881150232373c1e981d70b7206f40e88b2115ad01b66ae8ab1159a04540b789ff009604640368ac507a603f408b802301aa261c6788ac903720dc456183cd07a216e2036cd5d15622b3408a8327005200fc0368bd30bae05bc4ff8cf3022e261a036c16f13fe01c46ae8ab1009604640e681d107a22a5456b811300da2b220b7cf6f0095044e50e8ac2809735745da89ff156228bc02584731952312c566847715a60c4c1ed8117130e05846bd838903ae0b7454a85f315ae07446b8404b9aba0f845628a2f07b62ac4088816f159a0f4c16283b51b220ea4674811715862b244888113009616a2162c3e1158a05bc56683d3145e0f6c0eb8117022505be1f08ac51b3227fc19d8a2f02de2e24162895e87c328bc1f08d9913fe3574558816f1712257c560801b0dc60b7400043e1822e2b341938a2f007e0f6c6ae8113930e044c56643d1956207241e84113945e00ac55882dd152a044c6008ab10386072453e818b8316298a1e8c3d114c50f6e05e80b5015e2b244888d7b12bd0f4e19881b5065333c45644313864e06d45628cf115a902965618d6d00762b5c561840b02120ca431d83d3152a0ca401483130dce12f4264839b14fa32fc05280ad12bd0f4e1948029016e073c65f43d19562070c0e88a7d146e2b5a1e6c03f03ae3644562439d8102257a1c2c537044a1552175c14113fd06d6193832d158a0bac561418b831606d456042ef817a0c942db8e571a4a0e744af41df821e00ac1988f5e8373254467940cd83be12c46fb8cf480b7076c02d4007870a0cfc066800709da35e20c7c2eb074e)) (q (ReplayFast.packedGroup 6 0x220c69484431d5200241248179069e15fc0238071117212842ad857b0842107c15a87c50f4a2d1428885330d71011e2218ea90012225c02388b880e3110c75480091172225c038804787ca220c186852b008e2302038c4431d520024460800908863aa441388b9054e1ae403886790f8a06c43d24071849205e4038820b06a2110c7548009112e209c15386b5174e358c0958b470d6e1ae445c85290b0233542508537021a1e9445985110ca21cec26b88491e321fe2038c00908863aa44608169110622e42948897061a011c33c85a10d7219ec25f84c50269011e1248179069e0f0c32140098012357412481790892082c221816900e2059c1fa83f705ee039418e80470aea3b0c059843f026e0b3c5748add13a627dc4c5404787ea0fdc17b8443049205e4224820b01ca3aa45cc854f00b20c041038047087e083c0b14047826e10dc10c8ccf05962afa004c16707ea0fdc221824902f211241058169022a2e642bd8421090e011c69c80d504a210ec0048e65145504560b383f503161a5c221824902f21124105816902ce04541fa824917320ad4210857a822b09240bc84490416110c0b7824902f21124105844302d2059c1fa818b0a6e36bc04e831d09be152c09c804709f60d9c1038b731b9a251c08a418b850e137c716416782ce137426f82870ae602f20b3c071088609240bc8449041613dc2ad818b0af610fc210841f026e0ad40b3418b8886156c038824902f21124105813502ce35043e14167859a2bca09ccd1d05e210fc0f880c0810712741a5828680e3020c22184c502ce13dc12481790892082c0b4813502720c7459f8071087e04f448c41358ab6078476a84f702d214dc123805f050e377c21f8261026a04fc09d8cb3045904e626281670ab6020c13f8233088613dc12481790892082c0b4843f0892082c09b8c6d05aa03f443f8819106e183c3dd4083898a059c2ad8233088613dc12481790892082c0b4857b087e108420f81390256318409b82b50106062c5f986bd1c99062e16880fd103220dc5c587ba82cf131412481790892082c22183f707ea062c210848700ba09440b3843903aa076c54940e587ee121c09480e48317110c12481790892082c0b483f5063a0fdc1e184c50af60bdc0598d5d0316226444288bb10521fec1a7852b061a3304308839e8317063c0ce818b104603dc3fa419d903203dc3f3418b869e0c340c5418f903603dc3f6418b9a8a26444ee8b0501ae0cd46e2416f82ce15ea0b4c3e50a6a119c61f89811c821d1c18d41678ab63b0c7b44127853e267a059c12106023994059411582c6045c4cf41139ea2156a086cd5903ba308c6d78ec101a60fd46458d6505ee320a07ec26912c9039621080351d86028421c40d58aee02842438421049207ec06a8d3914d5035669c8ea90a9e1524501843101aa037e0b18117126103560a28d9919fa289c16540b39d8610fa050cc6f091e09e44608455091e09e42468481083e108420a80b3112e335405084c50bf6035445c40a18ab613dc00182b5077a03144db80a081ab2d44294840d0b223c82059c20b091e09e422180b3110502f624e8381093502ce5c88405112d018e03080630886304404982b305d2145c6868552815f02fc05b891c815b0bcc1e18bd88157101427386a30b2613842718c84811b092c04640a585962924005409d9a963a342ad408b94ba266455940839176212c3d3882903de1f1a036c29d00d901e60f1803504a501c6032806b08aa017a037ca4d07f101b6150830280ab12cc0d7405182c223c40b5404b862a0c3a024c41f09b215ea01bce0f0c9100be1d68d7e805726d4534840b14cd002e005802b145e0f6c56a402b801602ac0158acd009227340178ad508162b14025895f1b26373c01b404b80562b3402489cd005e102c5628ad5001602cc70a8ac8805f002c02489cd005e257c056817301aa2442017c00b005e379c09e891101722b241d58ad4805f002c028802b159a00bc4c389ff15aa00dc0ab8ce90756302c6cd4037801600bc4888169017202dc2428ac906a62a52005c02b00aa002c6058c4b006e257c02489cd02e60baa005c03700922a6c0368ac50672002c02a847301a20fec1b4803712be01244e6802f130e035c08180e502e6175c4ff85c51baa012a036c02b159a01244e6840b064e00bc1728986801700dc024802b159a27340378ac508160e6c017898700e22a6c06880d7020600ec2dc806d1586002c373407180562b341938ac500df0e9456a4037806e2b52036c33f010500de02a847300562b3401b832106620204564403780aa00ac0378ac500e22b246258c0b0282030c4ff8157122201e4036802f130e01244e68037010706f41e88125008101e60618d0b00a901c60158acd0092273423983ab19d20204488833f068e0292037c055005601244e6806f145e312c703807880df01541da84730186373c37f8ead0766244466389ff010601bc19c808080df01540158ac9181601b413384fd071a36f2036c049139a00bc4c3810315860dc40dc405580aa00ac5668049139a00bc4c380d702061a840728331065a0cd419381b50ba22b245618ad7158a12bc2ee83a7182a063c53e827715822ac419e819d153501560158acd00922734017898701ae040c01d8ad508162b1407285d700aa36846c7808b1591) (q (ReplayFast.packedGroup 6 0x3b1c69f41c38376095c15d823303022dfa0ddc2bb108e09040058001037602a442d41bb965232040ac814d037606fe053899e837739440088b9683731a1c10541b789522f945cd41a39d52118c01984d51846068c68a8341144506d67638e2683630034425416f82ea20d20adc11d02dd00ce0198ee11dbe10942c281a117be313c7708edf006610942c281a1001a1f443bc8c6f108e38ec406403384163774019845302b604fc2cd415b88a62e52019c453172a3b7c22981b1036a05d40dc8edf08a606c40da81b71d4e00cc0ad8467037604ac1e189a5000236ec120879f17361ae435a8675168e3b2c6618eb8837705d409581b91d1a2c440b582ad0572211c12b8a8b0a5e1e5c311829b111506e605e8e8b0b36052448c415b88a63172019c033121e05145e4403388a63cc40198edf036a119c0ba81b91cca166c21f815b03760c644cf41bb85da24620dcc12306b106de75384531e621f442298f311d5206d40ba876b09ca1fda0dac45318c506c62298f311d4e3b7c10641ad8a52148c45b419d89aa0284038418f929e13ac347418b855a313a022c4e5008a05d20b7cb6102c7045c0b1416997f62d1201cc0390359059e224842a82c31494751413984fe0ab416c87ac826b0cc4707411585fa03b6669821b01da33a2089cd1d0d5a347a076cdf319b103a61e78876808f0aac0a482a2806f00dc023855b191200dc02380e90ab2145c4be82a9026e02f463584650eda01fa074c037008e25f474182a2808f00dc02382a909f23b54760818d0aea09ba023c0e9006e03b40a38113006a135412382d30546063413785791eae011a089c0e9026e051c06a8c6b006e3b5427b82a305a6091c785805f18223ad2086c0d5018a334455682a281d309d407482a903e60e440b040e984ea00dc07482a309f23b040c640e981d209c401b80bd1ba631e47b28de8816302c459940f581ea0e3a084c46b07ca11c207ac95d146503be09d8b6903ba09c201bc03701cb0a340768270806f00dc14580e509be15ea01bc1fb05d216640728d37006e0a92072c0e501d315dc13840e58246039406a826c81cb15dc1378b630ae6039409183451ea60aa474182d3045e31fc1f2842281cb0a8c63885770ae609bc05d8f5281ab078430140bb81a63552059c98d04c6299204cc0350ab5020e1cc800480e3000c2bd405395462b3c16b8ab6809b049436a4047828e024201bc037012100e67b7811702d500de09b846480630484732402f9e8a3d94577402b8d5a1272002c91902f1000e0028003005e04940c28035001209246ef8c730daa33242ad8d590922122c18e8e8d15f62c1c4f28b1b094a35b2002c003005e04940c28035051607ec2ad800508aa04d466381bb05a600e2002c02f024a061401a828b03f63b542ad8cc9000600ac23884950282056463a8b6b19660b3c0028cc712c5001629b822d021a00747084003805e04940c280350056002412484730a760e6c1f28c270ab613dc0898059064200c476780030696336410f822107020c1c01182e7194603546ef825b12262b8405c83d90c921754603800513261bb44c74031805e33240178125030a00d41f2855b03c201641bc83210a6a044c76a8c2707360024239853b009a0e041da803100a600dc02382ce806f14ec09e813f04c206bc01b4053846225845bc813d027e00da026c02f024a061401a83e50ab60164190811309ee00ac23983bd044226245738ddf021e096c074404798ea31ca018c031024a011c639826118ea0b3a023c2ad046225845bc8b6918e2292201cc02f024a07840fd8ed500b23d447068230805f15d405e83f707ea00ac01781e11836026401c80091e8900e605e82490132081c7038e66805f02f41038099005600e47038d5d00123d4c7618379017a092423988d5132a01345238a1b149e26bc0e780d7183228e404e80470a2623dc1c2802e809b002458e8009049211cc5088d7d009a05b44f3404d9286073c05d804715f900e601583791aba02640048b250132002401c81cf0396071452b8b6314e500e6004809911aa081c05e824908e600e448b80471c2a026448b88d508e623bc1978c011639011e29d8dbd013a23bc25189c309a500e646a8a470072286c4a2833501623002015c0090492048401580bd07ee0fd412a81fb05ee0c040ee8099022e35640778e65013a006c48386c7012a0f944c083b50ab60784041402b8242054c363803502a200c409d8249029e045c00484730a760a941bc82cf008e156c77984f700b231cc21f83211a8609ac238839b006e25841da8e9f007a0d2c18382e701aa2b8448980b900e20f6402986490c8e301c2e0802b0406072c0268a0e805700ac20d8a6880e32b8448980b9016601c453440d591ce276c4ef89e7137202e425e831081672b84489820301721dd460f80f501e606fa038c109183e07fc32b403794be2b1c5688acb1392243405c83d9039600da023c13b054a00241fa848b05ee2924567400988863aa400488c1008e01c42218ea9001222e4250824902f215fc29480b3184e05a4459820b0a120d4406a855b0af6108420f87a5056a2ce43e240d588863aa40048897016605a4105824902f2309c459850919aa22e429480470942131426e84df050e02f402f8415081a1e9418587350f8a07a45a240b388863aa400488b9112e) (ReplayFast.packedGroup 6 0xdcc05c85731b6a2c9c2e483331d6107be244849300ba07bc06a82a5008907be2b9891e836f344c2478489164501de03b81b683c7078c03f41ed859e3c2c169406387c60ee2006c00d00c50146006805083d300346c241e7801a3a620f1c00d162507560068a48839b00346ed41cb801a23c20e3c00d10b9070e0068c10837700343a641b9801a23020dbc00d10a506d600687b68363003416541ad801a1f320d1c00d1015068600687fe833f0034400419b801a1dba0ccc00d08c906560068782831700344134175801a22f206fc00d0ff102b600687a4814b0034424408d97a20aaa03bc00d1d3501ce2048e8e809f28244758a06808f00345254039849229c429b851703e62f141ae80390aa60e642ac8093008e0254771804f0552040409e8191006e308c6a6404f94e22aac2368399053e055443c40398a2e14dc0f98aab049229c41b48d01009e0cf42368039053e037c14f8a7108da0fcc7b9891a807307cc15480391bd2274409d892312ee27ac4cb800b15763754662872e809f07cc29b8aab049229c42348af0808b00340524033801a348a00bcb2308a22c5a007c08d001b0114105800f002e01dc0198ded001900ce007801700660036022800d0ef238243b54033808a30ec006877902f208dc3d140178f4e003e007801703160114019807f0416013c61d88be802f003c0c58291008a00cc2c2807f0416068401680170ff5003e007804504163c1c022800d1079013e1588072801f003c0ba804f032a096c01680ac832b096c0d188b4809f05d412d8077001e011402781950946314c5ae8791058e06ea0cac0ad06a2111428186870cbe22fc2fb8641079e067c1bb84e90a420bcc3d884bb05760c8a0bac077001e314c05681790d0e198c5f981750592062c11b81110b321e8a0c5c045036105d6343866317e60114006876b0fa204461588e6e80e70a640f34017834606ea007c077001e01cc05681a31c3605d400b83ff0d0d01ce00789d7088637b40ba82c9008a166410581ad084d003e03b800f1d2e01cc0ba400f801e01dc0c58b45008a1ad45d381111bda06e40ba41118d6a2e9c02287670fa6101462d817508c6315475481110fb1062e03b8b450d6a2e9c056840518b605d40c58c54815b0114105400f8afe011400782af04ae20145a286b5168e34fc3cf8a59080a082a007c077001e01ce022820b080a324462d400f80ee05d40ca84631d2e3aa403981990336211c202851d17361ae433b8675108a15c46a7800f036e34cc05687768337101475480730a7e11d40cd85a70d7219d40da8ea30ee106d6754884683373aa42918846833301dc0ba8195080a3a5c2318ea900e614fc28e859d08fa06642918812833301dc642834d0332332a039c79f00e6215a0ccc41508c6147403b804500660f0c1cb815508d6131a0cac4630a3a011474b8ea90b3a1df4088884c807f00fc01d8412831f11ac52941398f5a288409c82dd152105be16087a081d3160c29281eb031d011662c845b1d52011475380e900660fe4167846f15c503a6019804501d23ccc3ee8ea7105a071c1e240e98f2a03a43c383cb0f1d01d61698ca1059d011622d804480df0d8421f4045808a3a9c0378f310ece3aa401987d50fb61f64120850501520064156862d0f9d0116798804500de1daa022cea905623a9c037803300ea090402287fb05920b3c0b2816f1056354c462416f806606045488bf9145101d603782b11d4e01d440488c70592209416781651aa501d615881b5104901be22d8ea91d4e01d462985970b36066427884f502de04ac09f814900de330c30e8bf30c1a1af44128cc1168a231a037cc8104b600cc3c0885110ae06040ca8a5306aa271415c8a151ad201ba0b7c45b172901d61b0845b00ea05bc019819b0f5e38f464088ce83370d8403a816f04ae070c3d3416f84ae0abc22d8295025610fa03bc03300fd01d603a8ea702de01dc3c2416f8066215203bc2bb06c201dc33a86771d4e05bc42240759d4e00cc0cd8e3b00ea20420cdcea70ef62e6c35b860d19821dc20b7cea70f0a0904019885508b612a4290885b1d463b3428c8c51078605bc1ad8149087d044615680a880eb0aec054407380e6148c5cd86b90cea3a8c03a8033079e01fa03acc5502f101ce29182ad00e601d44108e3b1c42201c16387d680eb2e6c35e85af0d6a2d1c35c86750bee01cc16482c30eb2036c42c407383360ab412085050a46073412d807300ea149c6af81ed0666072c5db86850a3e134408886670c2e0a2203ac2ad0336073412d855f00e6090428285230afe169c36786b90d7a17dc33a867f0b5e39241328ea300ea0dac16f82e30172072c15b407384821414291857f0e161bbc5cd82850d721adc5c285f70cea18342af8563040a3924751827d01721b04039893b1a21074e600840e839b0ab4282852318f9066e0cd81eb055a14140e6885910861a1442241cd83360ab416180a90482141429185a70d9e1ae435e85f70cea16bc1028ea305c60b7c199817d02fe042c4108281100e1bcc5c285611802103c3fe419b855a0b1c3cf80330152213c2728c4f10ea082c28e84570335070e7738c25119506ee12d81bb148231520ddc0330376070c6408b5d02b20734120800117ce05e41e78d18839b22fc69f8bf30d7a21a20e1c1bb0386000412088d9038f)))) (q (q (ReplayFast.packedGroup 6 0x2e7442382c3193616ac1018213025604bc0998c4300fe117c4588cad01ca069428d8ebd09b6197402082431102024c5e3407780ee082c412889502ea026c03f8d410fee03dc45f409b82ea005400582c30fee33043048f3880ef225441282cf00ee082c0ba80f9040e27540ff8279176a39b47694077859e01fc412889501f2081c4ea8af1146a2ed423780fb1409016651a815915dd01364698048808f35bc5bb83948077048c6024037827e002c018c03b055a00c40238a3505b22ad4026814b028600dc02c8eaf01c209d470b80ed05f101660f0813118ee045417c404d855a011c026816b006e28d400a818115e20e0403b404d808e28d448a80b505b22ad4018825b007603ac1358a651c8e01341908059077629fc12685e9020a275202ccc7705f1013609081e1106615aa023c13b006e011a018c03102760132018ca3505b22ad4018804d83aa00de4c6803b055a298401b804d156a0b6412e8a35027a00ec00a8b551c8e066a026c2ad007600dc530801503c206a404d819b1c8e032c03d86731376145c0808bc4806f08cc1388c711cfa3d4401b403b800200ec48a8201055a242c51a8015009a2bc4239838109162bbc57283731bc2355c2e4404d800200ec48a80b7005203cc156890b146a0164575812516ca27440618ae503ae259405885c30b7e17242e085cb0c9a01341cd80fd017e077c09a898d1b56275205fc1cf1a1e2bca026c33103ae000405b802919d608ec11c83d703be04d46ae8373040900ee07982ad121628d409280dd009a096c156890b146a03cc000801508e6032402c8aeb024a053c4c68157027a043c5778a051ce203642ed8625089e2bc46ae848b13aa2b9401d80bf06de368456d81cf03ca2bca026c01501be03cc156890b146a053c026809a81e70c5c55a40f195ea1632057c2f91b3203c204bc0f502a101666c0805903ba04e202cc103059e360420f857900b2040c1698379012e055409e82a4812f0a1c0de82111992124c2ad848902f600040578b27012e1b844f5891f14de0ccc0794139883e0a1a081cd8109122bc2079c82501e617c207ac8e306ea0dbc47240e781a2039a077ca8712ee27ac4cb8b2714622c5c58581c5020618fa073c0cf018625ea066c155005d02ce0048ab900020b745288183030a00d471640ab80122c8a04dc0b30015025e78e84870912291202ec19903862c8a024c0e700ba1e9c024818100fe00543cc80ab08aa16943c981690d6e1ad432785ab012e09243d18e2b120615843b58293019a026a073c0150f4e01240c0807f168a1ad42d58c430f3e1adc32786b90cf605f40bf86cd0da21e6405587930f421dcc1d0819d03b20c3407c87a30822132c60040cd82da104c18687a0815701240c0807f00ba11543d38b491cda04ac04dcdc70ef1025e2978455002a05e46f58393069e00243b587a3052626c40b7877880931e9c02e8015012e11545a286b50d7a16ac2d78c4305c21e7c13f809b087e13cc3b980f701560b3c02281a7146a012414340ab9a821daa04dc12b026e186c3bc40978f4e017404b877301361dfc0958de31b8e1dea04dc44304b21de204bc05d026e0a9416187a70ee603dc3b5405f85ba097c000405d84161e9c00a8c4f0ef201743d18e2b0ade06dc3b5405d8096002400a80ab0f31012e03f820b002a080c35a8b450f4d010e33186af06d900f600a8cb10d5e16bc79c402f802a002a012c1b7002b1bc400a8047055a326c15f82bd043e00941b480e5014e00cc2358b2313d605040a58147031e248c4cb81051972035c66280e6802b011c64d812b057e1e9c0238025043e0afc0178015089219b2017c78b19ba1e32012c2ad008e1bc401282bd007a09e40fb820f14a231dc16d8c9b005e000201ec2ad007a03940c2813903e631d40538141027604f407789e9132a0f1c49080410076040c0008321016e2cd465981c1150900f601b813918e207cc1308c74804b0af415f876b004a0ab402384430136326c072803d0f5609bc09d84990486076c4fa403d8516090c24c818500ba010a012c047055a012c64d812b03e6039400485890b16110c15f802504e209d4145809b048600f409e809300bd00f60c9816b1a1a0e640bd82871dfe0bcc0668dff05fe08bc3cf8097095a19c42f08176804b011c156804b01ca0024012809b0516326c09d82430aee00aa012c047055a326c0a1813b025e04cc07280a703e6110c10f82bf04de026c01281db134d00961b4826f048634341cc80cd034a06ac5bc8d6f08e215f4012803d16ea043472d832111da23d44f687eb1655012e156804701ca110c09c80f503ee012c73c41f7825e38fa025c4f5043e012c0d3809b070611c2025c04703f207dc01384f909ea110c10f804b01360fc4049828e8137087c02380150892026a025c04108e21acc13d804a827306140c18c9b1cf204cc0978b6901de13d40fb8027008206ac26c82fb096903d6004824b008e110c1568c9b05a604e463c8499100603d210fc047055a3a92107c9f314a1083609b81988413191404a420781f21d6a102c97f02a627a2101cba70b560db20ffcebb01e107ee0788cc91c3d07be1618036833b00246118d59033a13545be8b63161106de161800a82a3277c2ae89d8817302e40c28b588173053c689813b02a206dc244849308e607bc58b89231426) (ReplayFast.packedGroup 6 0xac017803f033223ea01fc0fb19b20d8c0eb402f81f60312015c0a10931006e007802501f6073c01481ef08d6052c00480a102f23a2c00d815b11e6025c0fa816d053e013a00dc0fb039e3a2c66c801b0266272c04f401b82f224ac5c481170036395404f4029805212246c04029801e00940208d13014201e2012c00f005211c40158b591b0200946cc811d04123812015c471001202845764029801e00a400480a108e22c8a014cca9001e11a46c08b591c0600bc49880f9014608ac1148084804b268462f808e8033003c090816b01ee03ec0fc80bb039d004607a841f00e1003e01f80ad004a0904014800f0a461c0426285a70d7219d475183c3000215ec01581e10111003e120803f0032003c000804d01e6023415680a700223a24086846b1bd100a600c804d004a148c01f80af0b4e1adc327841500320ab415d8e330052067c0d68bcf034100a60578ca90842006471980250a46169c35c86751d460f0c1208001021a02dc06a8de9031e0e0423880290afa05c41b98178809b06dc008403f8092004400a81b7003300942918019009a009400c80ad0a46169c35e85af0d6a2d1c35b864f0d7219d42fb8ee701b615a401f81ba8033029402b8025002a02a428282410a461c046098e2b03a2158400c8bc10e121c3441e880d066605f40bf81d280af01240ca4025818e06e400a802500160b0c024807f020e212a012c1b9018e009407183690372012412080150a02015c2c986ab0d461abc2fb867516ae16bc4258749080e07ac14b8c0f05be0b8c1328e49110a05f40e481610792142a02bc0e308be0da40dc8049048211cc00a884b0e8a1d240f58057110a303c105812d02221a2430f88b50bee146c72480871cbd015e120801511a218a4171817f02fa0b7c34785010a4a065c0b083c90216015c22640e38372012400a8501018e05e401280e3181e212c442834f01d1038e0dc85010416059c42540c7818e004402440c7802206d2057c2411a2a2d645eb8000813f15cc064402785a6089c114809f01c6064401340ab838a110204ac57b04e604840c681dc811b375c0444079891202aa032c127015d001622a80051a820192035ca51189228440b68cd902c627a2032c009119100160028455012a303c0228137011a01c40048489090e31244de80c8800b15cc0028455093a043c22a8003016500a67a28b61189100160328137012a303c2458489090a019409e813b000a2df47b782cf15de26344ea8aeb15be00a45724065812a12142458065018e03bc0058e3303aa059404a848b090a01940638c0f01de38cc0028ce9059e387a032c095090a122c032806b01de38cc03c40ef82aa0012035c065012a12142458f7715b62b94577836f02f101960358065012a122460783430af6357478a81b3188a3ddc70f40c79cb23c5204ac0951c6639d204ac095181e094400e8ead004204fc651891a812b094400e8455181e03bc04a80c7093103be6f4845504a200845c4849681cf33444cf40d783ca03d40d340cf83621302062cb3f076e05d46d240b9830600d403840b781aa0222047c46b160501d623581c3033225ca018c46f1605004e018807503ee125c09482cf14760a7c009407580ea023c6f48b23074610e40e1408f80ea28ec045c20d059d01e60ea800a80eb15dc1ab8079070e01d203cca3b193e0242018c2cf01c2274407285771476327c1068090805f06640e18bfe8053035c2058475011d004619b8241000201140798c73016e01e45b08133005e327c0a48145027e28d448a898505f22bc40bf8029018a004474f819b1b26381c0458a7f125a299450c81890b6500be05b83370482000403c80f316c204ac639802f00160aec01881ad034608842178de3034101e602281f301e631cc155821d044630ac03c857b014e267c5fb8d39091202e420f837906be0c74077407981e601e406781be8083039c02040ab81560102059c0b30081018e031804083db07b402041ef83de0102007c53b001d00e601c804083f3310402040b78a7602da006c00d0081002600480408007000c020402b8a7600aa04cc099008101c603880408213042402040a18142010204ec09d008107de29d86ac83cb0ec402041df975e0102049c093008102d605a804083bb151c02041db90c201020ecc62f0081075e4bd8040839f3b0402041c589ee01020e0cb37008106f676780408357280c02041a98b2201020d3c2b5008106966958040833b3acc020407780ee0102008c53b0021066e29d8e50832729c4020418f8a7619ca0bbcf05008105d65f6804082e71cd4020416f984e01020b5cd59008100d601a804082d3271c0204151849e01020a7cbcb0081052e1248040828f26a402041439d22010209ccaab008104d66d780408263308c020412f97020102090c4d5008104561238040821f154402041058a9e0102081c54d008104062a2804081fb14dc02040fb8a6a010207cc517008103de289804081eb137402040f38a762ca2076c3e9008103ae1f1804081cb0f7c02040e187ca010206ec3f700810366122804081a70fb402040cb8ab20102064c55b008102fe4df89fb02e6254a05bc211075d0036004800c816b14d43a340b18586039204dc36505e1021672180848127034c76e40778a2e2232020c8bf104a01dc0ba801501ee2d1462787f70d6a)) (q (ReplayFast.packedGroup 6 0x52c05e800300e202cc0708b98800b052c0024001804a0034003802100fe00742cf8001001600646668022801700740248bbb0f8d000600780070b3e01fc010801d06c2328407b80230d462cb42d2800f000e000403f8021003a167c1b08ca101ee008c35785af03e604dc07d80150302002c0ac82ab003e0b84009827f0065000603f8021000e00740008027001e00040038021002e05e4286807f003a04dc5ea8bd1087a01ac15681d902f63c240aa80f70d4a02741e18082804f0b445774001800e000409b807f004200744644001801e001c1b0801700fe008400e843d000203ac040806b1bca27c2000c0070002005c03f8021003a01ac06680828003001c037800f000e005c0008115004e00a407b807f06123a2c03481870ed900a6007836101f6382c11286930181009e007800101b2001c09b8361002e01fc010801d01d604140d58219061205ac0168d9900b63a3a000c001001e03ac003801701f604d41844001801e001c00b802705e601fc010801d01f6032406584c519b603dc0008921094e30b45364027801e01ec59f8172802f003c07d8459002d007600780fb0886112c0bc8017827204bc0c9814302a2086c0f88f3b018201ba003c00700fe008400a800b0302082c22382cf00b1001e007807f004200540038181002e1cc42d782e3046604bc0bc844b196a32f200bc00f0042012c287800701f60e6c03f8181002a002c161820b19ca0f0c0e7801d001e00540c0850f19ca111c101866b17d60cc434086a3177e1aac32080430b5e00f461b8283002e1bdc37c828517fa1a1c0134021801e0084003802908d6051a014c02108d60172003c46d000d0086010802588de001a010c07f03720604006859f01be009473d818a801b01fc0c080291b020b3c578802103f60eac06189ad16ca054c0ac800c805301fc0c082cf1469008601b8a34802f05fc11f82e28027019c016806900fe004c01481e302f200bc00b80210eda294402f8ab88043019c016801300fe01a40148179005e078c00b8021061201840f4815d02be053401881b103e6044c0c087388063003c04a8f77173d008604880310042002a018c1f3041a0aa200bc1b9002a05ec286807f00161a941e1807f02b204fc00b877f08d500a600780f90782039409783571cc2008411289390052011c18f8157189500be2ba8013801e019c03f814f0af61a7414681250236004c064876d1062072c07389a28027003c08d8125029e078c030806900fe004c04880cf055a235c04080728027003c0a7804516be08340098081133d00b600780fb02d604c409081cf0af6322c031805480530d5c01c893880472c3c0784021802a071a00ec02d104100361388044800f001c01d8141001a246c01d800702b2054c0a0815715e226f45a08618801b0034003807f003a30840078ba102ae03240bb81a501ea0c140118ca2803b0034003800f003a05045d081a90882066200ec0070332003403f8831001e15cc6cc80aa801b001c007800d005e085a006c00d001e007406984011bd100760038199001a0074498808b0061007663f83190881003664b800d1aba15ec6b98a6a801b34e401d400780fe001c72288d7068a10046d18de8800f0034007807f000e325c0648573002d001e00e8021000e39d2010c07f002e006c73a401d842a00747568028801b003410a801d00422f8c07f802995e2329448d400d801e2c8c00680291ce900ee610807e80732cfc79340279bde32fa00fc0fb003e04d40978e8b033a32a401c803b1a2a108c091803f059e04dc2cf81af00820ed404d8026808332a451d403f803e00e401d857708d629aa01dcc0f0842038400d8cd7013100e607d801f026a04bc7458179195200e4607842101c2028400d803f03be24ac5b88dbe8073007c0978ca900ea3294654899e803f00ec68a803919a2007a01cc039028d00ee6078421083e006c0d382d0803f01046548d1516b201d41b081c1037a00ec19d831b003e272c0288065059d010665480e101ca04140d58d1500ea0d840498218807f067406480e1084500e6007812f1a2a11ac01c8357001e039407c80fb08b2076c5a681931e76396a01cc0e501f6073a019c0d70af5001e06880068053001c007801b005200ac0c3806916ca375c7848aad001e15ec081803302b23a1a019c00f01fa073c019817900fa0c2447d4033801e05a46e08038800f003c00d802900562d94003810f0af5001e007801b005200ac5b2857b0052003c00d802b16ca061c08c80690802085c01f8041023e02c409081011a9a38a45788033009a07f403b8007095601b2026c033001e04fc14e80bf06f608d401c81cc8083014c09f8a0c807f003c017c37d03da2bc2015c185017100a600d800f005201c400180bd04be0424535402980fe11ac6104025802a037c15d80ac8037003c012801b1a7236040a580a102de12240bc803f1d1623ea00dc01b004a003c0148d990056052c00480a101c205bc0bc8e8f1d16336456c402b88d6051c10681c315d900a600d800f1952268423580090142241200dc025001e00a400d80e101d603b4072802b1bea32a421181e702460a7c03d805080570094007801b01ca03b407580e1005200ac21181c3024604746c48bfe80570094007801b01c203940cc401b8052003c01280fb039e006c0a380b502f2) (q (ReplayFast.packedGroup 1 0x69c0134007801e0004038800701ba00d2003c001001e00ac05e40038002108400780010306052c05e800300e2001c0708b99070229aa003c001001e) (ReplayFast.packedGroup 0 0x1e00040028001001e000c0048011000e006c2bb80a10166))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20044 : (runProg 6 (evenMask 217) (s20044,get4 s20044 0) p20044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h47 h64 h78 h86 h96 h106 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s20044 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5395,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1090,(R Z7366 u31 31),Z1090,Z1090⟩,Z2081,Z3550⟩,⟨⟨(R u65 Z212 65),(R (R Z5713 u42 42) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1395 32),(R (R Z7617 u64 64) u128 128),(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2481,Z3800⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),Z6819,(R (R (R Z545 u79 79) u91 91) u107 107),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨(R Z1760 u106 106),(R (R Z7822 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2755 53),(R (R (R Z4330 u42 42) u91 91) u106 106)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z7077,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,Z1957,(R u57 (R u53 Z3122 53) 57),(R Z5111 u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5467 u42 42) u91 91) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1163,(R Z7435 u31 31),Z1163,Z1163⟩,(R u124 Z2287 124),Z3595⟩,⟨⟨(R Z328 u79 79),(R (R Z5764 u42 42) u106 106),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1487,(R (R Z7681 u64 64) u128 128),Z1487,Z1487⟩,(R u57 (R u53 Z2518 53) 57),Z3868⟩,⟨⟨(R u68 Z586 68),(R (R Z6880 u64 64) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1818,(R Z7849 u47 47),Z1818,Z1818⟩,(R u53 Z2807 53),Z4548⟩,⟨⟨Z892,(R Z7185 u47 47),Z892,Z892⟩,Z2004,(R (R (R Z3232 u47 47) u59 59) u64 64),(R (R (R (R Z5152 u42 42) u86 86) u106 106) u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5544 u42 42) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1197 32),Z7475,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R (R Z2347 u105 105) u125 125),Z3675⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5788 u42 42) u106 106) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1518,(R (R (R Z7740 u31 31) u64 64) u128 128),Z1518,Z1518⟩,(R Z2635 u59 59),(R (R Z3934 u42 42) u106 106)⟩,⟨⟨(R u78 Z682 78),Z6938,(R u78 Z682 78),(R u78 Z682 78)⟩,(R u68 Z1859 68),(R Z2881 u64 64),(R (R Z4582 u42 42) u106 106)⟩,⟨⟨(R u4 Z976 4),(R (R Z7237 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2029,Z3373,(R (R Z5270 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5662 u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1303,(R Z7528 u47 47),Z1303,Z1303⟩,(R u78 Z2390 78),Z3739⟩,⟨⟨(R u65 Z424 65),(R (R Z6730 u64 64) u128 128),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z7783 u31 31),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,(R u53 Z2721 53),Z4192⟩,⟨⟨(R u78 Z699 78),(R Z7005 u31 31),(R u78 Z699 78),(R u78 Z699 78)⟩,(R u117 Z1911 117),(R u57 Z2917 57),(R Z4704 u115 115)⟩,⟨⟨(R u68 Z1013 68),(R Z7280 u47 47),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2061,Z3460,Z5355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5414 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1099,Z7384,Z1099,Z1099⟩,(R u57 Z2102 57),Z3572⟩,⟨⟨(R Z249 u14 14),(R Z5737 u127 127),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1418 u60 60),(R Z7634 u31 31),(R Z1418 u60 60),(R Z1418 u60 60)⟩,Z2487,Z3809⟩,⟨⟨(R u4 Z555 4),(R (R Z6828 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1764 u106 106),(R (R Z7829 u64 64) u128 128),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2759 53),(R (R Z4381 u42 42) u106 106)⟩,⟨⟨(R u1 Z814 1),(R (R Z7142 u31 31) u47 47),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1965,Z3177,(R (R (R Z5128 u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R (R Z5472 u42 42) u91 91) u106 106) u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1172,(R Z7444 u31 31),Z1172,Z1172⟩,(R Z2316 u47 47),Z3615⟩,⟨⟨(R Z333 u79 79),(R (R (R Z5769 u42 42) u106 106) u115 115),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z7687 u64 64) u128 128),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,Z2582,Z3876⟩,⟨⟨(R u68 Z592 68),(R Z6908 u31 31),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u4 Z1828 4),(R u53 Z2817 53),(R (R Z4561 u42 42) u106 106)⟩,⟨⟨(R Z911 u86 86),Z7194,(R Z911 u86 86),(R Z911 u86 86)⟩,Z2010,Z3317,(R (R Z5163 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z5549 u42 42) u106 106),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z7480 u47 47),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,Z2356,Z3691⟩,⟨⟨(R u68 Z371 68),Z5821,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u78 Z1545 78),(R (R Z7758 u64 64) u128 128),(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2670,(R Z4136 u86 86)⟩,⟨⟨(R u78 Z686 78),(R (R Z6945 u64 64) u128 128),(R u78 Z686 78),(R u78 Z686 78)⟩,(R u68 Z1864 68),Z2895,(R (R (R Z4587 u42 42) u106 106) u127 127)⟩,⟨⟨(R u4 Z984 4),Z7253,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2036,Z3380,Z5296⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5666 u42 42) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1313,Z7557,Z1313,Z1313⟩,(R (R Z2449 u79 79) u107 107),Z3758⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z6763 u64 64) u128 128),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u1 Z1663 1),(R Z7789 u31 31),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2729 53),Z4260⟩,⟨⟨(R u78 Z703 78),(R (R Z7021 u64 64) u128 128),(R u78 Z703 78),(R u78 Z703 78)⟩,Z1924,(R u57 Z2928 57),(R Z5076 u86 86)⟩,⟨⟨(R u53 Z1027 53),(R (R Z7289 u64 64) u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2066,Z3489,Z5366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5424 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R (R Z7394 u64 64) u128 128),Z1129,Z1129⟩,(R (R Z2214 u47 47) u59 59),Z3579⟩,⟨⟨(R u78 Z263 78),(R (R (R Z5754 u42 42) u106 106) u107 107),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1447,(R Z7643 u31 31),Z1447,Z1447⟩,Z2495,Z3829⟩,⟨⟨(R u4 Z563 4),(R (R Z6847 u64 64) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1788,(R (R Z7836 u64 64) u128 128),Z1788,Z1788⟩,(R u53 Z2763 53),Z4416⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z7157 u64 64) u128 128),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1971,(R Z3181 u64 64),(R (R Z5137 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5525,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1181,(R Z7457 u31 31),Z1181,Z1181⟩,(R Z2321 u47 47),Z3635⟩,⟨⟨(R u4 Z340 4),(R (R Z5775 u42 42) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1502 32),(R (R Z7696 u64 64) u128 128),(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2602,Z3880⟩,⟨⟨(R u78 Z632 78),(R Z6914 u47 47),(R u78 Z632 78),(R u78 Z632 78)⟩,(R u4 Z1836 4),(R u53 Z2821 53),(R (R Z4566 u42 42) u106 106)⟩,⟨⟨Z935,(R Z7199 u47 47),Z935,Z935⟩,Z2016,Z3341,(R (R (R Z5186 u86 86) u115 115) u127 127)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5568,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1233 u96 96),(R (R Z7485 u64 64) u128 128),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2376,Z3721⟩,⟨⟨(R u68 Z378 68),(R Z5845 u115 115),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z7764,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,(R Z2690 u60 60),(R (R (R Z4151 u42 42) u86 86) u106 106)⟩,⟨⟨(R u78 Z690 78),Z6978,(R u78 Z690 78),(R u78 Z690 78)⟩,(R u53 Z1879 53),Z2904,(R Z4632 u115 115)⟩,⟨⟨(R u4 Z990 4),(R (R Z7262 u31 31) u47 47),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2045,Z3412,(R (R Z5330 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5671 u42 42) u106 106) u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1337 u89 89) u122 122),Z7567,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,(R (R (R Z2453 u79 79) u107 107) u127 127),Z3775⟩,⟨⟨Z493,Z6783,Z493,Z493⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u117 Z2737 117),(R (R Z4276 u42 42) u106 106)⟩,⟨⟨(R u15 Z710 15),(R (R Z7030 u64 64) u128 128),(R u15 Z710 15),(R u15 Z710 15)⟩,Z1937,(R u57 Z2955 57),(R (R Z5088 u86 86) u91 91)⟩,⟨⟨(R u117 Z1062 117),Z7301,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2071,Z3498,(R (R Z5375 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5454 u42 42) u91 91) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1157,Z7428,Z1157,Z1157⟩,(R (R Z2266 u42 42) u60 60),Z3589⟩,⟨⟨(R u15 Z301 15),(R (R (R (R Z5760 u42 42) u106 106) u107 107) u127 127),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1472,(R (R Z7666 u64 64) u128 128),Z1472,Z1472⟩,(R Z2504 u128 128),Z3837⟩,⟨⟨(R u68 Z577 68),(R (R Z6862 u64 64) u128 128),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1814 u115 115),(R (R Z7842 u64 64) u128 128),(R Z1814 u115 115),(R Z1814 u115 115)⟩,(R u117 Z2784 117),Z4484⟩,⟨⟨Z887,(R Z7179 u31 31),Z887,Z887⟩,Z1976,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R (R Z5148 u42 42) u86 86) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5535,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z1187 32),Z7464,(R u32 Z1187 32),(R u32 Z1187 32)⟩,(R (R Z2342 u105 105) u125 125),Z3644⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5781 u42 42) u106 106) u115 115),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1509,(R (R Z7729 u64 64) u128 128),Z1509,Z1509⟩,(R (R Z2610 u113 113) u122 122),Z3884⟩,⟨⟨(R Z651 u79 79),Z6926,(R Z651 u79 79),(R Z651 u79 79)⟩,(R u68 Z1851 68),(R u117 Z2848 117),(R (R Z4573 u42 42) u106 106)⟩,⟨⟨(R (R Z967 u91 91) u115 115),Z7223,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,Z2025,Z3355,(R (R Z5248 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5575,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1248 57),(R Z7509 u47 47),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u78 Z2383 78),Z3732⟩,⟨⟨(R u1 Z392 1),(R Z5859 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1618 32),(R Z7772 u31 31),(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u124 Z2706 124),(R (R Z4172 u86 86) u115 115)⟩,⟨⟨(R u78 Z694 78),(R Z6992 u31 31),(R u78 Z694 78),(R u78 Z694 78)⟩,(R u117 Z1903 117),(R Z2909 u128 128),Z4687⟩,⟨⟨(R u68 Z1006 68),Z7268,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2055,Z3418,Z5336⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5692 u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1363 u31 31) u59 59),Z7586,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,Z2469,Z3787⟩,⟨⟨(R u15 Z512 15),(R (R Z6792 u64 64) u128 128),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1738 u42 42),(R (R Z7807 u64 64) u128 128),(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u117 Z2745 117),(R Z4311 u127 127)⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),(R (R Z7036 u64 64) u128 128),(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,Z1949,(R u124 Z3098 124),(R (R (R Z5105 u42 42) u86 86) u106 106)⟩,⟨⟨(R u117 Z1069 117),Z7339,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2077,Z3534,(R (R Z5380 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5399,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1093,(R (R Z7367 u31 31) u47 47),Z1093,Z1093⟩,Z2082,Z3563⟩,⟨⟨(R u65 Z213 65),(R (R Z5715 u42 42) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1399 32),(R (R Z7622 u64 64) u128 128),(R u32 Z1399 32),(R u32 Z1399 32)⟩,Z2482,Z3801⟩,⟨⟨(R u4 Z548 4),Z6823,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1761,Z7823,Z1761,Z1761⟩,(R u53 Z2756 53),(R (R (R Z4332 u42 42) u91 91) u106 106)⟩,⟨⟨(R u78 Z797 78),(R (R Z7117 u64 64) u128 128),(R u78 Z797 78),(R u78 Z797 78)⟩,Z1962,(R u57 (R u53 Z3123 53) 57),(R Z5113 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5468 u42 42) u91 91) u106 106) u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1164,Z7439,Z1164,Z1164⟩,(R (R Z2290 u106 106) u107 107),Z3596⟩,⟨⟨(R Z329 u79 79),(R (R Z5766 u42 42) u106 106),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z7682 u47 47),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,Z2560,Z3873⟩,⟨⟨(R u68 Z587 68),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1822 4),(R (R (R Z7850 u47 47) u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2808 53),(R (R (R Z4556 u42 42) u106 106) u107 107)⟩,⟨⟨Z894,(R (R Z7187 u64 64) u128 128),Z894,Z894⟩,Z2007,(R (R (R Z3233 u31 31) u59 59) u64 64),(R (R (R Z5153 u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5545 u42 42) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1205,(R Z7476 u47 47),Z1205,Z1205⟩,Z2348,Z3684⟩,⟨⟨(R u68 Z365 68),(R Z5800 u107 107),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u78 Z1532 78),(R (R Z7747 u64 64) u128 128),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R Z2639 u59 59),(R Z4124 u86 86)⟩,⟨⟨(R u78 Z683 78),Z6940,(R u78 Z683 78),(R u78 Z683 78)⟩,(R u68 Z1860 68),(R Z2883 u64 64),(R (R Z4584 u42 42) u106 106)⟩,⟨⟨(R u4 Z978 4),Z7243,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2030,Z3375,(R (R (R Z5272 u42 42) u106 106) u115 115)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5663 u42 42) u106 106) u107 107),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1305,(R (R Z7530 u64 64) u128 128),Z1305,Z1305⟩,(R u78 Z2394 78),Z3741⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z6756,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z7784 u31 31) u47 47),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,(R u53 Z2724 53),Z4200⟩,⟨⟨(R u78 Z700 78),(R (R Z7006 u31 31) u47 47),(R u78 Z700 78),(R u78 Z700 78)⟩,(R u117 Z1913 117),(R u57 Z2918 57),Z4716⟩,⟨⟨(R u68 Z1015 68),(R (R Z7282 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2062,Z3465,Z5356⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5417 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1100,(R (R Z7387 u64 64) u128 128),Z1100,Z1100⟩,Z2198,Z3574⟩,⟨⟨(R Z250 u14 14),Z5739,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u124 Z1435 124),(R Z7640 u47 47),(R u124 Z1435 124),(R u124 Z1435 124)⟩,Z2489,Z3823⟩,⟨⟨(R u4 Z557 4),Z6829,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1765,(R (R (R Z7831 u47 47) u64 64) u128 128),Z1765,Z1765⟩,(R u53 Z2760 53),(R (R Z4382 u42 42) u106 106)⟩,⟨⟨(R u65 Z840 65),(R Z7143 u31 31),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1966,Z3178,(R Z5130 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5493 u91 91) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1175,Z7449,Z1175,Z1175⟩,(R Z2318 u47 47),Z3617⟩,⟨⟨Z334,(R (R Z5770 u42 42) u106 106),Z334,Z334⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z7688 u31 31),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2583,Z3877⟩,⟨⟨Z599,Z6909,Z599,Z599⟩,(R u4 Z1831 4),(R u53 Z2818 53),(R (R Z4563 u42 42) u106 106)⟩,⟨⟨(R Z913 u86 86),Z7196,(R Z913 u86 86),(R Z913 u86 86)⟩,Z2012,Z3331,(R Z5174 u86 86)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z5550 u42 42) u106 106) u127 127),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R Z7482 u64 64) u128 128),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,Z2362,Z3692⟩,⟨⟨(R u68 Z372 68),(R Z5837 u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1548 u86 86) u96 96),Z7759,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,Z2672,(R Z4148 u86 86)⟩,⟨⟨(R u78 Z687 78),(R (R Z6958 u64 64) u128 128),(R u78 Z687 78),(R u78 Z687 78)⟩,Z1865,Z2897,(R (R (R Z4588 u42 42) u106 106) u127 127)⟩,⟨⟨(R u4 Z986 4),(R Z7254 u47 47),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2038,Z3382,Z5308⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5667 u42 42) u106 106) u115 115),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1328,(R Z7561 u47 47),Z1328,Z1328⟩,(R (R (R Z2450 u79 79) u107 107) u127 127),Z3759⟩,⟨⟨(R u78 Z472 78),Z6775,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u65 Z1689 65),(R (R (R Z7790 u31 31) u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2732 53),Z4267⟩,⟨⟨(R u78 Z704 78),Z7023,(R u78 Z704 78),(R u78 Z704 78)⟩,Z1928,(R (R u57 Z2929 57) u59 59),(R (R (R Z5078 u42 42) u86 86) u106 106)⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2067,Z3491,Z5369⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5427 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1151 u31 31),(R (R (R Z7396 u47 47) u64 64) u128 128),(R Z1151 u31 31),(R Z1151 u31 31)⟩,(R (R Z2215 u47 47) u59 59),Z3585⟩,⟨⟨(R u78 Z269 78),(R (R (R Z5755 u42 42) u106 106) u107 107),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1469 u31 31),(R Z7649 u47 47),(R Z1469 u31 31),(R Z1469 u31 31)⟩,Z2498,Z3830⟩,⟨⟨(R u4 Z564 4),(R Z6852 u31 31),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1789,(R Z7837 u47 47),Z1789,Z1789⟩,(R u117 Z2780 117),(R (R Z4473 u42 42) u106 106)⟩,⟨⟨Z864,Z7163,Z864,Z864⟩,Z1972,(R Z3182 u64 64),(R (R (R Z5138 u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5528,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1182,(R (R Z7458 u31 31) u47 47),Z1182,Z1182⟩,Z2323,Z3637⟩,⟨⟨(R u4 Z341 4),(R (R Z5777 u42 42) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1504 32),(R Z7703 u31 31),(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2605,Z3881⟩,⟨⟨(R u78 Z633 78),(R (R Z6916 u64 64) u128 128),(R u78 Z633 78),(R u78 Z633 78)⟩,(R u4 Z1837 4),(R u53 Z2822 53),(R (R Z4568 u42 42) u106 106)⟩,⟨⟨Z938,(R (R Z7201 u64 64) u128 128),Z938,Z938⟩,Z2018,Z3351,(R Z5188 u86 86)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5570,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R (R Z7487 u47 47) u64 64) u128 128),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,Z2377,Z3726⟩,⟨⟨(R u68 Z379 68),Z5848,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),(R (R Z7765 u64 64) u128 128),(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127)⟩,(R Z2692 u60 60),(R (R (R Z4152 u42 42) u86 86) u106 106)⟩,⟨⟨(R u78 Z691 78),(R Z6979 u47 47),(R u78 Z691 78),(R u78 Z691 78)⟩,(R u53 Z1885 53),(R Z2906 u128 128),Z4636⟩,⟨⟨(R u68 Z999 68),(R Z7263 u31 31),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2050,Z3413,Z5332⟩⟩,⟨⟨⟨(R u1 Z181 1),Z5680,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R (R Z1338 u89 89) u122 122),Z7574,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,Z2454,Z3776⟩,⟨⟨(R u15 Z499 15),Z6785,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1712,(R (R (R Z7796 u31 31) u64 64) u128 128),Z1712,Z1712⟩,(R u117 Z2740 117),Z4291⟩,⟨⟨(R u15 Z716 15),(R Z7031 u47 47),(R u15 Z716 15),(R u15 Z716 15)⟩,Z1939,(R u124 (R u123 Z3086 123) 124),(R (R (R (R Z5092 u42 42) u86 86) u91 91) u106 106)⟩,⟨⟨(R u117 Z1064 117),Z7303,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2072,Z3527,(R (R Z5376 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5464 u42 42) u91 91) u106 106) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1158,Z7430,Z1158,Z1158⟩,(R Z2267 u60 60),Z3591⟩,⟨⟨Z304,(R (R Z5761 u42 42) u106 106),Z304,Z304⟩,⟨(R Z1473 u31 31),Z7669,(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R Z2505 u128 128),Z3854⟩,⟨⟨(R u68 Z580 68),(R Z6871 u47 47),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z7843 u47 47),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,(R u117 Z2785 117),Z4488⟩,⟨⟨Z888,Z7180,Z888,Z888⟩,Z1977,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z5149 u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5538,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 Z1191 32),(R (R Z7467 u64 64) u128 128),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R (R Z2344 u105 105) u125 125),Z3645⟩,⟨⟨(R u4 Z351 4),(R (R (R (R Z5782 u42 42) u106 106) u115 115) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1511 32),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R (R Z2611 u113 113) u122 122),Z3885⟩,⟨⟨(R u78 Z679 78),Z6928,(R u78 Z679 78),(R u78 Z679 78)⟩,(R u68 Z1853 68),Z2859,(R (R Z4574 u42 42) u106 106)⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R Z7229 u31 31),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,Z2026,Z3357,(R (R Z5258 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5576 u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1288,(R (R Z7511 u64 64) u128 128),Z1288,Z1288⟩,(R u78 Z2384 78),Z3733⟩,⟨⟨(R u1 Z398 1),(R (R Z6489 u64 64) u128 128),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1620 32),(R (R (R Z7775 u31 31) u64 64) u128 128),(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u124 Z2707 124),(R Z4176 u86 86)⟩,⟨⟨(R u78 Z695 78),Z6997,(R u78 Z695 78),(R u78 Z695 78)⟩,(R u117 Z1905 117),(R Z2910 u128 128),Z4688⟩,⟨⟨(R u68 Z1008 68),Z7274,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2056,Z3420,(R Z5339 u127 127)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5704 u127 127),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z7587 u64 64) u128 128),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,Z2472,Z3789⟩,⟨⟨Z517,(R Z6803 u47 47),Z517,Z517⟩,⟨Z1741,(R Z7812 u47 47),Z1741,Z1741⟩,(R u117 Z2751 117),(R Z4324 u91 91)⟩,⟨⟨Z758,Z7038,Z758,Z758⟩,Z1951,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R Z5106 u86 86) u107 107)⟩,⟨⟨Z1084,(R Z7340 u47 47),Z1084,Z1084⟩,Z2078,Z3538,(R (R (R Z5381 u42 42) u106 106) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5401,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1097,(R (R (R Z7369 u31 31) u64 64) u128 128),Z1097,Z1097⟩,(R u57 Z2095 57),Z3566⟩,⟨⟨(R u65 Z214 65),(R (R (R Z5716 u42 42) u106 106) u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1400 32),(R (R Z7629 u64 64) u128 128),(R u32 Z1400 32),(R u32 Z1400 32)⟩,Z2484,Z3803⟩,⟨⟨(R u4 Z551 4),Z6825,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1762 u106 106),(R (R Z7826 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2757 53),(R Z4344 u91 91)⟩,⟨⟨(R u78 Z799 78),(R (R Z7127 u64 64) u128 128),(R u78 Z799 78),(R u78 Z799 78)⟩,Z1963,Z3158,(R (R Z5114 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5469 u42 42) u91 91) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1165,(R Z7441 u47 47),Z1165,Z1165⟩,Z2295,Z3613⟩,⟨⟨Z330,(R (R (R Z5767 u42 42) u106 106) u127 127),Z330,Z330⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z7684 u64 64) u128 128),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,Z2576,Z3874⟩,⟨⟨(R u68 Z589 68),(R (R Z6900 u64 64) u128 128),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1825 4),(R (R Z7851 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2809 53),(R (R Z4557 u42 42) u106 106)⟩,⟨⟨Z899,Z7191,Z899,Z899⟩,Z2008,(R (R (R (R Z3234 u31 31) u47 47) u59 59) u64 64),(R (R (R Z5155 u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5546 u42 42) u106 106) u115 115),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1215,(R (R Z7478 u64 64) u128 128),Z1215,Z1215⟩,Z2350,Z3688⟩,⟨⟨(R u68 Z366 68),(R (R Z5801 u107 107) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1533,(R (R Z7753 u64 64) u128 128),Z1533,Z1533⟩,Z2666,(R Z4128 u86 86)⟩,⟨⟨(R u78 Z684 78),Z6942,(R u78 Z684 78),(R u78 Z684 78)⟩,(R u68 Z1862 68),Z2891,(R (R (R Z4585 u42 42) u106 106) u127 127)⟩,⟨⟨(R u4 Z980 4),(R (R Z7247 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2032,Z3376,(R (R Z5275 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5664 u42 42) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1310,(R (R (R Z7538 u31 31) u64 64) u128 128),Z1310,Z1310⟩,(R Z2395 u106 106),Z3749⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z6758,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R (R Z7786 u31 31) u64 64) u128 128),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,(R u53 Z2725 53),(R (R Z4216 u42 42) u106 106)⟩,⟨⟨(R u78 Z701 78),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u78 Z701 78),(R u78 Z701 78)⟩,(R u117 Z1914 117),(R u57 Z2926 57),(R Z5071 u86 86)⟩,⟨⟨(R u68 Z1016 68),(R Z7287 u47 47),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2064,Z3467,Z5359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5421 u42 42) u91 91) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,(R Z7392 u47 47),Z1101,Z1101⟩,(R (R Z2210 u47 47) u59 59),Z3575⟩,⟨⟨(R Z253 u14 14),(R Z5749 u127 127),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u124 Z1436 124),Z7641,(R u124 Z1436 124),(R u124 Z1436 124)⟩,Z2491,Z3826⟩,⟨⟨(R u4 Z560 4),Z6844,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1782,(R (R Z7832 u64 64) u128 128),Z1782,Z1782⟩,(R u53 Z2761 53),(R (R Z4383 u42 42) u106 106)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z7144 u31 31) u64 64) u128 128),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1967,(R Z3179 u64 64),(R Z5131 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5521,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1177,(R Z7450 u47 47),Z1177,Z1177⟩,(R Z2319 u47 47),Z3619⟩,⟨⟨(R u4 Z335 4),(R (R Z5772 u42 42) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1500,(R Z7694 u47 47),Z1500,Z1500⟩,Z2585,Z3878⟩,⟨⟨(R u15 Z615 15),Z6911,(R u15 Z615 15),(R u15 Z615 15)⟩,(R u4 Z1833 4),(R u53 Z2819 53),(R (R Z4564 u42 42) u106 106)⟩,⟨⟨Z914,Z7197,Z914,Z914⟩,Z2013,Z3337,(R Z5176 u86 86)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z5562,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R Z1231 u86 86),(R Z7483 u47 47),(R Z1231 u86 86),(R Z1231 u86 86)⟩,(R (R Z2370 u14 14) u42 42),Z3696⟩,⟨⟨(R u68 Z373 68),Z5841,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R Z7762 u64 64) u128 128),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,Z2679,(R (R (R Z4149 u42 42) u86 86) u106 106)⟩,⟨⟨(R u78 Z688 78),(R (R Z6970 u64 64) u128 128),(R u78 Z688 78),(R u78 Z688 78)⟩,Z1871,Z2898,(R Z4615 u107 107)⟩,⟨⟨(R u4 Z987 4),(R (R Z7256 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2039,Z3384,(R Z5325 u91 91)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5668 u42 42) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1335 u89 89),(R (R Z7563 u64 64) u128 128),(R Z1335 u89 89),(R Z1335 u89 89)⟩,(R (R Z2451 u79 79) u127 127),Z3762⟩,⟨⟨(R u78 Z478 78),Z6781,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u65 Z1692 65),(R (R Z7791 u31 31) u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2735 53),(R (R Z4273 u42 42) u106 106)⟩,⟨⟨(R u15 Z706 15),(R Z7024 u47 47),(R u15 Z706 15),(R u15 Z706 15)⟩,Z1933,(R u57 Z2951 57),(R Z5081 u86 86)⟩,⟨⟨(R u53 Z1033 53),(R Z7298 u31 31),(R u53 Z1033 53),(R u53 Z1033 53)⟩,Z2068,Z3493,(R (R (R Z5373 u42 42) u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5444 u42 42) u91 91) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1153 u31 31),(R (R Z7410 u64 64) u128 128),(R Z1153 u31 31),(R Z1153 u31 31)⟩,Z2242,Z3586⟩,⟨⟨(R Z277 u86 86),(R (R (R Z5757 u42 42) u106 106) u107 107),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1470 u31 31),(R (R Z7651 u64 64) u128 128),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R Z2501 u128 128),Z3832⟩,⟨⟨(R u4 Z566 4),(R (R (R Z6855 u31 31) u64 64) u128 128),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1792,(R (R Z7839 u64 64) u128 128),Z1792,Z1792⟩,(R u117 Z2781 117),(R (R Z4475 u42 42) u106 106)⟩,⟨⟨Z882,(R (R Z7169 u64 64) u128 128),Z882,Z882⟩,Z1973,Z3183,(R Z5141 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5531 u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u32 Z1184 32),(R (R (R Z7460 u31 31) u64 64) u128 128),(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2325,Z3641⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5778 u42 42) u106 106) u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1505,(R (R (R Z7704 u31 31) u64 64) u128 128),Z1505,Z1505⟩,(R (R Z2607 u113 113) u122 122),Z3882⟩,⟨⟨(R u78 Z634 78),(R Z6923 u31 31),(R u78 Z634 78),(R u78 Z634 78)⟩,(R u4 Z1838 4),(R u117 Z2835 117),(R (R (R Z4569 u42 42) u106 106) u115 115)⟩,⟨⟨(R Z964 u91 91),Z7211,(R Z964 u91 91),(R Z964 u91 91)⟩,Z2021,Z3352,(R (R Z5189 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5571 u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u57 Z1239 57),Z7499,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u78 Z2378 78),Z3727⟩,⟨⟨Z387,(R Z5849 u127 127),Z387,Z387⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z7767 u47 47) u64 64) u128 128),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,(R u124 Z2703 124),(R Z4157 u86 86)⟩,⟨⟨(R u78 Z692 78),(R (R Z6981 u64 64) u128 128),(R u78 Z692 78),(R u78 Z692 78)⟩,(R u53 Z1891 53),(R Z2907 u128 128),Z4644⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z7264 u31 31) u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2052,Z3415,Z5333⟩⟩,⟨⟨⟨(R u1 Z182 1),Z5687,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R (R Z1339 u89 89) u122 122),Z7576,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,Z2465,Z3778⟩,⟨⟨(R u15 Z500 15),Z6787,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1734 u42 42),Z7799,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u117 Z2741 117),Z4308⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R (R Z7033 u64 64) u128 128),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,Z1942,(R u124 (R u123 Z3087 123) 124),(R (R Z5100 u86 86) u91 91)⟩,⟨⟨(R u117 Z1065 117),(R Z7304 u47 47),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2073,Z3530,(R (R (R Z5377 u42 42) u106 106) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5465 u42 42) u91 91) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1160,(R Z7431 u47 47),Z1160,Z1160⟩,(R (R Z2268 u42 42) u60 60),Z3593⟩,⟨⟨Z317,(R (R Z5762 u42 42) u106 106),Z317,Z317⟩,⟨Z1475,(R (R Z7672 u64 64) u128 128),Z1475,Z1475⟩,(R Z2506 u128 128),Z3861⟩,⟨⟨(R u68 Z581 68),(R (R Z6873 u64 64) u128 128),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1816 u107 107) u115 115),(R (R Z7845 u64 64) u128 128),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,(R u117 Z2787 117),Z4508⟩,⟨⟨Z889,Z7182,Z889,Z889⟩,Z1984,(R (R Z3208 u125 125) u128 128),(R (R (R Z5150 u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5542 u42 42) u106 106) u107 107),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1193 32),(R Z7471 u47 47),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R Z2345 u125 125),Z3647⟩,⟨⟨(R u4 Z352 4),(R (R Z5784 u42 42) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1513 32),(R (R Z7738 u31 31) u47 47),(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2623,Z3886⟩,⟨⟨(R u78 Z680 78),(R (R Z6931 u64 64) u128 128),(R u78 Z680 78),(R u78 Z680 78)⟩,(R u68 Z1854 68),Z2878,(R (R Z4576 u42 42) u106 106)⟩,⟨⟨Z970,Z7234,Z970,Z970⟩,Z2027,Z3359,(R (R (R Z5268 u42 42) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5586 u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1300,(R Z7513 u31 31),Z1300,Z1300⟩,Z2388,Z3735⟩,⟨⟨(R u65 Z415 65),(R (R Z6491 u64 64) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1623 32),(R Z7780 u31 31),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u124 Z2709 124),(R Z4184 u86 86)⟩,⟨⟨(R u78 Z697 78),(R Z6998 u47 47),(R u78 Z697 78),(R u78 Z697 78)⟩,(R u117 Z1907 117),(R Z2911 u128 128),(R Z4689 u127 127)⟩,⟨⟨(R u68 Z1010 68),(R (R Z7277 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2058,Z3422,Z5352⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5709 u42 42) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z7596 u64 64) u128 128),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,(R (R Z2477 u47 47) u64 64),Z3797⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z6805 u64 64) u128 128),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1744,(R (R Z7814 u64 64) u128 128),Z1744,Z1744⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4328 u91 91)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z7048,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,Z1952,(R u57 (R u53 Z3110 53) 57),(R Z5107 u86 86)⟩,⟨⟨Z1087,(R (R Z7342 u64 64) u128 128),Z1087,Z1087⟩,Z2079,Z3540,(R Z5384 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5406,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1098,Z7373,Z1098,Z1098⟩,(R u57 Z2100 57),Z3568⟩,⟨⟨Z228,Z5736,Z228,Z228⟩,⟨(R u32 Z1405 32),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u32 Z1405 32),(R u32 Z1405 32)⟩,Z2485,Z3806⟩,⟨⟨(R u4 Z554 4),(R Z6826 u47 47),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1763 u106 106),(R Z7827 u47 47),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u53 Z2758 53),(R Z4356 u91 91)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z7136 u64 64) u128 128),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,Z1964,Z3175,(R Z5127 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5471 u42 42) u91 91) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1169,(R (R Z7443 u64 64) u128 128),Z1169,Z1169⟩,Z2304,Z3614⟩,⟨⟨(R Z332 u79 79),(R (R Z5768 u42 42) u106 106),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1497 u125 125),(R (R (R Z7686 u47 47) u64 64) u128 128),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2581,Z3875⟩,⟨⟨(R u68 Z590 68),Z6902,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1827 4),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2810 53),(R (R Z4560 u42 42) u106 106)⟩,⟨⟨Z905,(R Z7193 u31 31),Z905,Z905⟩,Z2009,(R (R (R Z3237 u31 31) u47 47) u59 59),(R (R (R (R Z5156 u42 42) u86 86) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5547 u42 42) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1218,Z7479,Z1218,Z1218⟩,Z2351,Z3690⟩,⟨⟨(R u68 Z367 68),(R (R Z5813 u107 107) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u78 Z1536 78),Z7755,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2667,(R Z4133 u86 86)⟩,⟨⟨(R u78 Z685 78),(R Z6943 u47 47),(R u78 Z685 78),(R u78 Z685 78)⟩,(R u68 Z1863 68),Z2892,(R (R (R Z4586 u42 42) u106 106) u127 127)⟩,⟨⟨(R u4 Z982 4),(R Z7248 u31 31),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2033,Z3378,(R (R (R Z5276 u42 42) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5665 u42 42) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1311,Z7548,Z1311,Z1311⟩,Z2429,Z3756⟩,⟨⟨(R Z464 u42 42),Z6760,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1659,(R (R Z7788 u31 31) u47 47),Z1659,Z1659⟩,(R u53 Z2728 53),Z4248⟩,⟨⟨(R u78 Z702 78),(R (R Z7015 u64 64) u128 128),(R u78 Z702 78),(R u78 Z702 78)⟩,(R u117 Z1917 117),(R u57 Z2927 57),(R Z5074 u86 86)⟩,⟨⟨Z1023,Z7288,Z1023,Z1023⟩,Z2065,Z3488,(R (R Z5363 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5422 u91 91) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1102,Z7393,Z1102,Z1102⟩,(R (R Z2212 u47 47) u59 59),Z3577⟩,⟨⟨(R Z254 u14 14),(R (R (R Z5753 u42 42) u106 106) u107 107),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z7642 u64 64) u128 128),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2493,Z3827⟩,⟨⟨(R u4 Z561 4),(R Z6845 u47 47),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1787,(R Z7834 u47 47),Z1787,Z1787⟩,(R u53 Z2762 53),(R (R Z4384 u42 42) u106 106)⟩,⟨⟨(R u65 Z849 65),Z7154,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1969,(R Z3180 u64 64),(R Z5134 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5522 u42 42) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1178,(R (R Z7452 u64 64) u128 128),Z1178,Z1178⟩,Z2320,Z3620⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5773 u42 42) u106 106) u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1501 32),Z7695,(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2598,Z3879⟩,⟨⟨(R u78 Z631 78),Z6913,(R u78 Z631 78),(R u78 Z631 78)⟩,(R u4 Z1834 4),(R u53 Z2820 53),(R (R Z4565 u42 42) u106 106)⟩,⟨⟨(R Z916 u86 86),Z7198,(R Z916 u86 86),(R Z916 u86 86)⟩,Z2014,Z3339,(R (R Z5177 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5566,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1232 u86 86) u96 96),Z7484,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,(R (R Z2374 u14 14) u42 42),Z3719⟩,⟨⟨(R u68 Z377 68),(R Z5842 u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),(R Z7763 u47 47),(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127)⟩,Z2689,(R (R (R Z4150 u42 42) u86 86) u106 106)⟩,⟨⟨(R u78 Z689 78),(R Z6973 u31 31),(R u78 Z689 78),(R u78 Z689 78)⟩,(R u53 Z1874 53),Z2901,Z4624⟩,⟨⟨(R u4 Z989 4),(R Z7261 u31 31),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2044,Z3385,Z5328⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5670 u42 42) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R (R Z7565 u47 47) u64 64) u128 128),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,(R (R (R Z2452 u79 79) u107 107) u127 127),Z3763⟩,⟨⟨(R Z490 u106 106),Z6782,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u65 Z1698 65),(R (R (R Z7793 u31 31) u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2736 53),(R (R Z4274 u42 42) u106 106)⟩,⟨⟨(R u15 Z707 15),(R (R Z7026 u64 64) u128 128),(R u15 Z707 15),(R u15 Z707 15)⟩,Z1935,(R u57 Z2953 57),(R Z5086 u86 86)⟩,⟨⟨(R u53 Z1038 53),Z7299,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2070,Z3495,(R (R Z5374 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5447 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1155 u31 31),(R Z7425 u31 31),(R Z1155 u31 31),(R Z1155 u31 31)⟩,(R Z2264 u42 42),Z3587⟩,⟨⟨Z281,(R (R (R Z5759 u42 42) u106 106) u107 107),Z281,Z281⟩,⟨(R Z1471 u31 31),(R (R (R Z7659 u31 31) u64 64) u128 128),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R Z2503 u128 128),Z3835⟩,⟨⟨(R u68 Z574 68),(R Z6860 u47 47),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1813 u107 107),(R (R (R Z7841 u47 47) u64 64) u128 128),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u117 Z2782 117),(R (R Z4476 u42 42) u106 106)⟩,⟨⟨Z885,(R (R (R Z7171 u47 47) u64 64) u128 128),Z885,Z885⟩,Z1974,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z5144 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5532 u42 42) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1186,Z7462,Z1186,Z1186⟩,Z2336,Z3642⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5779 u42 42) u106 106) u115 115),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1507,(R Z7727 u47 47),Z1507,Z1507⟩,(R (R Z2608 u113 113) u122 122),Z3883⟩,⟨⟨(R u78 Z635 78),Z6924,(R u78 Z635 78),(R u78 Z635 78)⟩,(R u68 Z1848 68),(R u117 Z2836 117),(R (R (R Z4572 u42 42) u106 106) u115 115)⟩,⟨⟨(R Z966 u115 115),Z7220,(R Z966 u115 115),(R Z966 u115 115)⟩,Z2024,Z3353,(R (R Z5192 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5573,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 Z1242 57),Z7508,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2382,Z3729⟩,⟨⟨(R u1 Z389 1),(R Z5852 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1617 32),(R (R Z7768 u64 64) u128 128),(R u32 Z1617 32),(R u32 Z1617 32)⟩,Z2704,(R Z4160 u86 86)⟩,⟨⟨(R u78 Z693 78),(R (R Z6991 u64 64) u128 128),(R u78 Z693 78),(R u78 Z693 78)⟩,(R u117 Z1900 117),Z2908,Z4668⟩,⟨⟨(R u68 Z1004 68),Z7266,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2053,Z3417,Z5334⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5688 u115 115),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1349,(R (R Z7577 u64 64) u128 128),Z1349,Z1349⟩,Z2467,Z3780⟩,⟨⟨(R u15 Z505 15),Z6789,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1736 u42 42),(R Z7805 u47 47),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u117 Z2744 117),(R Z4309 u127 127)⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R Z7035 u47 47) u64 64) u128 128),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,Z1945,(R u124 (R u123 Z3088 123) 124),(R Z5104 u86 86)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7306 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2076,Z3531,(R (R Z5378 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5466 u42 42) u91 91) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1161,(R (R Z7433 u64 64) u128 128),Z1161,Z1161⟩,(R u124 Z2285 124),Z3594⟩,⟨⟨Z323,(R (R (R Z5763 u42 42) u106 106) u115 115),Z323,Z323⟩,⟨Z1476,(R (R Z7677 u64 64) u128 128),Z1476,Z1476⟩,(R u57 (R u53 Z2512 53) 57),Z3866⟩,⟨⟨(R u68 Z583 68),(R Z6878 u47 47),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1817 u107 107) u115 115),(R (R (R Z7847 u47 47) u64 64) u128 128),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,Z2806,(R (R Z4516 u42 42) u106 106)⟩,⟨⟨Z890,Z7184,Z890,Z890⟩,(R Z1998 u47 47),(R (R Z3209 u122 122) u125 125),(R (R (R Z5151 u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5543 u42 42) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u32 Z1196 32),(R (R Z7473 u64 64) u128 128),(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R (R Z2346 u105 105) u125 125),Z3651⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5785 u42 42) u106 106) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1515 32),(R Z7739 u31 31),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R Z2634 u59 59),(R Z3914 u91 91)⟩,⟨⟨(R u78 Z681 78),(R Z6937 u31 31),(R u78 Z681 78),(R u78 Z681 78)⟩,(R u68 Z1857 68),(R Z2880 u64 64),(R (R Z4581 u42 42) u106 106)⟩,⟨⟨(R u4 Z973 4),(R Z7235 u47 47),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2028,Z3372,(R (R Z5269 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5653 u42 42) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1302,Z7527,Z1302,Z1302⟩,(R u78 Z2389 78),Z3738⟩,⟨⟨(R u65 Z418 65),(R (R Z6565 u64 64) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R (R Z7781 u31 31) u64 64) u128 128),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,(R u124 Z2710 124),(R (R Z4188 u86 86) u127 127)⟩,⟨⟨(R u78 Z698 78),(R (R Z7000 u64 64) u128 128),(R u78 Z698 78),(R u78 Z698 78)⟩,(R u117 Z1909 117),(R u57 Z2916 57),(R Z4696 u115 115)⟩,⟨⟨(R u68 Z1012 68),Z7279,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2059,Z3424,(R (R Z5353 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z5712 u42 42) u106 106) u115 115),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1394,(R (R (R Z7604 u31 31) u64 64) u128 128),Z1394,Z1394⟩,(R (R Z2478 u47 47) u64 64),Z3799⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),Z6818,(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨Z1750,Z7819,Z1750,Z1750⟩,(R u53 Z2754 53),(R (R (R Z4329 u42 42) u91 91) u106 106)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z7052 u64 64) u128 128),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,Z1954,(R u57 (R u53 Z3116 53) 57),(R Z5108 u86 86)⟩,⟨⟨Z1088,(R (R Z7361 u64 64) u128 128),Z1088,Z1088⟩,Z2080,Z3547,(R Z5388 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20044 ok20044)
