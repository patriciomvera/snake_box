import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s29496 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408231) (lf 90117) (lf 90117)) (node (lf 3825541159) (lf 113262180548666) (lf 3825541159) (lf 3825541159)) (node (lf 1663115) (lf 139653412601940) (lf 1663115) (lf 1663115)) (node (lf 1859787) (lf 90170288537626) (lf 1859787) (lf 1859787))) (node (node (lf 1253521) (lf 14362402902) (lf 1253521) (lf 1253521)) (node (lf 11216124826914660876304) (lf 112160789856300) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353743) (lf 1022438071759241238) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023603) (lf 101166210285606) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 1026919680013271092) (lf 1812111379) (lf 1812111379)) (node (lf 12416622761) (lf 139650056749100) (lf 12416622761) (lf 12416622761)) (node (lf 66526963769431) (lf 6493893502061884063756) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104060407996) (lf 108864402407486) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 88521357615255) (lf 139653412601863) (lf 88521357615255) (lf 88521357615255)) (node (lf 4765294659) (lf 8855446060660679245876) (lf 4765294659) (lf 4765294659)) (node (lf 827491) (lf 891790798524825614) (lf 827491) (lf 827491)) (lf 3424565))) (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 3959791659) (lf 131955086458956) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 1144039664710877280) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980517101) (lf 7010609512704666730528) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476787339) (lf 16912539772) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 1135009371282964538) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 1022413883442593828) (lf 1728595) (lf 1728595)) (node (lf 16980582645) (lf 11140923430) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182981044251920580612) (lf 1116994971095728186) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105016045559963) (lf 139654083772460) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867454570648) (lf 6936723446222775697420) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3227913) (lf 13288407110) (lf 3227913) (lf 3227913))) (node (node (lf 158331889188880) (lf 13691502668) (lf 158331889188880) (lf 158331889188880)) (node (lf 918844288368394372) (lf 8265069188806141919290) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1099008066820260036) (lf 7674638249566820237332) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195205))) (node (node (node (lf 1220741) (lf 3391869) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 16912449620) (lf 1433647) (lf 1433647)) (node (lf 52232238784583) (lf 1144052859253260390) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718439) (lf 91270471270436) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961448974183116652550) (lf 95666437472300) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740181) (lf 131951999451220) (lf 101716973740181) (lf 101716973740181)) (node (lf 51132995510293) (lf 1022435874480783408) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114783975) (lf 120958090969136) (lf 17114783975) (lf 17114783975))) (node (node (lf 963857191877664902) (lf 139651801792519) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 139100906021045) (lf 8265060175009817395246) (lf 139100906021045) (lf 139100906021045)) (node (lf 1567305453124878412) (lf 118756651761676) (lf 1567305453124878412) (lf 1567305453124878412)) (lf 3227925)) (node (node (lf 3422855203) (lf 688172) (lf 3422855203) (lf 3422855203)) (node (lf 8486430125394151096454) (lf 927853679062138956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108012517094375590) (lf 118757188632596) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3211601))) (node (node (node (lf 139269) (lf 1294471) (lf 139269) (lf 139269)) (node (lf 131403519221903) (lf 131956697071716) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074416623758) (lf 1022405085873045518) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1085498367919390896) (lf 104464611000356) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5435957261) (lf 837765197128482862) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424645268) (lf 139653278842980) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511405016791359471638) (lf 1022435876628267088) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905573990584) (lf 12348801080) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10805780629) (lf 1117010363385823239) (lf 10805780629) (lf 10805780629)) (node (lf 12819341489) (lf 1144039661355434030) (lf 12819341489) (lf 12819341489)) (node (lf 53332555800657) (lf 7010510423617259749390) (lf 53332555800657) (lf 53332555800657)) (lf 3277089)) (node (node (lf 1026913085091496068) (lf 131953073193006) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027399367) (lf 1144040762880344140) (lf 14027399367) (lf 14027399367)) (node (lf 108807751488355205353373736) (lf 8117396137233185439766) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3277149)))) (node (node (node (node (lf 155655) (lf 3211625) (lf 155655) (lf 155655)) (node (lf 7046766629) (lf 125356808634426) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140421) (lf 8855446079352376918102) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941613) (lf 108861986488346) (lf 1941613) (lf 1941613))) (node (node (lf 1646745) (lf 15301640197) (lf 1646745) (lf 1646745)) (node (lf 16174686377) (lf 17046945836) (lf 16174686377) (lf 16174686377)) (node (lf 132505178579145) (lf 1022408385615937568) (lf 132505178579145) (lf 132505178579145)) (node (lf 1108019663920054450) (lf 7231979452087373643814) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10134659219) (lf 1116991671687872519) (lf 10134659219) (lf 10134659219)) (node (lf 136901614280857) (lf 963872580610506796) (lf 136901614280857) (lf 136901614280857)) (node (lf 103971162662587912732344344) (lf 6051198665889813790732) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114775742) (lf 118760007204926) (lf 17114775742) (lf 17114775742))) (node (node (lf 105014166282391) (lf 1135043453861691397) (lf 105014166282391) (lf 105014166282391)) (node (lf 13624729795) (lf 8855473082258443518004) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 120955809267726) (lf 1876195) (lf 1876195)) (lf 3424567))) (node (node (node (lf 1204363) (lf 3473779) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 13825114190) (lf 12550758539) (lf 12550758539)) (node (lf 130306960662733) (lf 1144052858850607200) (lf 130306960662733) (lf 130306960662733)) (node (lf 16980484301) (lf 7305793446681575456800) (lf 16980484301) (lf 16980484301))) (node (node (lf 1155085) (lf 2080903) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 963882481047224396) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 15235055652) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 103365904662576) (lf 16980549813) (lf 16980549813))) (node (node (lf 83572884127876) (lf 139650460082234) (lf 83572884127876) (lf 83572884127876)) (node (lf 855787295844221098) (lf 7527082325669036064814) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832787611) (lf 8117360102938608271372) (lf 14832787611) (lf 14832787611)) (node (lf 3178765) (lf 13959495760) (lf 3178765) (lf 3178765))) (node (node (lf 1297089471455625232) (lf 15033679968) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026932878649892996) (lf 1008908577555513402) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074083391570215076) (lf 7674674278363839266836) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342661))) (node (node (node (lf 188423) (lf 3506557) (lf 188423) (lf 188423)) (node (lf 26941189316623) (lf 126458199326806) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232104501263) (lf 1022399588180606988) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718383) (lf 792723701350400036) (lf 17114718383) (lf 17114718383))) (node (node (lf 113811198828687) (lf 102263507337260) (lf 113811198828687) (lf 113811198828687)) (node (lf 103916265447573) (lf 1008923974879150166) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726246480931749908) (lf 1022421581366280248) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 66527500640313) (lf 7969840217733447778360) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825410071) (lf 125351037140999) (lf 3825410071) (lf 3825410071)) (node (lf 4228341807) (lf 927837186387722286) (lf 4228341807) (lf 4228341807)) (node (lf 139103322218701) (lf 81373390077966) (lf 139103322218701) (lf 139103322218701)) (lf 3211543)) (node (node (lf 11476983971) (lf 15435874348) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 9150512914241415659596) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 6125039690877872898070) (lf 57731273498697) (lf 57731273498697)) (lf 3375445))) (node (node (node (lf 204817) (lf 11678031918) (lf 204817) (lf 204817)) (node (lf 105015105872015) (lf 131956831289446) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434573) (lf 1022435872199081998) (lf 62127843434573) (lf 62127843434573)) (node (lf 958547) (lf 108862657576996) (lf 958547) (lf 958547))) (node (node (lf 9731956877) (lf 1026916381478387758) (lf 9731956877) (lf 9731956877)) (node (lf 4228325399) (lf 1117024659587399792) (lf 4228325399) (lf 4228325399)) (node (lf 135804250415255) (lf 15235416144) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050675347548) (lf 855787290273235004) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14563942553) (lf 1117015860944044039) (lf 14563942553) (lf 14563942553)) (node (lf 12819243169) (lf 1144046258425298990) (lf 12819243169) (lf 12819243169)) (node (lf 12986944728738600517712) (lf 6936768483318561112078) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309863)) (node (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (node (lf 14564335817) (lf 1035941170838667342) (lf 14564335817) (lf 14564335817)) (node (lf 892971) (lf 103364159832086) (lf 892971) (lf 892971)) (lf 3342687)))) (node (node (node (node (lf 286739) (lf 3391851) (lf 286739) (lf 286739)) (node (lf 11342766245) (lf 138550948364346) (lf 11342766245) (lf 11342766245)) (node (lf 51132458639373) (lf 1144039664039788630) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194605) (lf 90170691190816) (lf 7584194605) (lf 7584194605))) (node (node (lf 1006739467) (lf 16107044869) (lf 1006739467) (lf 1006739467)) (node (lf 434227) (lf 1116988375703683118) (lf 434227) (lf 434227)) (node (lf 132506252353737) (lf 1022431475360464928) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121131093) (lf 855775194974240806) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403111059) (lf 139650057429044) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 139651667558444) (lf 1531963) (lf 1531963)) (node (lf 136904298930391) (lf 82472767504396) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195139) (lf 891820485338775620) (lf 3195139) (lf 3195139))) (node (node (lf 105014032031887) (lf 139654620831864) (lf 105014032031887) (lf 105014032031887)) (node (lf 55531042021443) (lf 1144046258827952180) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 84672327663636) (lf 1876069) (lf 1876069)) (lf 3359035))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 33538124898341) (lf 136353267253326) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306960629901) (lf 1144046262049177700) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584210991) (lf 108862389141536) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887797121270329483268) (lf 102265185673274) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 64325524299797) (lf 139651668230220) (lf 64325524299797) (lf 64325524299797)) (node (lf 48933972369429) (lf 1022435873809694758) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 104465416306736) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 139651668041804) (lf 1237015) (lf 1237015)) (node (lf 855786745484361882) (lf 7527109347266800336942) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14765605018) (lf 103363488743436) (lf 14765605018) (lf 14765605018)) (node (lf 3326221) (lf 14764802140) (lf 3326221) (lf 3326221))) (node (node (lf 10805829777) (lf 16644292728) (lf 10805829777) (lf 10805829777)) (node (lf 98531217785703672605851654) (lf 1144031965579231290) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798886) (lf 7231979442191768993812) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260743))) (node (node (node (lf 1237127) (lf 95666571689989) (lf 1237127) (lf 1237127)) (node (lf 91277957943850287122169894) (lf 17047404630) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967751) (lf 1022420478901846028) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488510992464) (lf 828752498369429540) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7600842271574581174406) (lf 131950321729580) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 134702591025301) (lf 1035951070201561184) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232775721031) (lf 15235252284) (lf 52232775721031) (lf 52232775721031)) (node (lf 113643491687329514818043960) (lf 8117423177522647384120) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5972893717) (lf 138546787287045) (lf 5972893717) (lf 5972893717)) (node (lf 12819226783) (lf 1026916379263664174) (lf 12819226783) (lf 12819226783)) (node (lf 1576312652513853518) (lf 6493974567954688507918) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3326231)) (node (node (lf 1351717) (lf 2080812) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 1008918473160163404) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642341) (lf 6936714444521079078934) (lf 66528037642341) (lf 66528037642341)) (lf 3424599))) (node (node (node (lf 1187975) (lf 12080701492) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651726) (lf 136355548954736) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192781) (lf 9932922900) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 11006705700) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 1135002771930857477) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544570687526) (lf 139654621020280) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 972895731106496662) (lf 124809066119256) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 114852565098911132447113276) (lf 108864268189756) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 155032951603210) (lf 1117018059967332359) (lf 155032951603210) (lf 155032951603210)) (node (lf 12416589985) (lf 8412634130898297126964) (lf 12416589985) (lf 12416589985)) (node (lf 123709890896033) (lf 96766553096206) (lf 123709890896033) (lf 123709890896033)) (lf 3457325)) (node (node (lf 127005338427555) (lf 117659824472116) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893214411) (lf 1144052857642647630) (lf 13893214411) (lf 13893214411)) (node (lf 109412288176133264657432618) (lf 855766398881218582) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 117661435084876) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939107644646129676) (lf 1144046261109653590) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501005) (lf 7674638256163890004000) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403029131) (lf 16644087928) (lf 10403029131) (lf 10403029131)) (node (lf 12550840499) (lf 139650057617460) (lf 12550840499) (lf 12550840499)) (node (lf 8855378520966094717072) (lf 124805308022816) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389566517) (lf 114360350015526) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161240211) (lf 1026922978548154426) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 139653009899564) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904298930377) (lf 87970325725196) (lf 136904298930377) (lf 136904298930377)) (node (lf 3514795) (lf 120959433146436) (lf 3514795) (lf 3514795))) (node (node (lf 855771900802187406) (lf 1294380) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 97926090784102505085681668) (lf 7896125300132025040954) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678058756990325784612) (lf 90169885884436) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3522875))) (node (node (node (lf 172037) (lf 3473785) (lf 172037) (lf 172037)) (node (lf 33538124849165) (lf 15033172052) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132620) (lf 9298240003512342544486) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194343) (lf 10738188320) (lf 16175194343) (lf 16175194343))) (node (node (lf 112159850864772) (lf 131951999623280) (lf 112159850864772) (lf 112159850864772)) (node (lf 93091568007182266614972436) (lf 1135020366399242318) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 51133264076869) (lf 1022425978875985968) (lf 51133264076869) (lf 51133264076869)) (node (lf 974935) (lf 891809490222497840) (lf 974935) (lf 974935))) (node (node (lf 118208171532435) (lf 1080977169192976462) (lf 118208171532435) (lf 118208171532435)) (node (lf 68723570860077) (lf 9297996778346138517550) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555767885) (lf 107761535320076) (lf 53332555767885) (lf 53332555767885)) (lf 3260687)) (node (node (lf 15100813457) (lf 12080021548) (lf 15100813457) (lf 15100813457)) (node (lf 118211393151171) (lf 1144039662160740410) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805189808295) (lf 107762072190996) (lf 135805189808295) (lf 135805189808295)) (lf 3457357))) (node (node (node (lf 139271) (lf 138547525812229) (lf 139271) (lf 139271)) (node (lf 105015240155303) (lf 136354475212896) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071971074416656582) (lf 124803965763596) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132507191877809) (lf 103365099356196) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473615) (lf 17046741036) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424759972) (lf 139653010407520) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641372183) (lf 13154148420) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708437720) (lf 107764488110136) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10268893333) (lf 1008923970718318599) (lf 10268893333) (lf 10268893333)) (node (lf 140200551866527) (lf 1144031964773924910) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690051105) (lf 7674584203072756809742) (lf 53332690051105) (lf 53332690051105)) (lf 3277083)) (node (node (lf 88255274414891845003001860) (lf 11677630510) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973352521) (lf 9298122895628379537484) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642313) (lf 91269531746326) (lf 66528037642313) (lf 66528037642313)) (lf 3211609))) (node (node (node (lf 1187973) (lf 13690830853) (lf 1187973) (lf 1187973)) (node (lf 62125695688749) (lf 17047683192) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901350691461164236816) (lf 1022418280549646358) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007251) (lf 7010591501604692099110) (lf 2007251) (lf 2007251))) (node (node (lf 14027071633) (lf 837768495663366196) (lf 14027071633) (lf 14027071633)) (node (lf 8120639529) (lf 95663149137964) (lf 8120639529) (lf 8120639529)) (node (lf 1108003719927611542) (lf 15235514460) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104127525053) (lf 12617236540) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12550660251) (lf 139653278654564) (lf 12550660251) (lf 12550660251)) (node (lf 104466222547104) (lf 8486466143189543338036) (lf 104466222547104) (lf 104466222547104)) (node (lf 123709823844512) (lf 103363622961166) (lf 123709823844512) (lf 123709823844512)) (lf 3440943)) (node (node (lf 1035923583082487942) (lf 131953475846196) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13893198019) (lf 139653009899604) (lf 13893198019) (lf 13893198019)) (node (lf 1941675) (lf 114359276273686) (lf 1941675) (lf 1941675)) (lf 3457381))))) (node (node (node (node (node (lf 155653) (lf 3424615) (lf 155653) (lf 155653)) (node (lf 7046766631) (lf 12482936890) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 1117024657037197396) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 96767358402586) (lf 1859755) (lf 1859755))) (node (node (lf 1384593) (lf 15033475168) (lf 1384593) (lf 1384593)) (node (lf 11879702697) (lf 123155906297900) (lf 11879702697) (lf 11879702697)) (node (lf 123709085573265) (lf 124804636852246) (lf 123709085573265) (lf 123709085573265)) (node (lf 1859795) (lf 7010609516003201613862) (lf 1859795) (lf 1859795))) (node (node (lf 3422724115) (lf 1026919677798285319) (lf 3422724115) (lf 3422724115)) (node (lf 12416622745) (lf 918836583665713196) (lf 12416622745) (lf 12416622745)) (node (lf 53332287332425) (lf 7674485122781442850828) (lf 53332287332425) (lf 53332287332425)) (node (lf 1139544861982818492) (lf 114361960628286) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 88521357615247) (lf 139653412872294) (lf 88521357615247) (lf 88521357615247)) (node (lf 13356277955) (lf 8486529193584326639668) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 108861181181966) (lf 843875) (lf 843875)) (lf 3473717))) (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (node (lf 3959808043) (lf 136353133035596) (lf 3959808043) (lf 3959808043)) (node (lf 121509793849541) (lf 8855473106447699329120) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177933) (lf 103364830920736) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624270987) (lf 2080773) (lf 13624270987) (lf 13624270987)) (node (lf 837768498751226002) (lf 139650460270650) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5839167571) (lf 1022420480512458788) (lf 5839167571) (lf 5839167571)) (node (lf 16712114405) (lf 7674674293757002055728) (lf 16712114405) (lf 16712114405))) (node (node (lf 83418980840614172431630340) (lf 1135009369605242938) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916399648923) (lf 139654620708908) (lf 103916399648923) (lf 103916399648923)) (node (lf 1117012018962432152) (lf 7010510422517748121612) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3260681) (lf 118761215164496) (lf 3260681) (lf 3260681))) (node (node (lf 1297089471455625232) (lf 13825720398) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8412634141899923931268) (lf 8855364999165921312826) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820260004) (lf 8117360107336654782484) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3227973))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 26941189349415) (lf 2080852) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523106831) (lf 1144052859924349040) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 6789194542823244169252) (lf 16040911055) (lf 16040911055))) (node (node (lf 9961593089371192508422) (lf 98959536521221) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103915996995749) (lf 136350046027860) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974726248130400632900) (lf 11811971120) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783959) (lf 11811930160) (lf 17114783959) (lf 17114783959))) (node (node (lf 1253401) (lf 117653516222469) (lf 1253401) (lf 1253401)) (node (lf 16980091061) (lf 8486421103894734667822) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 120955675049996) (lf 15101305037) (lf 15101305037)) (lf 3277077)) (node (node (lf 11208532131) (lf 14362001452) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 8412643151291691417676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 120956211920916) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244369))) (node (node (node (lf 204805) (lf 360453) (lf 204805) (lf 204805)) (node (lf 105015105904807) (lf 136354743648356) (lf 105015105904807) (lf 105015105904807)) (node (lf 1071970524325265550) (lf 1022413881966198798) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1085498367919390896) (lf 7674728330355460833316) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288604689) (lf 95663149137925) (lf 3288604689) (lf 3288604689)) (node (lf 3825623079) (lf 1117019162029260902) (lf 3825623079) (lf 3825623079)) (node (lf 119311441748119) (lf 124808529166416) (lf 119311441748119) (lf 119311441748119)) (node (lf 1024123) (lf 12348883000) (lf 1024123) (lf 1024123))) (node (node (lf 12416393365) (lf 1135024762163740677) (lf 12416393365) (lf 12416393365)) (node (lf 12819341473) (lf 8855473078959908634670) (lf 12819341473) (lf 12819341473)) (node (lf 53332555800609) (lf 7674593210272011567118) (lf 53332555800609) (lf 53332555800609)) (lf 3326241)) (node (node (lf 8412526037914533249156) (lf 136351119769646) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270279) (lf 1144046260438564940) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 828744801116946454) (lf 893027) (lf 893027)) (lf 3244383)))) (node (node (node (node (lf 548871) (lf 3228009) (lf 548871) (lf 548871)) (node (lf 3825606697) (lf 126456320278586) (lf 3825606697) (lf 3825606697)) (node (lf 44535388872717) (lf 1144037465016500310) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 114359544709146) (lf 7584194661) (lf 7584194661))) (node (node (lf 1646761) (lf 15301910628) (lf 1646761) (lf 1646761)) (node (lf 16174686353) (lf 918829992099020846) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353741) (lf 1022413883174158368) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007157) (lf 7674701309857208188966) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 1135006070465789957) (lf 10403094675) (lf 10403094675)) (node (lf 16711622825) (lf 1135009369000722476) (lf 16711622825) (lf 16711622825)) (node (lf 103972048137830297584074776) (lf 7231790286609372577804) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114710206) (lf 120959030493246) (lf 17114710206) (lf 17114710206))) (node (node (lf 105014166282383) (lf 1135043454465704056) (lf 105014166282383) (lf 105014166282383)) (node (lf 14161600707) (lf 9298194940028278063156) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 9530228750) (lf 1892579) (lf 1892579)) (lf 3473719))) (node (node (node (lf 1335435) (lf 3506547) (lf 1335435) (lf 1335435)) (node (lf 837765199679471754) (lf 123159127523406) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510062301325) (lf 9298194966416557129828) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 882793494874718240) (lf 1957999) (lf 1957999))) (node (node (lf 9887652990688889487364) (lf 10604290092) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538930286613) (lf 1035940075085283404) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728707) (lf 792724802137096230) (lf 1728707) (lf 1728707)) (node (lf 16443547829) (lf 7231979457584931782704) (lf 16443547829) (lf 16443547829))) (node (node (lf 810731505810817156) (lf 1035940073407561804) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855787295844221082) (lf 7896017207143898185774) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832722075) (lf 96766418878476) (lf 14832722075) (lf 14832722075)) (node (lf 3195149) (lf 120960775323736) (lf 3195149) (lf 3195149))) (node (node (lf 1297089471455625232) (lf 15302115428) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1630279) (lf 139650459664442) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 101165002326036) (lf 1892455) (lf 1892455)) (lf 3162439))) (node (node (node (lf 319495) (lf 3539325) (lf 319495) (lf 319495)) (node (lf 34637904994319) (lf 131955757547606) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364581849158054887438) (lf 1022401787203895308) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040714415) (lf 96768029491236) (lf 16040714415) (lf 16040714415))) (node (node (lf 6420178585566483398790) (lf 125351036813317) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702859493557) (lf 1026938373388664918) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974726248130400518164) (lf 12348842040) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13872496543863466164312) (lf 103366441533496) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972893719) (lf 126452763508820) (lf 5972893719) (lf 5972893719)) (node (lf 12819325103) (lf 8486430111093989425198) (lf 12819325103) (lf 12819325103)) (node (lf 138553499295948) (lf 7305586271203111387150) (lf 138553499295948) (lf 138553499295948)) (lf 3227927)) (node (node (lf 12013854883) (lf 16107044908) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 9298086866831360507980) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642343) (lf 6789122477532624715798) (lf 66528037642343) (lf 66528037642343)) (lf 3424597))) (node (node (node (lf 598033) (lf 11678048302) (lf 598033) (lf 598033)) (node (lf 131404458745999) (lf 136354877866086) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412361) (lf 15234875406) (lf 53331750412361) (lf 53331750412361)) (node (lf 974931) (lf 114360215797796) (lf 974931) (lf 974931))) (node (node (lf 10805715087) (lf 1035923580733145134) (lf 10805715087) (lf 10805715087)) (node (lf 3825524759) (lf 1135039058096914544) (lf 3825524759) (lf 3825524759)) (node (lf 118211661586583) (lf 990910671921840216) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347516) (lf 104466221613116) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14564139161) (lf 1035953267547095140) (lf 14564139161) (lf 14564139161)) (node (lf 12685090993) (lf 1144052855495163950) (lf 12685090993) (lf 12685090993)) (node (lf 12986944727638820388896) (lf 7674638246268285353998) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3326247)) (node (node (lf 6912598055) (lf 112162266251316) (lf 6912598055) (lf 6912598055)) (node (lf 1663051) (lf 1144037464479629390) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 7231979443291280621590) (lf 909387) (lf 909387)) (lf 3408225)))) (node (node (node (node (lf 548883) (lf 3457387) (lf 548883) (lf 548883)) (node (lf 11879653543) (lf 17047175226) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947140) (lf 9298194958719975735382) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501029) (lf 6789149504627947126816) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812045835) (lf 16107217008) (lf 1812045835) (lf 1812045835)) (node (lf 3959857203) (lf 918833290633904180) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353681) (lf 1022435873407041568) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121131061) (lf 855775195645329446) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013723795) (lf 927843786745823290) (lf 12013723795) (lf 12013723795)) (node (lf 34638710399019) (lf 123151745450028) (lf 34638710399019) (lf 34638710399019)) (node (lf 123709622509721) (lf 6493947545257412608012) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260675) (lf 108864805060676) (lf 3260675) (lf 3260675))) (node (node (lf 105014031999119) (lf 139654889177093) (lf 105014031999119) (lf 105014031999119)) (node (lf 46734412161093) (lf 1144052855897817140) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 7010483405318030360596) (lf 57731139018789) (lf 57731139018789)) (lf 3391803))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 33538393350181) (lf 138552290541646) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132676) (lf 9298276031209849946212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927759) (lf 114359947362336) (lf 7449927759) (lf 7449927759))) (node (node (lf 79174300680324) (lf 112160790323276) (lf 79174300680324) (lf 79174300680324)) (node (lf 64324987297813) (lf 113260301549646) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995625029) (lf 15235072038) (lf 51132995625029) (lf 51132995625029)) (node (lf 991351) (lf 7305793455477668479024) (lf 991351) (lf 991351))) (node (node (lf 10256777027746147745798) (lf 113255335444485) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548349) (lf 837765193840148526) (lf 1548349) (lf 1548349)) (node (lf 120960373571738) (lf 7231979437793722482700) (lf 120960373571738) (lf 120960373571738)) (node (lf 3162383) (lf 852062) (lf 3162383) (lf 3162383))) (node (node (lf 123705863954577) (lf 16912728188) (lf 123705863954577) (lf 123705863954577)) (node (lf 98531217821732469624815622) (lf 8855446063959214129210) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214755541699262988326) (lf 855765300040679444) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3342663))) (node (node (node (lf 1368199) (lf 8926167047) (lf 1368199) (lf 1368199)) (node (lf 91277957943849737030778894) (lf 125359358771296) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858267791) (lf 1022421578413490188) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992432) (lf 101166076067876) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1187857) (lf 136348368306220) (lf 1187857) (lf 1187857)) (node (lf 103915996881045) (lf 1080987066475348064) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775720983) (lf 12617474108) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496542763149099064) (lf 855785090578890808) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3825475609) (lf 138547391594580) (lf 3825475609) (lf 3825475609)) (node (lf 17114325167) (lf 8265105211006091182126) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 7674566188674247294990) (lf 1843297) (lf 1843297)) (lf 3162395)) (node (node (lf 55528894308389) (lf 98967723868206) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416069) (lf 1035940071327039564) (lf 5436416069) (lf 5436416069)) (node (lf 62129454227497) (lf 7674593214670058078230) (lf 62129454227497) (lf 62129454227497)) (lf 3473751))) (node (node (node (lf 1253511) (lf 12482723845) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715618958) (lf 138554572243056) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418129) (lf 15234924564) (lf 62127843418129) (lf 62127843418129)) (node (lf 111830139851395718072385586) (lf 6936768496512700645414) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456909) (lf 1135002772535476270) (lf 11879456909) (lf 11879456909)) (node (lf 1515577) (lf 139654889455740) (lf 1515577) (lf 1515577)) (node (lf 1108004270019068054) (lf 14496325720) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14020088509751603462204) (lf 114361826410556) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 102815008776339) (lf 1135032458745249797) (lf 102815008776339) (lf 102815008776339)) (node (lf 855787295642878112) (lf 8486421107193269551156) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123709622460577) (lf 828740403741523982) (lf 123709622460577) (lf 123709622460577)) (lf 3522861)) (node (node (lf 783718705347707014) (lf 123157382692916) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13758980291) (lf 1026938369496236116) (lf 13758980291) (lf 13758980291)) (node (lf 1958125) (lf 104463671476246) (lf 1958125) (lf 1958125)) (lf 3375461)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 123158993305676) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114897932) (lf 1144052858179518550) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389500973) (lf 96767761055776) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476770955) (lf 16644104312) (lf 11476770955) (lf 11476770955)) (node (lf 12148170915) (lf 918836589168787514) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609906966672) (lf 10738229280) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7852564565) (lf 8117540261217354580006) (lf 7852564565) (lf 7852564565))) (node (node (lf 7748434236364146507923) (lf 1026922976333217799) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 139653278367788) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136904298930329) (lf 7010501415318493364236) (lf 136904298930329) (lf 136904298930329)) (node (lf 3383707) (lf 13154189380) (lf 3383707) (lf 3383707))) (node (node (lf 855771900802154638) (lf 11678236718) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 97926681079912863791333380) (lf 8265060181606887161914) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076771388835266596) (lf 7010510426915794632724) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3350935))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 90673421238059478307651620) (lf 15435874388) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 1144046262183395430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 10738270240) (lf 17114734831) (lf 17114734831))) (node (node (lf 1171471) (lf 138549069389948) (lf 1171471) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 139651802447950) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 51133264076821) (lf 936845486160740400) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114800375) (lf 108863462883376) (lf 17114800375) (lf 17114800375))) (node (node (lf 711652314142883974) (lf 1080977169327194190) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 68723570810925) (lf 7600977388355065577518) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725987057749) (lf 891789699013197836) (lf 68725987057749) (lf 68725987057749)) (lf 3326223)) (node (node (lf 1008894837821472912) (lf 12482723884) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 127008023044291) (lf 9298239979323086733370) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720846534) (lf 891794097059708948) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490125))) (node (node (node (lf 204807) (lf 1294341) (lf 204807) (lf 204807)) (node (lf 97318524477583) (lf 138553498501216) (lf 97318524477583) (lf 97318524477583)) (node (lf 936862535504150670) (lf 124803965845516) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507057660081) (lf 7231979450987862016036) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5435957263) (lf 17046757420) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759956) (lf 1035953269224816740) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65427317907479) (lf 15235317828) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905708437688) (lf 114361557975096) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10805780631) (lf 1026938369496236039) (lf 10805780631) (lf 10805780631)) (node (lf 140200551768223) (lf 8486511175887282241582) (lf 140200551768223) (lf 140200551768223)) (node (lf 53332690018385) (lf 738668411193950222) (lf 53332690018385) (lf 53332690018385)) (lf 3178785)) (node (node (lf 125906229436579) (lf 117659421818926) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047094345) (lf 1144031966787190860) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642281) (lf 8117360108436166410262) (lf 66528037642281) (lf 66528037642281)) (lf 3227993))) (node (node (node (lf 1253509) (lf 13825531982) (lf 1253509) (lf 1253509)) (node (lf 62125695688745) (lf 17047715964) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085573325) (lf 1022425977131155478) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007219) (lf 7674674288259443916838) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 927840484519739397) (lf 14027202705) (lf 14027202705)) (node (lf 8120639513) (lf 1080959575597105196) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 1859678) (lf 1777753) (lf 1777753)) (node (lf 139104597410012) (lf 12617318460) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 12550627475) (lf 1080990363332509798) (lf 12550627475) (lf 12550627475)) (node (lf 104465954111648) (lf 8855401024664405458996) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709823778976) (lf 855762001505796110) (lf 123709823778976) (lf 123709823778976)) (lf 3457327)) (node (node (lf 1035923583015338118) (lf 138550545711156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695947) (lf 1035953265466703956) (lf 1695947) (lf 1695947)) (node (lf 1958115) (lf 120956346138646) (lf 1958115) (lf 1958115)) (lf 3506533))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 548869) (lf 548869)) (node (lf 3288670245) (lf 117660227125306) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921869) (lf 139654083772500) (lf 44535388921869) (lf 44535388921869)) (node (lf 1663147) (lf 103364428267546) (lf 1663147) (lf 1663147))) (node (node (lf 1646737) (lf 15033171975) (lf 1646737) (lf 1646737)) (node (lf 11879702673) (lf 136350046027820) (lf 11879702673) (lf 11879702673)) (node (lf 132505178595473) (lf 15234940950) (lf 132505178595473) (lf 132505178595473)) (node (lf 1859763) (lf 7231970444888118886438) (lf 1859763) (lf 1859763))) (node (node (lf 5570207763) (lf 1035926879268028468) (lf 5570207763) (lf 5570207763)) (node (lf 16711622837) (lf 927843783054671916) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769429) (lf 78074720927756) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114775790) (lf 8117540274411494113342) (lf 17114775790) (lf 17114775790))) (node (node (lf 105014166282395) (lf 1135039055815114757) (lf 105014166282395) (lf 105014166282395)) (node (lf 13624713411) (lf 8855464075059188760628) (lf 13624713411) (lf 13624713411)) (node (lf 811075) (lf 114358739402766) (lf 811075) (lf 811075)) (lf 3522869))) (node (node (node (lf 1335431) (lf 3391859) (lf 1335431) (lf 1335431)) (node (lf 12550791339) (lf 138552156323916) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301381) (lf 1144040764222521440) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484325) (lf 7231979448788838760480) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476885643) (lf 2080901) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 927853684028194892) (lf 1482805) (lf 1482805)) (node (lf 1761491) (lf 936838889090973732) (lf 1761491) (lf 1761491)) (node (lf 16712114357) (lf 828759095439196208) (lf 16712114357) (lf 16712114357))) (node (node (lf 10182981059645284720644) (lf 139650459451397) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103916399583387) (lf 139654889177132) (lf 103916399583387) (lf 103916399583387)) (node (lf 9150593986187843141784) (lf 7674593209172499939340) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3293449) (lf 120960238452816) (lf 3293449) (lf 3293449))) (node (node (lf 158336117121048) (lf 1294420) (lf 158336117121048) (lf 158336117121048)) (node (lf 1026930679425286276) (lf 1144027567532654650) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1062975421309026468) (lf 96766955749396) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3260741))) (node (node (node (lf 1613957) (lf 3441021) (lf 1613957) (lf 1613957)) (node (lf 26941189349391) (lf 123159664394326) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232238784527) (lf 1022395190134030348) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040911023) (lf 7010555471708161441828) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723237347941498886) (lf 98964972404780) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 99517816152213) (lf 138549069316180) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 15235153968) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781975) (lf 11812012080) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910037) (lf 117653516222471) (lf 1677910037) (lf 1677910037)) (node (lf 138551150198964) (lf 8855355985369596788782) (lf 138551150198964) (lf 138551150198964)) (node (lf 16980386013) (lf 9396092940) (lf 16980386013) (lf 16980386013)) (lf 3326229)) (node (node (lf 11476967587) (lf 15033172012) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489772093574) (lf 8486430127586663841868) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243941) (lf 9932881940) (lf 62129454243941) (lf 62129454243941)) (lf 3260753))) (node (node (node (lf 335877) (lf 1089580) (lf 335877) (lf 335877)) (node (lf 96218744414351) (lf 138553766936676) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 936826794463068174) (lf 1712209) (lf 1712209)) (node (lf 132507124760752) (lf 107763145932836) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5436088337) (lf 95666437783598) (lf 5436088337) (lf 5436088337)) (node (lf 3825623063) (lf 1135033560538775654) (lf 3825623063) (lf 3825623063)) (node (lf 135804250415303) (lf 124808529248336) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007675) (lf 7674701321951836094524) (lf 1007675) (lf 1007675))) (node (node (lf 14563877013) (lf 139652338728967) (lf 14563877013) (lf 14563877013)) (node (lf 12819308721) (lf 1144040760867078190) (lf 12819308721) (lf 12819308721)) (node (lf 53332555735073) (lf 747675610448707598) (lf 53332555735073) (lf 53332555735073)) (lf 3195173)) (node (node (lf 1026919682161262724) (lf 138550143057966) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14027399365) (lf 1144052857508429900) (lf 14027399365) (lf 14027399365)) (node (lf 1007725) (lf 101165136543766) (lf 1007725) (lf 1007725)) (lf 3277151)))) (node (node (node (node (lf 155659) (lf 3309929) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 131953878499386) (lf 7046832169) (lf 7046832169)) (node (lf 51132727140365) (lf 8486529212276024311894) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389533805) (lf 10335617050) (lf 8389533805) (lf 8389533805))) (node (node (lf 7379454317793767374980) (lf 15435874309) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1080961229026295952) (lf 95668115505198) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085556881) (lf 1022418281220735008) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389599349) (lf 7969849215037097885734) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013707411) (lf 1135006071070359604) (lf 12013707411) (lf 12013707411)) (node (lf 16711622809) (lf 139650459451436) (lf 16711622809) (lf 16711622809)) (node (lf 103972048137830297449857048) (lf 7674512144379207122956) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 140204243271870) (lf 12751454270) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 87421577519247) (lf 139654620815480) (lf 87421577519247) (lf 87421577519247)) (node (lf 8338874188302428700867) (lf 1144040761269731380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 9530310670) (lf 1859779) (lf 1859779)) (lf 3227961))) (node (node (node (lf 1597579) (lf 3539315) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 126457662455886) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 1144040764490956900) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211047) (lf 107762877497376) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887797105876965343236) (lf 95668115906606) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339638464533) (lf 1080976071359070284) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 1022418281623388198) (lf 1728659) (lf 1728659)) (node (lf 1135043461982748852) (lf 7674701315354766327856) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 98966046916740) (lf 1080976069681348684) (lf 98966046916740) (lf 98966046916740)) (node (lf 855787295844155546) (lf 8264952088618760306734) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14765670602) (lf 7674674273965792755724) (lf 14765670602) (lf 14765670602)) (node (lf 3244301) (lf 14496284760) (lf 3244301) (lf 3244301))) (node (node (lf 10805829785) (lf 15436333158) (lf 10805829785) (lf 10805829785)) (node (lf 56630687948871) (lf 8855401027962940342330) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 7674692292762348781588) (lf 57731273252903) (lf 57731273252903)) (lf 3211591))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 34637770743823) (lf 136353804124246) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858300615) (lf 1022407284762116108) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 6936804524210208047140) (lf 1974385) (lf 1974385))) (node (node (lf 7600770206283894702214) (lf 125353251864620) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716973625493) (lf 1135024764445753430) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 15235219512) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164280) (lf 7231979461982978293816) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214797333) (lf 136347495596037) (lf 2214797333) (lf 2214797333)) (node (lf 12819325087) (lf 1144027566727348270) (lf 12819325087) (lf 12819325087)) (node (lf 53332690001999) (lf 82472901722126) (lf 53332690001999) (lf 53332690001999)) (lf 3277079)) (node (node (lf 12013887651) (lf 16643981356) (lf 12013887651) (lf 12013887651)) (node (lf 5436416071) (lf 1144027568740614220) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243881) (lf 7010483406417541988374) (lf 62129454243881) (lf 62129454243881)) (lf 3473749))) (node (node (node (lf 79791760605869320014184452) (lf 12080021509) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7010555477762724118670) (lf 138553901154406) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192783) (lf 1022413882368851988) (lf 62128917192783) (lf 62128917192783)) (node (lf 974899) (lf 118758262374436) (lf 974899) (lf 974899))) (node (node (lf 11879456911) (lf 1080959577006932014) (lf 11879456911) (lf 11879456911)) (node (lf 4228276247) (lf 139654084149360) (lf 4228276247) (lf 4228276247)) (node (lf 135804116066455) (lf 1022438076188426328) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675216444) (lf 7674728343549600366652) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269787) (lf 1080989263820882020) (lf 1269787) (lf 1269787)) (node (lf 12685090977) (lf 1144016572013559860) (lf 12685090977) (lf 12685090977)) (node (lf 123709890961617) (lf 8117360104038119899150) (lf 123709890961617) (lf 123709890961617)) (lf 3375405)) (node (node (lf 88859811084653856798556166) (lf 113261777895476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 9298239990318203011150) (lf 5302231115) (lf 5302231115)) (node (lf 811083) (lf 7674701301061115166742) (lf 811083) (lf 811083)) (lf 3440993)))) (node (node (node (node (lf 548899) (lf 3506539) (lf 548899) (lf 548899)) (node (lf 12416524455) (lf 113263388508236) (lf 12416524455) (lf 12416524455)) (node (lf 100344237589254090412032012) (lf 1144040763551432790) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693645) (lf 7010510433512864399392) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812062219) (lf 16107233392) (lf 1812062219) (lf 1812062219)) (node (lf 483379) (lf 1026919681690992692) (lf 483379) (lf 483379)) (node (lf 8855446076609906966728) (lf 1022438072430329888) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8389566565) (lf 104464745218086) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161207443) (lf 102263507550266) (lf 14161207443) (lf 14161207443)) (node (lf 34638710399003) (lf 17046339628) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043081) (lf 6493974566855176880140) (lf 136903762043081) (lf 136903762043081)) (node (lf 3416479) (lf 114362363281476) (lf 3416479) (lf 3416479))) (node (node (lf 720663361889681550) (lf 139654889250940) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 55531042054213) (lf 7600977394952135344186) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280644) (lf 87970862596116) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440955))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 17047339086) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 1144050660095754340) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927727) (lf 118757993938976) (lf 7449927727) (lf 7449927727))) (node (node (lf 918813498284261508) (lf 117658348077061) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593337380) (lf 1035941174596911182) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995624981) (lf 1022420481317765168) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798679) (lf 882802290967740464) (lf 7986798679) (lf 7986798679))) (node (node (lf 118207768879251) (lf 1026933973664432206) (lf 118207768879251) (lf 118207768879251)) (node (lf 33539064504365) (lf 7896044228741662457902) (lf 33539064504365) (lf 33539064504365)) (node (lf 14094516378) (lf 855760901994168332) (lf 14094516378) (lf 14094516378)) (lf 3211535)) (node (node (lf 15100813471) (lf 2080926) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768226848774) (lf 1144037463137452090) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563297027211302) (lf 104463537258516) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375437))) (node (node (node (lf 1630343) (lf 131950455947269) (lf 1630343) (lf 1630343)) (node (lf 97318524510375) (lf 126458870415456) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405666967695) (lf 1022425976460066828) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510795824) (lf 7010609514903689986084) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1140973581) (lf 138546786959365) (lf 1140973581) (lf 1140973581)) (node (lf 134702322458773) (lf 1117015863494377568) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 124807321288766) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775325369) (lf 855785091249979448) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5972959257) (lf 138546787287047) (lf 5972959257) (lf 5972959257)) (node (lf 17114325151) (lf 8855401021365870575662) (lf 17114325151) (lf 17114325151)) (node (lf 53332690051161) (lf 87970459942926) (lf 53332690051161) (lf 53332690051161)) (lf 3195163)) (node (node (lf 55528894341157) (lf 102266258800686) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286981) (lf 139651667624012) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738633) (lf 8117315072439892623382) (lf 66527500738633) (lf 66527500738633)) (lf 3490135))) (node (node (node (lf 1384583) (lf 12483338298) (lf 1384583) (lf 1384583)) (node (lf 8781505959233624260750) (lf 17047617648) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553310987325458780586000) (lf 1022405086409916438) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023669) (lf 792724800862027814) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 139649654759470) (lf 14026940557) (lf 14026940557)) (node (lf 3825639465) (lf 837765192095219756) (lf 3825639465) (lf 3825639465)) (node (lf 9076770979996205891734) (lf 15235481688) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664527037) (lf 118759872987196) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10671579283) (lf 1135032459349426276) (lf 10671579283) (lf 10671579283)) (node (lf 104466222612656) (lf 1144026467618357300) (lf 104466222612656) (lf 104466222612656)) (node (lf 123709823844560) (lf 101164599672846) (lf 123709823844560) (lf 123709823844560)) (lf 3359023)) (node (node (lf 8486285992611741450374) (lf 125356405981236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679563) (lf 1035945568885194836) (lf 1679563) (lf 1679563)) (node (lf 1941731) (lf 107762206408726) (lf 1941731) (lf 1941731)) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 125358016593996) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 8486529217773582450784) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 7010591498306157215776) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624254603) (lf 16912449541) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 102265185271866) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906933904) (lf 15235022880) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7852564533) (lf 118758396592166) (lf 7852564533) (lf 7852564533))) (node (node (lf 1220629) (lf 1035930177802911802) (lf 1220629) (lf 1220629)) (node (lf 94905178115550791936065562) (lf 1117019159478976556) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454570696) (lf 7674584201973245181964) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3178761) (lf 114362497499206) (lf 3178761) (lf 3178761))) (node (node (lf 855771350710796430) (lf 12080889908) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115941660810297348) (lf 8855355991966666555450) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307497435301) (lf 7305658332095684329492) (lf 130307497435301) (lf 130307497435301)) (lf 3547567))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 90673421238059478307651596) (lf 16107044948) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898083468) (lf 9298276032309361573990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194319) (lf 6936723459416915230756) (lf 16175194319) (lf 16175194319))) (node (node (lf 43433863553039) (lf 17046945797) (lf 43433863553039) (lf 43433863553039)) (node (lf 103916265447603) (lf 123155906297940) (lf 103916265447603) (lf 103916265447603)) (node (lf 48933972254741) (lf 1022431476434206768) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 114361021104176) (lf 16712130791) (lf 16712130791))) (node (node (lf 7895918115861830975622) (lf 1117005966212005966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685107381) (lf 918829987132964910) (lf 12685107381) (lf 12685107381)) (node (lf 68725987057741) (lf 108861046964236) (lf 68725987057741) (lf 68725987057741)) (lf 3178773)) (node (node (lf 1335331) (lf 13690830892) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 1144046259230605370) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108016365720846502) (lf 108861583835156) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457359))) (node (node (node (lf 335879) (lf 1294469) (lf 335879) (lf 335879)) (node (lf 131403519221927) (lf 17047486560) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781587041621250719886) (lf 9396051980) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507124990160) (lf 7674701308757696561188) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 2214731789) (lf 810743599364210734) (lf 2214731789) (lf 2214731789)) (node (lf 9002839869819446395028) (lf 1117018062517633124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 1022435875957178438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121531563521802424) (lf 118759604551736) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12416393367) (lf 1035945570965700694) (lf 12416393367) (lf 12416393367)) (node (lf 1144019321196232862) (lf 8855446057362144362542) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332690018337) (lf 90169483231246) (lf 53332690018337) (lf 53332690018337)) (lf 3211553)) (node (node (lf 125906229469349) (lf 125356003328046) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047159881) (lf 1144039663368699980) (lf 7047159881) (lf 7047159881)) (node (lf 108807456308923179341512744) (lf 96767089967126) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277145))) (node (node (node (lf 1384581) (lf 688133) (lf 1384581) (lf 1384581)) (node (lf 62125695672361) (lf 95668115193900) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178595533) (lf 1022431474689376278) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023651) (lf 8117396146029278461990) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 927840488210939956) (lf 1204243) (lf 1204243)) (node (lf 66524279119913) (lf 139649654046764) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332287348821) (lf 1859688) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104597409980) (lf 7969876249829001691198) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 12550627467) (lf 1117019160351539302) (lf 12550627467) (lf 12550627467)) (node (lf 103366442483872) (lf 9298122882434240004148) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709555343520) (lf 104463134605326) (lf 123709555343520) (lf 123709555343520)) (lf 3309873)) (node (node (lf 1384489) (lf 17047126068) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 1080989262411497556) (lf 13893197963) (lf 13893197963)) (node (lf 1958091) (lf 10067099670) (lf 1958091) (lf 1958091)) (lf 3539301))))) (node (node (node (node (node (lf 90119) (lf 3506535) (lf 90119) (lf 90119)) (node (lf 3825541157) (lf 123157785346106) (lf 3825541157) (lf 3825541157)) (node (lf 42336231399437) (lf 139654620708948) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986468854513834) (lf 104463939911706) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 1384601) (lf 15033491552) (lf 1384601) (lf 1384601)) (node (lf 16174686383) (lf 138549069316140) (lf 16174686383) (lf 16174686383)) (node (lf 123709085556937) (lf 1022431474957811738) (lf 123709085556937) (lf 123709085556937)) (node (lf 1728691) (lf 103365233573926) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 1116991672560844852) (lf 1812127763) (lf 1812127763)) (node (lf 136901614280873) (lf 102260219002924) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526426865689) (lf 5903624713299868942348) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204243271870) (lf 972881980096708670) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 88521357582479) (lf 1135039056419192944) (lf 88521357582479) (lf 88521357582479)) (node (lf 14161584323) (lf 1144039661758087220) (lf 14161584323) (lf 14161584323)) (node (lf 811043) (lf 118756785979406) (lf 811043) (lf 811043)) (lf 3408183))) (node (node (node (lf 1597575) (lf 3424627) (lf 1597575) (lf 1597575)) (node (lf 12550758563) (lf 17047322700) (lf 12550758563) (lf 12550758563)) (node (lf 114912724033677) (lf 1144046261780742240) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 855771897110446112) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624369291) (lf 2080775) (lf 13624369291) (lf 13624369291)) (node (lf 33538661834773) (lf 112160789921868) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430134467) (lf 972867686110003236) (lf 14430134467) (lf 14430134467)) (node (lf 16980549861) (lf 101166881374256) (lf 16980549861) (lf 16980549861))) (node (node (lf 810731505810817156) (lf 139650460065850) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911211163) (lf 6862999539014284247086) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454455960) (lf 7674638245168773726220) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3326217) (lf 13959413840) (lf 3326217) (lf 3326217))) (node (node (lf 158336117121040) (lf 14362591318) (lf 158336117121040) (lf 158336117121040)) (node (lf 1026932878448541828) (lf 963872580610719802) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1099004218327990436) (lf 6936804515414115024916) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3293509))) (node (node (node (lf 122887) (lf 3473789) (lf 122887) (lf 122887)) (node (lf 34637904994343) (lf 125358687682646) (lf 34637904994343) (lf 34637904994343)) (node (lf 43435743043599) (lf 1022398488668962828) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114718415) (lf 7674638258362913259556) (lf 17114718415) (lf 17114718415))) (node (node (lf 96217938911371) (lf 102258474057733) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447589) (lf 17046945876) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974708232082422267924) (lf 11812167728) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2039929) (lf 7231970454783723536440) (lf 2039929) (lf 2039929))) (node (node (lf 2214797335) (lf 123151745449991) (lf 2214797335) (lf 2214797335)) (node (lf 1564735) (lf 1144026467215704110) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 666610817155891214) (lf 16980353229) (lf 16980353229)) (lf 3162391)) (node (node (lf 12013838499) (lf 15301640236) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 8855365009061525962828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 9932963860) (lf 66527500755045) (lf 66527500755045)) (lf 3342673))) (node (node (node (lf 598021) (lf 1105964) (lf 598021) (lf 598021)) (node (lf 105015105904783) (lf 17047519332) (lf 105015105904783) (lf 105015105904783)) (node (lf 53331750412365) (lf 1022431474152505358) (lf 53331750412365) (lf 53331750412365)) (node (lf 132506990543024) (lf 891802893152731172) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 5436219409) (lf 963865986829303854) (lf 5436219409) (lf 5436219409)) (node (lf 4228325415) (lf 139653413060710) (lf 4228325415) (lf 4228325415)) (node (lf 119311441649815) (lf 13959454800) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 7969849227131725791292) (lf 2072701) (lf 2072701))) (node (node (lf 12416458905) (lf 1026943867054456839) (lf 12416458905) (lf 12416458905)) (node (lf 12819308705) (lf 9298239972726016966702) (lf 12819308705) (lf 12819308705)) (node (lf 53332287299617) (lf 91268994875406) (lf 53332287299617) (lf 53332287299617)) (lf 3309861)) (node (node (lf 1026919682362613892) (lf 17047076910) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14564270277) (lf 1008919572671791182) (lf 14564270277) (lf 14564270277)) (node (lf 893003) (lf 7674692293861860409366) (lf 893003) (lf 893003)) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3359083) (lf 548875) (lf 548875)) (node (lf 7046897705) (lf 136351925076026) (lf 7046897705) (lf 7046897705)) (node (lf 59928820162573) (lf 9298185951520720978006) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584194637) (lf 7010501426313609642016) (lf 7584194637) (lf 7584194637))) (node (node (lf 1138699) (lf 15436144742) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 1008901984646594606) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 1022425977802244128) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121131109) (lf 8117423167627042734118) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161191059) (lf 139650057412660) (lf 14161191059) (lf 14161191059)) (node (lf 1116994424494424216) (lf 1080976068271767596) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123709622509769) (lf 81373255860236) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162371) (lf 12751536190) (lf 3162371) (lf 3162371))) (node (node (lf 105014032031895) (lf 139654620708871) (lf 105014032031895) (lf 105014032031895)) (node (lf 1613893) (lf 9298239976024551850036) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 82473304375316) (lf 1859747) (lf 1859747)) (lf 3309881))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 131955220676686) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 9298240002412830916708) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211023) (lf 891800694129475616) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017446539126980612) (lf 98966650789940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538661720085) (lf 1117004868378099788) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972369477) (lf 936839988602601510) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147495) (lf 855780693203468336) (lf 8121147495) (lf 8121147495))) (node (node (lf 98966248267908) (lf 139651668025420) (lf 98966248267908) (lf 98966248267908)) (node (lf 846779546229620890) (lf 1144013273075974190) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14765670554) (lf 7674692288364302270476) (lf 14765670554) (lf 14765670554)) (node (lf 3260685) (lf 14764720220) (lf 3260685) (lf 3260685))) (node (node (lf 123705863954585) (lf 16107421808) (lf 123705863954585) (lf 123705863954585)) (node (lf 98530627489893313900199942) (lf 9298122885732774887482) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798918) (lf 103364025614356) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227975))) (node (node (node (lf 1171591) (lf 1089543) (lf 1171591) (lf 1171591)) (node (lf 34637770711055) (lf 138552827412566) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 1022408384273760268) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129454063665) (lf 7010591500505180471332) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7600842263877932630150) (lf 126452763508780) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702591025317) (lf 139652339318870) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587207) (lf 12617277500) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872496543863466033208) (lf 7674701319752812838968) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825410069) (lf 136347495596039) (lf 3825410069) (lf 3825410069)) (node (lf 17114325179) (lf 1008901980485746734) (lf 17114325179) (lf 17114325179)) (node (lf 1576312652513853518) (lf 84671925010446) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3293463)) (node (node (lf 8338730055520019054755) (lf 16912449580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286983) (lf 963882476215369804) (lf 5973286983) (lf 5973286983)) (node (lf 66527500754985) (lf 87970996813846) (lf 66527500754985) (lf 66527500754985)) (lf 3490133))) (node (node (node (lf 1106053) (lf 12080685108) (lf 1106053) (lf 1106053)) (node (lf 8781505959783715651750) (lf 17047535718) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750395977) (lf 1022431474555158548) (lf 53331750395977) (lf 53331750395977)) (node (lf 811091) (lf 120957285662756) (lf 811091) (lf 811091))) (node (node (lf 14026940559) (lf 1116988374025961518) (lf 14026940559) (lf 14026940559)) (node (lf 4228177943) (lf 1135043456143425656) (lf 4228177943) (lf 4228177943)) (node (lf 1108004270019068102) (lf 124809066037336) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14020088513050138345532) (lf 107764756545596) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1270046982567772170) (lf 1117018060839911524) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12685025441) (lf 7896125296833490157620) (lf 12685025441) (lf 12685025441)) (node (lf 123709890961569) (lf 792711606722494478) (lf 123709890961569) (lf 123709890961569)) (lf 3440941)) (node (node (lf 127005338443943) (lf 12080283700) (lf 127005338443943) (lf 127005338443943)) (node (lf 5302214667) (lf 1144046260572782670) (lf 5302214667) (lf 5302214667)) (node (lf 811051) (lf 8117423158830949711894) (lf 811051) (lf 811051)) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 13690896460) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947084) (lf 9298239994716249522262) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693613) (lf 91270202834976) (lf 7315693613) (lf 7315693613))) (node (node (lf 9597722763) (lf 16643981317) (lf 9597722763) (lf 9597722763)) (node (lf 417811) (lf 1135006072748081204) (lf 417811) (lf 417811)) (node (lf 8265082710607389065360) (lf 124805307940896) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8389566549) (lf 108862791794726) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013756563) (lf 963872583764852794) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665770) (lf 1080987063388209196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136903762043033) (lf 7674566187574735667212) (lf 136903762043033) (lf 136903762043033)) (node (lf 3482023) (lf 118760409858116) (lf 3482023) (lf 3482023))) (node (node (lf 855771900802187414) (lf 139654889267324) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 55531042086981) (lf 918836584202731578) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280612) (lf 7010501419716539875348) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473723))) (node (node (node (lf 106501) (lf 3449251) (lf 106501) (lf 106501)) (node (lf 33538393350157) (lf 14362001492) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707800064226900869260) (lf 1144052859119042660) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 120957017227296) (lf 7449731119) (lf 7449731119))) (node (node (lf 112159649513604) (lf 125354929586181) (lf 112159649513604) (lf 112159649513604)) (node (lf 93091568025198314593337364) (lf 1117005967889727566) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 1022424879364341808) (lf 46734814781461) (lf 46734814781461)) (node (lf 974951) (lf 107763951239216) (lf 974951) (lf 974951))) (node (node (lf 118208171548823) (lf 1035941172919189582) (lf 118208171548823) (lf 118208171548823)) (node (lf 68723570860085) (lf 8412553062806469427246) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 104463000387596) (lf 1810525) (lf 1810525)) (lf 3244303)) (node (node (lf 15100813465) (lf 11677319212) (lf 15100813465) (lf 15100813465)) (node (lf 127008023060679) (lf 8855464078357723643962) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143297191) (lf 7674728321559367811092) (lf 131407143297191) (lf 131407143297191)) (lf 3440973))) (node (node (node (lf 57349) (lf 136348368306183) (lf 57349) (lf 57349)) (node (lf 97318524510351) (lf 131956428636256) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 1022431474018287628) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312604388730732592) (lf 7674692301558441803812) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214731791) (lf 138547391594540) (lf 2214731791) (lf 2214731791)) (node (lf 6936804533563976614036) (lf 1135030262003892320) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232641470487) (lf 15235268670) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905641107641) (lf 104465953177656) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5973155865) (lf 17046741076) (lf 5973155865) (lf 5973155865)) (node (lf 140200551866543) (lf 9298122879135705120814) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690051153) (lf 7010501416418004992014) (lf 53332690051153) (lf 53332690051153)) (lf 3244315)) (node (node (lf 88253503491431971867082756) (lf 112161863598126) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028805) (lf 8486466156383682871372) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738601) (lf 747680007824130070) (lf 66527500738601) (lf 66527500738601)) (lf 3178841))) (node (node (node (lf 1646727) (lf 12483354682) (lf 1646727) (lf 1646727)) (node (lf 1450033) (lf 138555109113976) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 1022413882503069718) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007267) (lf 96768163708966) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 139649654775854) (lf 11879587985) (lf 11879587985)) (node (lf 8120639541) (lf 918829986595848236) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270018969750) (lf 14764761180) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 139104664395965) (lf 120958896275516) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10671579275) (lf 139653278638180) (lf 10671579275) (lf 10671579275)) (node (lf 104466222612640) (lf 8412679166894570913844) (lf 104466222612640) (lf 104466222612640)) (node (lf 1013430876934635680) (lf 846754802251038734) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3408175)) (node (node (lf 1035920284480454790) (lf 126455917625396) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980235) (lf 1117010363385823316) (lf 13758980235) (lf 13758980235)) (node (lf 1941707) (lf 108861718052886) (lf 1941707) (lf 1941707)) (lf 3424613)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 126457528238156) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301387) (lf 8855464099248444571744) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177957) (lf 101165807632416) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403045515) (lf 16912523388) (lf 10403045515) (lf 10403045515)) (node (lf 12550824099) (lf 1080966175754420282) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609772716176) (lf 1022408385884373028) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7852433461) (lf 11140841510) (lf 7852433461) (lf 7852433461))) (node (node (lf 10182836929063844724740) (lf 1080966174076698682) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124557991190806554) (lf 139653412601900) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1008925627905540248) (lf 90169349013516) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211529) (lf 13288325190) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 12483543098) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 1144026468021010490) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705543946405) (lf 91269397528596) (lf 134705543946405) (lf 134705543946405)) (lf 3178821))) (node (node (node (lf 1155205) (lf 3375485) (lf 1155205) (lf 1155205)) (node (lf 90673421238057828838834188) (lf 16643981396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1695823) (lf 1144050660229972070) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 7010510435711887654948) (lf 16175194287) (lf 16175194287))) (node (node (lf 43433863536651) (lf 17046945925) (lf 43433863536651) (lf 43433863536651)) (node (lf 101716973740197) (lf 125354929586260) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610133) (lf 936845487771353136) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130775) (lf 118759067680816) (lf 16712130775) (lf 16712130775))) (node (node (lf 963853893275631750) (lf 1135020364117164037) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16980091067) (lf 7896125293534955274286) (lf 16980091067) (lf 16980091067)) (node (lf 68725718556749) (lf 114358605185036) (lf 68725718556749) (lf 68725718556749)) (lf 3195157)) (node (node (lf 2617548835) (lf 13825065004) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 1144052856300470330) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1071983720075411622) (lf 114359142055956) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3178833))) (node (node (node (lf 598023) (lf 1294343) (lf 598023) (lf 598023)) (node (lf 105015240155279) (lf 126459138850916) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071971074416656526) (lf 15234859020) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507124990128) (lf 855774096133701668) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3288473613) (lf 837765192095219717) (lf 3288473613) (lf 3288473613)) (node (lf 9002857884217955877012) (lf 1135032461027147876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 124807858077766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905708208312) (lf 120958627840056) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14563877015) (lf 1080981567239487574) (lf 14563877015) (lf 14563877015)) (node (lf 12819341497) (lf 1144037462332145710) (lf 12819341497) (lf 12819341497)) (node (lf 53332689952801) (lf 6936723447322287325198) (lf 53332689952801) (lf 53332689952801)) (lf 3244321)) (node (node (lf 810740302977712260) (lf 126455514972206) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13490512069) (lf 9298194953222417596492) (lf 13490512069) (lf 13490512069)) (node (lf 108807751456828358694338600) (lf 7674674279463350894614) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342681))) (node (node (node (lf 1646725) (lf 1089620) (lf 1646725) (lf 1646725)) (node (lf 11216124826914795094032) (lf 98966650126380) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178595529) (lf 1022435872735952918) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023635) (lf 828753597209968678) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 98961684070407) (lf 1543675923) (lf 1543675923)) (node (lf 11511308765289616048152) (lf 918833285130780716) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426882133) (lf 5903597691702104670220) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104597278908) (lf 882809987549134910) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 837756402512576650) (lf 1135033558861054054) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1597507) (lf 8486511179185817124916) (lf 1597507) (lf 1597507)) (node (lf 1013430876934635680) (lf 107761669537806) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3375413)) (node (node (lf 3288670247) (lf 112162668904506) (lf 3288670247) (lf 3288670247)) (node (lf 1663171) (lf 139653278367828) (lf 1663171) (lf 1663171)) (node (lf 1958059) (lf 10067181590) (lf 1958059) (lf 1958059)) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p29496 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11481f90790c361e44474891912d6087c7a381eb0d6e18d43cb8253104224d43bdc77b0c7a41941284791913e41b483a907905220d1c37181d5123a238411083170f22213483788e4923b227c836907520f207542c0801d0c361a64037807d03e60d1c371803f008a087c48e8f470f2221343f9876d107e419c2cd823f0de217f431d8537082210ec497491d83aa41840218e41123941e61a39073a0da41ca83bc1eb0b6141d680988f906762322839c6990dc6011481f88c1119223347a386130e3541b6836906911493ed67da8250a0e31dfc15a82f30db541be34a86130b021b8c3f9877f107e166c15d84c10de141b61a6885ca0d71a5430986eb8dc61baa830c58b20c141a635d904aa0cf1db411d906584ee197a6e8ce4d1ba20bac71e47838f061dc64108770a0c739646d782ad1d951bb637186ec9e8f088c7a350618d7a411282fc1d51cb1417631c865ea0b7075472547bd90421ef238dc71b0f2140f60208043207941661518688a0af1b941118349062d415615a87f98ff220843c14e4183d63902829c77f05691f4e2d887d3062d41467d38796a09f36c41568ecc9ee33dc4339504d8c7a120432e504b8c761c1a824c1d51c79411e31d83550e0d411631c85bca0871afc28886d8a08318fc143865ea07f162435185a0a07b0c1416e503b90421fe2061c04701851c86417872100d940e63e381a30f361d8a804d00900d940de3fb8837108940d6273819aa03b06a480e850aa0671f5c3a3c83b0e8d40c628d808ca02b059c80a482590862094339502f8346406e80d874a8fb31f6439fc83d0e7d40b65808337161906ae3af81aaa05703fc099502982be04ea7cec1a10e573e7439550278786118a812c49301191e2641b8788a0471a74413c837104e19ca3edc82f0fb540863ad873390761cca80fc1a3203b1f6c80dc82f0ebd1f4e402879689bb1ad426e87d30b5d406641e872aa02f05a480ac0f70119404e19c83371189404607c808ca01f1cac41e8748a01b1f242625009a0121c82805c7db201320bc3e1500786d6197a4bcc97712f20232802c0ef0119400e0b5808ca0030a2c144808c8637088419c831a9fff12941c583be9ffb191c1fd870d1ff719fc2964fc98c923f227fcc6c11fef19043834fdb9fb61c1a3e8c8370fa13fd62c98e6a9fe705ac10d8ff181f602323ccc79d0f31201641088049fdf14dc29647b58b021fcc3da859b0472106a7f6c49b107d3fae29a867f0e191fae42187ea9f63160c7d84fe981da03327f3c6010d0614ca7f2c3ad0b5d3f8e31086fc9fc31d6c3a9c83b0ea53f7e3b087238e4601b27eec75f0f1b20bc3c6478f8fce1e3a1abc3570e153f6e3408328902718fc33145f1902617c27ecc63b0e093f5e2a28fd70bee1c027ebc5450dfe3f5633c852c9fa71b0c3824fc18d0e0a7c1508fc10a693f46297868706611c5638a88408e371c6c41f86ea9f9f032422f4dfd810a02240dd47ef8c761c2a38cc7190fdd148674f82eb1bf9147628e80890a413f360bc8f3689ef05e479f44f189ee19fc27845b58b0616d27e5c58b0c860ef436285c28de7186434b86f29f930d5c3834fc78422168a7e2c58b0b1e07d2407c71b101e17c27e1c4011f830ffc01a43f787ee0fcc01a4fbf8b8a16c27dec58d0b1e00d27ddc8470f7320843dc4fb982f20cb27dbc5490c521c027d9c6530f272104421881a8eeb18447d986530eea213440c47778b121a9c31285a28e2f0894138444784f21952129c5830f261e5c38a87170eee200440982530b6a111c2f84fb58ef2200e41b88029f67087c13c8250902320442f84fb1875a16d23e9c80510421f4a7d7c223052a0c7a7d6c17906613eae252852c9f53129427c4fa790421dea7d2c1f30c8a07da7d1c05303e619147c04723902e1c8a170c0430422070c0f142d785ae19ec1704fa1829a040408f81a51f3f1cfc7cec83d0eb93e6e252852e9f3303740d0410d821e04343444f9785320ca27cac58b0b6e181a717c1c303c2077c35582da9c57070c0f0438980aa0e241f883be9c5338a471783cb1c5538a61e883d71c51098e1318327039208aa7c9c3df07c210ca7c8c00f000213041cc4f8f80a6085404641278216049a7c6c10b02c6049a7c5c3f50c0d3e26042808300e207dc01983c29f0f38ec3278e329f0b0d9470d40b3807e02ca7c1c36706e23ac23b2c83d0ec93e061088053038607da12cc2591eff014c10981f89efb003c003800100da0ebc38e87ab90761eaa7bdc6bb1eed3de6243808c9eef19241a987069eeb189435386fc9ee70c2c186808c8bdf17a4378883f0e361e4441183170bde19ca2f4c5e30bd219cc18b8f71904e20dc3ca4f6f821204b27b6c0810a3d20563dd85f10e3220527b5c4a309fa13727b4c17502ee00d27b3c4a51e8214d47b2c3ff0781126e4268790892b1254042849a9ec70cb419585f90cf61bf27b0c3310453181411382291e6f3cdc29a4f458b021a7430b8f449ebf0a6416f4f5d89fa15a27adc5890b413d661fa85329eaf0c1416d4f5587ce1b627a9c6a10dfd3d462528f4f87f614b27a6c3fb0a693d2e34c861b06761baa7a4c8430f253d1e14983169e8b07542cd4f438e6620ec3df4f4187f63cfe25285349023210c4084f3d86aa1c2a79dc29506393ce61c183df0d460e9279bc4ab095a00d279ac389078d) (ReplayFast.packedGroup 6 0xa6434450d58c261a5437450d3813602ca833c3f520cd434635e85c0a19f0ef422c50cd877a16ea865c33d1f2d432634490c7870e0e82862c6c121871904382509f8696427a860c3050db542ee3ce87c28b8316ec2e085f30c8a3f1c85d81f2a17f19142dd50bd838e077a424c7cf109142ee0e185a2a1730e0c1df47198a7a41fc2338719109142de3758fed06311f3630a84fd0d36128c29c83970986104c3dc87cca16b152484750b38a321b623d4c3990f5201b2858c6250d4e1bea857c82d0d9642b63f88830873f189c1cf8f5aa12b189484a50ab813e032a854c7151065429e08890a582ba04ea851c1b91ee5428634785c70d99427e11283288efb075441a427f8e3e1df413f509d8b8e3d9e30a8f66a1370e5c78c50998c4a3d6a84bc7470e2542563538f5aa127145c36f50918a8a1bea847c6290df53fa604f8fe8a11b027c066508b8bee1bea844c47b07e21162843c6bb0e090a161428283011942161a990838c921c2a840c4c30f9e1fea83fc53d20fb1864374507b8c52151c37d50798d863dda83bc3fb0a8a14b283ac6290df941ce3238fd2a0e303e40dd47198e3215a27aec53b1eb9419e2a1852ca057067c1bd50158d421b6a7f2c03102753ebe088813a9f0b1a4428286ca85031c7c3be8280895313c427784a902753d9e1cb85949e8f184c3784f3b8a021b2a717c21703bd213635d883a9087087c2f8445b8bfa116a420c383078520f640888009077191c382483789fe1b2a41ac69d20e11f4e42087d284a718dc12947b58c2e1ed22f7c6e30bdd20be02790668dc3008437044dd8b0613723bac2790ee917a60218e2e8bcb17942f445a18b121682416c6b51fc920ae02a8f6690531b947a34821809240aa40fc21b20290c6e372831a902f0d247d7480b86ce3e122d9c5830b6516562c08594823f00e408f45af8b0616ba0ecc03b03b1075e01d81d6873700f41cd4399807a0e621cec03d073902be01b80ae815700dc05540ad806e02b2058c037016104ce0248132824700e409140c1808e0302062c047018907b602581ec824b00e40924121807204823ffc6e51e750ec602683b0876701341d943af809a0eba1dac04d076916c62c185b08feb210c3fa4725909a1c923f8c84d0ffd005e40b80168f4b205c3d2472f902e1cba39cc8170e711f1640b87c48f63205c3d847af905e202a3d1c82f0f451d2e417874a8e8320bc3a0479d905e1eba3c2c79d0f091dce3ce87728fab1fc43ea47cf8fe21f3a3ddc7f10f7517c641085f0901b208440f47f7906e20d23c0c8370f011f2e41b87ca8fd320dc3fb479b8f361fa23d4c79b0f511f7e3cd87de8f8f1e6c3e347b38f361eca3f3c7e710191df63f3877c8ed31f9c3b447678fce1d9a388c83d0e211e8641e87a08eab20f43aa470f90761c3a339c82d0ce5208e41586728e4f20a43394725904619ca036c72700d91c7e392806c8e3b1c7c03647138e3a01b200bc713002d1c4638880169f7f18b42c18fbe862f1b9418b431f8dca0c7a18cc6e506310c76372831c8dd31b8c37446f18dc61bc2377c6e30ddd165e2c085968b3316042cc459b8b02166a226c055089939060278e4092031634480502980a240a27f4c04f1fd141162c5904491f3188c47c4fff80aa3ffa1abc64906ad3e8e1088fa29f4b014c7d2506f81e602ca7e3c5891f8d38ae1088e2a84c702941314f8d80823e32093c041024d41b604c80b283e7014c0f941f580a607d20fbc05303ed07ee02981fa878701541e143c780aa0f1a1e0c05507810efe02a83be878b01541e24f3580aa3cd20fcc05303f1078602181e0816f00fc05b41cf8b1e073a1c6c58d071904b6020812c8253010409440cf809e033a2e1c58b0b853dbe0208f6e827b014409e413f80a204fa0a0c0510281034602780d08197013c06540cd809e033205ac03f016902e601f80b882570104095413b80a204ea097c041025d168e2c485a28b4f16242d345c18b1617022dfc58b0b7d16f62c585bc8b77162c2dd41df8086077a0f3c04303cd078e02181e283cb010c0f243a3808a0e8a1d0c04507410e9e02283a6874b01141d243a9808a0ea27a5c6e31e9516962c485a48b5316242d4444f809e113a012c04300493f1630f903e9e73014c7e24d1f808a3ce211bc2370466347a387c70f002d419e06580a1207b028c303438b878616341c58688a063129c25480349ecb388c77985671de9113e077844f1c8111362268f64a04f19dc33e86d89c83028c06649778d461b6248ec61703aa08ea482c05509e116863518f550b411b8601683fd204d1b7e36f86750dc124061f183e7071923f628c9030804b01d401281e291f318f423e8662890b18f4242866288ff18f423f865c80df410403748f5860a0b5a38dc6e30e3523960c1853480df01bc470c6a5060a40f446ec6810db52106460834911911fae2c186350d6e41da3e9c8cf118223242c186350d6e07ac11187d280df01bc834890f00de41a4022903f12ee227c836907500de210483488f50fd6010c0ea8e60908341a4460906d20e61fae1a489268ad715ac3c8c7eb10811dee0da837a80df227c83690750dc6011481f806f003a01f41a381f320c21e4446e890111f224143098223052a0c5c0f586b70c6a1e5c12988210ef623f23c8c06f00fa007444f906d20ea07cc83083470dc6)) (q (ReplayFast.packedGroup 6 0x6a60d4875d0e7e047a2efc05900b6017c80e405d9b0e012c6b3804d1b06256c2d585b92416363463591992412012c6b3804d1b06016402d805f00ba48446ba86c9129e04fc04481591a9206a425e875f1afe1ebc1c185df0b220e92908c15d231604fc14e81150d11256e6c3804b1ace01346c188411afe48447c08d5d0b4e36342c9894912b613fc4b85211a422057436f5211827e00bc36f920f842a07da4accd870096359c0268d8312b2251c27f8969241621046bf84bd1a9248360848159027d482e2dc86d8a41315746c552078386077a739c24f1ce5481617085bc844f0a7c1138328a40704ec27b813ea34b1a3c8d251b38d7646ca900c0f901f60de28ffc0eb2155196e32d86590c0d47f6028804f033921a6435886913360d347b0c1791f823d828fdc3f50a8614c27b0c1791ec13f063438fc0a3f30d3c3f751f78cca0dc436f51f59ee61b7a8f9c5fd0bee19728f8c13b09e147be10c81e6a3db1ce43ac51eb8c7646ca333d0010ccb199c2f98664a3d3188c245865c905b160c41651e78d423f8a8f2c6e921521b2a8f1c29123c31ae439251df8d861c228eec6a120f5476e8e38650a3b30eac2328458a15f18bc2c185cb215d475e0ae8140a3ab1fc441f51d3908e203432851d1869e440a7e0c53508023f028e7c4a509dd0ef61de86c509dd06ae39081aaa39b13dc0bc86050661472e2e886caa37b05e419551b3869e1c1a848c3f51e7d27768d185968edb468c36546f58d9642b42d745998b3227547ed89e68b33424435489d30a8a166419a89b68b33424435489d305261a9c4ee89d90dea3edc4eb83970d42278c33c91b30e0218844db89e1044207542e891cb0fe6166237ad0910d4e277435089e30d52274c33c91b306661bdc37a833f237a26dc4ea8617044207548e587f30eda165c11d85d10b8e09dc4f0905d13bd472e24d831d02da14ba8e4c7810fee209c15b84b10d9d471e3fb881ca3771b142dd5091a37627843109090a38b18e432e51c3a27a1b420d7c1af0a2615f28e0c63b1fa546ee8dd85450dfd46ee85a89d70c1e46ec4f191c123660ccc84885f70c4a1be44db89dd0ba20cfc4ea82210686274c14981d52386165c25087f309360c740b68532a3871b942c0829303aa1c9c81d8596a3831abc4ef90c513cd46fe2f88726a37b0d0c19f89d3052627528ddc54523753d567aa83a8a3771bec2f991bb0e0a279a8ddc6bb13cd46e61488724a36746cc4ee869b13b146d61a186fea36746d48d989d2a36b46d44f28625236a443c4f251b784420c5a8dac69713b146ce34f89d8a36318a488751af844226da8d6c3ff074546ae34082d8a35305ec7af82d902c604a28d3c7f5103546962e88594a3471fd441951a18d320cdc375519f894a1a228cec53b0d2e1ba2818c495093e03bc2314135805e00a409a9030a337057436b86d5027e466608a81130d11465e04b80e9016546561d791938f661cea8c8c15f09ce04f28c7c5f30bfa10da21ec43d0bee10d281cc0e5207211d28c6c161025107b62d681eca317057410a830e8ed716b40f683b50f661daa8c4c03701c21c4a8c3c54706894616166812a88c31ecc3a8445b88b611828c1c5671e59460675d84491ae145fe07d849ea2fb0204292517b8856127a8bcc0f509390d6e324835b0e1545de2f985fd087145d60b48524a2e7193c79951718b8a0e6a8b7c111205145b689781290a4e1a940864fb38c1a3eca8b5cec30abe3af28b4c3d10e41459e3548702a2cb10842168606a2c720143935161822e1a228afc0ff0241457609091271041456e2b6851ea2b308440f9515789ce04fa8aac4cd0a3d454e0858128a237446c0905151820204828a7c0990169453604880c3015a452e80c8734a293047c8938132a28f1b0c38340c5812203128a2c10702e204cc3a587568e5305c43a98728a287025c07480cca283085c0f14fb39f661ba289fc147226e041c39b874b02653dc625284f290533dc4414513d8e4a20c289dd0370b2944e606c80d71c3144de04a80c299e3039406d8d509963337465885ad19e144d625d81208fcf1c7c3f385e0a267186c34b86eaa26342a43765031a06213ca420c3df108144be0b2812ea25b05a428f8085037544ae07880b8a253056c0a051278e7e1d22892c0e901710d06354834105321bf42fc832ea2470824391512186560cb4340911f8bfe1c1a88ec6152215446e3978742962f2e0460f81d5162d4466088813c97472e8c2338b9ca22f17fc19850cd8c861b14866511583aa1a742cb5113866e20a27edc34f067e43847ed86fca2231abc413510f8d520d0c37e510d83aa0ad2587c619161d442e1cb859aa2130c8c34445218a423b8287ec51121f9441e3628688a19f11ec1f88643219d441631386ab1eb5434635190d0a1eb1a6430d90f4a2071aec3845101812e00d287fc61b0dd13e5e1a7833d0e1617fc7cb50f1869643c287ec6bf21f143ee35d90f98d4a0c1436e50f782b204ea587c61b161d43d619d86f0a1e7160c35b8826908718dc42150f1844a432a601c68d0d2e300a877c725107d3f7e7ef81a0a1db021c29350eb83d63a52874c68d20fd3d5e3528f56a1cf057c0a050e5842a07e2871c083010e06ea7edc5f30bf23f6a870c6750cf61c1c2ff8328a1bf020424f50dd85320b6a86dc15b0275436625184c2a1af) (ReplayFast.packedGroup 6 0x51c928529b8d7e3db294cc6d50dae043294bc3e108a60efa94ac42701694a4e3b081a29f4303d47d052918ade05a4293528f812201ac80c873f015a0e4c090528d88c20eca945c029016513b62768508a51303c421780b4a50f03c405a4f9f823e3e7c0d0528587060f7c1d05283884e125a940c3e70a3d49fe070840b015949f604980aca4db0534936527b8d8648d292dc7c30f821e7480c925b24f30f341d75277828e40bc099527581aa102c222914ca233060488c52738122035406152718c3e197a937c3e3077d49b607f9224a4d7044409f5269831a48f2933c4d9075d499608481930279498e084805ea4c3191c385525f89b2457292ec3e90ae6149292dc00f01594966085922aa2d301348b442cf821a04a215fc2cf057e1a2292bc3cd088211d292ac4110159494e04080850a4d49460248fde8b6b209440085b4801b0034056524f8d7e1af41e147a9809a0e043d442d1857e078a160c12b05820b44344524d870621041df924b8c8616f28a8c14d22a149261648f8c8137026c04e8606a48f111406152458422481a921c75f0341490622180c2a42300e4908523f870216b41d8523d82be446291dc03f01e2023291cc7590e5e02b291bc3cb07020ebc1cc87a10f5948d6323870ca4671a343754261870e0e9a12bc25704c2181a918c4d5026548be01d814b00920f74891522d8202054425d87d982421f64284522b82ca04a27b6c0851ed948a610c85a2a2bb051407f915ca24f449c09040058f621c8c00283aea44f028412b80cea44b068c7cf8120a44700f41ea8722a4430f9421283a0a43f0254060521d85a2251290dc5970feb1fd4400521981ba02c27dec09f1f7944fe06b913ea42f035c63352158816038405852138556053c08f52118e461d0c090520981d2025c0655205812602aa8a0c5890b1e45028c5c1650a4d45ee07380d918cd455e0ac81090251407607780971f4310ac05a4c5781ba039462b4f89812e033a6c4c16b1aeb0f8c2934d678e9a04ca4a4ccfd0b12162c4a44d5d82c204ba6a7c14b09a633be09990330a11259e085812c929325244b38cdf8b96174452f4c8381aa1c8a60fc72b03451c0e2c4858f0e052fd62e385cb183d2fce01480b4931f051c099428181c60a024b8c5890b162fd42e38bf292d319f434184f292cf16242c58a690b8e29824b0c5890b1a0e924add019015525664378871011925561f283a2929f0bac63a49498b12162c4a3ca6314e21714535494582c604ba484c3e501ea109c24f490394aa171452b48ff81ea45ea429c0f5092d213e1f186d88f4b05dc0ba8fbc8e0708640f145df8d3a164c15a45b799be33bc26a8c828b3f03ec24e439d8d4e1c0a02bc04900ae353216ac5f30bf209c2091c1cb0545017e0af915680bb057c273805b87c6148a02bc05d009a360c02b84e71b0e16dc16a8d4900b635fc68f83830b721aac2cf8d8c80b70b546a485b7009a360c02b84e71b0e362c266805d0096359c25e885300b623fc02f839d0b220b846ae85931b19017e028855d0ab635546c2815b01f202347c782111aea0ab46ae405b897a1334005800900b6017c15286a9024625543a187450f4a1f7c1cc8509080614f42a9854b1b110b562db804d1b06015c2738d8700ba3dbc16a82d10d4a1aac6ae8d750b7235fc6c686c90b2625c22dcc383074916de0268d8300ae139c6c38d8b099a01740258d6701160edc1f083df1f0207dc6c68d851afe3574017855b0b260e7425e8d491ede4634355857d12cd0e76005805b00be14241ce84ed8f4a1f7202bc05d0096359c0268d8300ae36342768d870b72022404583df028204fc6bf802f022204240fb8d4f1a9216dc25e894f128a1b242808d75128e462c0da82a51f4235522dcc4ed1b0e01346c18d8d0b7204fc0ad815902ba35246ba86df0d92253c4b084bd097613f46bf8d8912d20e0c1d084250af916e602e804d1b0600c408483c31a9216dc2cf86ab074a35fc25e894f12921b242c98d75059e35722cfc05d0096359c8c58d750d92253c48484bd055a35fc6ae859f074916de0268d830096359c2db86750d4a347c35192051afe357425e8593129113b60268d830096359c6c6805d02be0f8c09f852302121a9468f86d70d4635246bf8d7505c235741568593120501760258d67009a360c635805d02be139c1f1813f006246642dc83c280bb012c6b385df042a1b7c6ba8d871b1a1b24635804d1b0601746aa895b109e13b4384898e909f012c6b385df042a1b7c6ba8d871b1a1b244a7805d1aaa056c0a08961036a13f44ac45df98d601346c1804b1ace01746aa815b0bbe35d4427813f005e46642dc81f6909f012c6b3815b009a360c63584ed09d646640e5813b03ee0edc0d8884f1f1d256e0ad8189028204ec08984ea8bbf01746aa815b0096359c0268d8318d6177c4ad84ed233206c409d495b827e3e242dc919890af0fec22f45df80ba35540ad804b1ace01346c18c6b0bbe07dc01781cb09d604fa2efcd870096359c0268d8300a231ac2dc920b1b1a4664364813f10ae0edc04644eb89d613b4344405d833e012c6b3804d1b0631ac02e84eb09da1a248cc81cb0bbe07dc0fd80870426085409d835106f5177e0268d8318d613b42758689099a361c904804b1ace002402c805b241636342ef86c91aea462c15282c11a92))) (q (q (ReplayFast.packedGroup 6 0x211437653a38eaa05ba9cfc6b3273d4e86510931914954e7e14891c8a73b18b42e586af0b614e6e36191cea73314fc4ff539788e6037432a85eb082d4e5681081a2983f024c06e8c1ea727189c7ad53918202047a0d4c101029a06a29c7c039007a13229c6c5cb0d5e1b323b1c79b0ec54e2e3178652a6e7160c9b9412d821a04b29c4c3fb0a614166018803320b14e1e23492cea70b185c2ca482389861f3c41153838b0618cc2f845e98bd20b5a9c0c633101d20de3488836a6831a449a0537f8c5e4dd29bec39723494dee3e19256a6f3192c22c48378d6220da9bbd1fb1ef23da29bac4690ca1469e31785d10c160e5c23491a5234e19429b9c6b5104d4dc632086c10b794dbe27f84c4a6b7191c9ad51c98d2247229b6c3e707414d6e1f8935aa6d700b4018817ea6d3121c1d2536787e210e27c5c6231f154d961f68418a6c718742f85361900a4c729afd2c914d94d760b19152a65707ac995535b88f6117a617cc2f0b8e30e261ec5d118793fae19885ff0c0a3faa9acc67f0a69026e04d80b4a6af1c943f9535587e23e9a079c0f301714d4e2f985fd08650e161c283a6a6a30f9c1d2534f8c62194a9a6c6bd0b794d2e0ed8034a65b3d6c99683a0a6930e141d0534780da1f1c23a53458d4643442d185a707be0e0c31383a0a68729e452893418d6213fc367533f82ca04aa99ec055077600d299dc08b0a454ce62fe8534a66f171462053358fe22062999d06d087130b62e58c2c814f029c04c8438a6630144027819aa65f4a147ad4fd19fa21814298532d8116077c2d1532b8d5e18b42e585b1215a1b32964c691259108a61148fc106613f3e06481989f4f192c7e740b7813202da3c5c223052a07ac17882511f4e1e2a69bce61047234da8d5c675235504f60ae813ca65319142de53278c261a542cb4fc38d0e0a747e18534a64b14bc29884ad2647100401a4f7989560ffc296448d891a3de2990c33913813ed60f58fb526254c7e35d8706a63b171c3f5531b8d3a17449865319894a419a98bc5f30cea1c1a90dc60b0b8a486c98947738ee6212a812c49120494c568d08fed22254c4e2e287eaa62306d41a88378a36f0a4c19a91b6802f005c3ac8170a61f0bcc1ba530d85ee1acc36645b58b0616d2975c14d25d513b61ea84eca51f05349475225829a489292dc0e124b51ea61e587a88583058c1604005809a00123b5c3d10ed542be35a90aea337162c8cd438b80aa0e2a978c3d925e1436634b90d8a4ef041c93b530b828e068a09ac07b026943de08490f68eeb18c43ba45e9842217a2980c641260114361ee850c824b053c09252e787ca4b9a808c05120213f9e2158fe6a483036c920524781b6491a91fc3d7247d49361ef924ca463052c918514d81aa45320f6c20303d942ce35e90b2a1431abc850530987ce148a97ec15f25f949760b4925c85a30864168526582b249928d2c60b234946160b19184905b18cc41640c581aa0312983c21703c144e606d913899e3039c6784b0f8c1a2c3a410c1451041205e372881693ab21a44ea52f581d24bd2982c16122a5015e02380568b730f7c2dc4f8981d23e22981c3e712c142e61ef90b8889b0f842264fa383863e8a715c0431c554c0636085baa5b70a7496d47d982a21f6297fc6bb1fb1400e10d9002a5fb13a409f4787904a1e1c17852ab87424aac1d252fb87b2039c38952f981ea02e297bc3e90a4520263d08808a5eb025c8a1864b01954bce024814b0e41489e35185a2a07b03b40679227207944d6080815122694bc62ad844508e94bbe0ab8720a5db4a2c094450d82ae1b2428650ab81e641b27a1c0ed2155000e7a184748003000400181708e571cac7cc4125855a0492975c4c124494ba607a842b229d1f8639787e0a53f059494f8128a5cf011407a8427011a009c1d152e58d7e13e2971c0ef019d4b8605380a50c0d4b7e12489b6a5bb03e424f529581ea4a5296dc29b006945660e19158a5b30e0c91052d781de125a96ac6230c0d4b4e79b817b006940460ad901089db13b41cc52d184ae03b441750d98a7e4362967c3ed08254b36367866b09854b2e33c867f0db945f61f083c084e702148be426d84e617fc13652c78b0618b4407439d8c4a0e727f3c42d01323f9c04d52c3895a14b285bd0b7145226a221ac4350872189c2dc50b7945242dc29d89b2a57303ac84650b7945226927fbc0f120d928a651481b50a6e4b0c96283f525723eac296867f258e1a5c5228ff714b917962f290b69fef48d47fb904b220628ac52a8a5714b24b2635a84ff215d4b1e0da8a38a58b28e429f8a1aa58706d452d52c18c7216ea95fc67f0cf21b62514c537145214ec29c8a2507ea3fec29d85370a7228941fa92b90e1229ea514c537148214f450b83f514514af60b892bb8ea61cf2514d2b90a5a19fc2528a37148648d48818ff7209628a451f8a3b147a1ac4280868d215d4ae60c28530a56f0f4c1c0844124cd457e0a2915ea4b7495c220925aa56b1c8c3ee850aa567116c42092850712190c22f52b187424a141c28458a49703940d55161877e492c1e1411982324582957c40d255b024406a80aca557189c2d152a9870249e2953c44124f14a962ab854ea5470f5c39152a1807a0f4c391529f8046006c0b283e90119307e60f80aca53b0f8c0465241812a4902928c03701ca) (ReplayFast.packedGroup 6 0x51ce2c486ab220d51c614a9077a84e27422e0c6b3284a41dc0d3850514ea289c30784710eda299c353862523b617045375077a84a129483b854514ea289c51a90b1234e299a99ed319034d441e8838fc3053a0a6c0bb933d21dd476e31685cb23b551be317846d0ca12cbe1a48b2ea8db1e5418e54298d2250a489e546b812a4512a34d0a91f094c7686a91d52639519e1aa8ff8a15b1acc2e59421215a3e12a32d19902754ec63e593b0a8c70e3c84a4ae595ca172c57554618d86517e1aa8708a3b7476c7c2545d8b96458a898c6b305ee0cdc89886cea0af0a5482b545b8dd241f43068be2a8b31a442e8882317c5515e5c88b87227b160489e91caa29303fc8a4545584460c5aa29ca192386291a1d1c3830745514606e8fdea89f18643098a1c99df052c67753ab8c324eaaa0cc30106065062986c693261917c637282210c2217c28e5c68f2395513623684711785512e0718fdea893272c19a89f8a88f0a1c1a8877a9027122c40954458b9620b2a21c54b1e9d51060b6942ea11714bc2988679211550ee9e2907a896712d42598db8a7e7150c9f953298d8a4ca2a1ac08301020c3a604c08718114dbe2a19067286a15e433c868726dd204e3118812a86b15e497b857aa84712947cd94230a6950ce2fb85fd0cbd508e2b885f710254bee329865125f61b2a8b1c58322c61faaa0cd0250cc906be1449025035e15f42879000876f1b1431c83b70b754fce245857aa6230a1c98848238b020e5c41153f18eea29b29a1c6910d8e27f417b9342a78b19e483353a98c4e4e6e3559358a6df0c0c0b282daa6b31a449e2534ba7e23f4a997c54b0a59470e3488581288146fe355934aa2671fdc348858122651dd62e581eb0ee946ee36184a51fa617f49978f3f28464e6a8d4c11d05ad44861118f06834f069c89089a8a2674ea4413512186aa2972877c6452375170636285c0a10307449f94fd59faa1bea3fad31d0fea42727f6c3fb26b220ea783c3171fda1bc2613c63924e12e062c091be8edb1a441cb876c96ff16044124b538c1a1b8c34886e916ba211c422903b0fee4ea2596c6ab15912b4e348936e834f069c52e8fdb14b6069c5a98a5d1ff247e4371833d06662b4c423884506ae201459682f728764e7a596cb7f170250845964c238c1a1ba25a9c1a714ba2d4c8904c0981020a325fac29923512d4e5a981a696bb160487790d487730ee41c64b5382f226a25a0c16703752b4e89989c4959313fc3c4c6912831069e0d38a070f122974312910f23be3fe414a86b30dca1a44a198a4514aa27cc25184ff0b06172c17b91c28b833d6c94285c08f1350d43c48a07034e2b4c29b854714ba294c2e88f0f06922b2425184ff210226a41ad8b4095932b241ad8b5295a7069c52e87090cea1bec2f9870a8f131e2450386c7184e3fe48ef8c230a3a30245fa84ff1e0e0d24569835b16b951069ab937ca20f1294883543f87ea151c7ea90748f131fbc52e42f183d61e543c482f0a87b3f5483d5439805e05faa16c5cb0d66200c3fb939d05ce1b325adc6212081069ea168b5b140d06960d28069034d2d6ea1c94350dca0a543f783491ff250f45a98b5d16b650c62c19430a87b0d6c4d4543b8b062952a1cc6c7286a147437286910d660a546148c0b094613fc6798827108a4ff458c54378c3e4102a1ad1df14b950be2528535285e3e6aa19c7ef14ad50b6503942d14b550c62e593d0a85f0fd42a5542d852a509c4e2542b8446502a9d4c6910ba24ea2a14c4b30ed9509e110833927fa3fb418b476d8ba21db48d2542587ea151c7d5536387da4d8a84ec6912139508e8b784f8a84307ac9ce51cd82f23f048e6541f8b9616ba9e8c69109464f42a0ec5471ea14f1625193c4a50f0264943541b85e60deaa0cc7250f924ec2a0bc3e1093d50560ea911528271fe415d4813850e204aa08d2e102fd403634884a309fe1c94806540f8c421c02a06c49b0fe5502e31b83ed101d50261078fdea80f047442287cb098950167c48198a6473de4991852ca703160c9c054038ba23072a00c53727ff0fd47d553fd867244ca9fdc21305194fe629f907ca7ef0e141308534a7eb3eac2fe8fd2a7e71a9c2d153f18bfa3cfa9f7d2f901e6198a9f6c1791f354fae3618688a6974f349a552c5a58a296a9f4c54b1ea10b7e021804105bd442e17983970d221fa43e5910b1ece074436482d7023a132a9f3c3a907ca19729f2c4ff1e55370e6e18f2b097a3c629f1c9451b814f860cd8197013e033a9efcef51dde12f46d753dd8122035405753db87ce149a9ecc67909f14f5e27984f1094e0f027f5c35902f23faa9b3c62308fa4d9a9eac6c120894f4e1f283a8a3731acc8dc53d18d6244f441b53cf87ce0ea240ac815259d4f3602280430b514d2e9a585a2a1031a441cb908126f94f2e1d685b4a6df128c9b753c98a7e289a9e3c6cb09721652888c58322214f1627f93b1a762130a9b4c43926d210ea9e1c6010d1117be14a86970bdd4ad61ee92b49f870a6c7e153c1a5b61a229dfc6970dc6128c9b945ef894617ba9dec5110d7e3dc29ddc1f126514ee62c9839aa76f0f6c39053b5872e4b3a9d9c64b08bd4ec61c78f5aa6ab11ec9aa53af9636171458f53ad8d7a16ea9d5c3ed0be117be35c85eea7531b2c25791a48b87014c02a85c2a74f022c0fa53a5a73e)) (q (ReplayFast.packedGroup 6 0xadc28e88270fda15245648acd0f1218ec67a8f2b0a96100c31190410cba197c232847d085640f42b48d411b0e15348a647898d66152437282950d22209436382b7104614740d3850510661b3c7c287250f92131408e8ac9159a130c1c78b6f21021aac3c485a70c4e2e147c0854b15ca3a6c1aa82e71e092dbe28286910dca164489e8b8328ce2baa566c2f316dd2b2634886e50e4a1f2428284c3071e293c37286a9068646c484c8fe320ed208e14a86910dca1acc41288330a922b349e8934105ee2b244118b2da18a2e2c2e58b8f0c763cf454b48238dca0a5435985490d2220949e8883326820bdc4118c5d13e9208e27f86910b22208c2e390c510262fc45b94ac9852a1a4437286b3159a2094419934105e6403408e93d10a922dbc7db8ac90c763cf45968ade95931b9414a86b30a921a444128acd27a21c943e484ff0986403408e883326820bcc1c78b6f1f6e459c3558ac90b4e17cc5c28f3d15c9459e27f86b3052a1b94840cb830c823cf456f4fb789fe1a442c888230b8e43145ef8bf117052dbe3548343221e0b6c2f986810e092cae10b837c959b152414a86910dca1acc392877f056e2b347eb8b2b148e27c43128f7505ee0ccc84082b496570adc2a48fd71656292c31d8f3d134d2cae37286b3052a1a444128833104e1e5415b91c326362dbc7db90b5066619d482b8f7716552b3637286b3052a20944008acd06aa3cf41ad8ff90c762d5c6099421182d3f5e1a18fd6a0ef514c5254c2f85c24f525f8c63b23d12e260719396965b187c5964b7d8d660a543728b7d05ee1b3c4198cf310492e1632086c10b7a3ddc8ac4b838d2230bca18913d18552dee2e585c71709204e5c1913d171117065bd913d16ed152615b8bf10b821a4435982950dca15248b3881316ba44c483b88450f96130c1c78a670c3e3d6c35589fca0ef41f4513481394f6459c15b86c7102633cc67b85450a39204e2e08621221e0adc34886b3052a1b949cf45498b821a4435982950dca188c8b3933d0a9244c440981a70d222d744fe8a670d562b242f1919d27622112409c5490b82204c14a89e7069241da2a4ca7b22ce0adc36385490a3a151c79545498b82188c88782b70d221acc14a86e50a9233dc9cfc82510664d0a8b3c4ff2679170615b8bf10b81336631491668b831a4435982950dca17044138cd9108a4fc22e0c5c1034e141436382b70a3a33ca66cccd914f54d66355878899b317040d385050d661b9414a933d27a23364a2c8a670d4e18943c44cd9852a1a4437286b30e4a1f24412933d0b82069c3148cd90d4e4d6266cc5050d221acc41986cf05ee0a5437291b128ad1e26282878898bb1a9c3128ac88b830adc2e08bf1894629422e0c5530d221acc14a86e50b822fc4a2d88450f961fdc413938f267a13fc9a0883709860bec17c83d719ee33cc2b6856f19ce326c0728c11914e06aa5f8c5c1056e1acc14a86e5182213fc9cf858319ee15146218be5188233cc2b68ce708d22fc41fd864310ae1164892928518ba102c66c539f8dca0a5435982b70b82304427f8691104a4f44419945926820bdc53d854521622e1c8dac6a92369304660d8c1917b615148e190b11821170634886b3052a1b942a1939f0b824fc6374860d14e94ea60b68530a73f150c67b933d09fe1a4435982950dca209439288330f924d0417b939f18862e4c89e93a9186d4e7e2a191b12162515a99ec2b714a146ee026804909c117064228cf7104d0ade15b85c10a6e4fd22e0c2b72382170284dd47121a9170615b86c31eee170434882951fa6477ca3085fd068e3cfca13816d135e1834374883f0936205c4db45ed8c4a4f322e0c2b723820adc3618f770b821a442f68a7313f6279417b932b143f431453645ed8d863ddca128fd328c243142f985fd1f5615140d385ed0d4e46ea2f6c5050d6617b450f84710c1e1db48ed8a5e943f275c8568a1e8bdb27845348a210fea29822e0c2b723820adc3618f771fa6477c86285f3068e443c53989e527e2273a15bd09b056e29ec29d933d27910ade84d8691052a1b942e08a7b13fa0bdc898833709f6141437681a7136a211c4229319036a1ee43c0939f144e15f415b85e30bda119425e84128b83426c14a8a7b0b822744110833927fa20fc24d94410639170684d8a7b114a22a42e08691052a4c6451393f9107e126c4e882210672509c82b831d068e279c0b682872832508c1bd542d872e50b28e4c8470f7250b284dd09b0a6e170431086b3052a1b947cd816d221e503c85889fd0666299c17b89d10b0208848e4946ca8e7020424b51a38b8e42748d18f84a137170431086910d665094513910f13fa0bdc84d81a70a0a1b3c41c883320761ee47a4947314ce3dd4199905728eb2d6c4f35473872e185484e942d14de433451a509b944e15147bc90b1074e426c53354718b8e51a28b3c34322cd20561f68814a85b119c96751c78c1617448e591c728dd17062e089b4a20f020424c45c18d221acc14a85c1285a069c28288a9114a29d453d942f0c1a14ec8988b5302da1e948ce89fd14ce211441f86ab0fee126c7c288170b96279c8838a6ea85b170425286910d660a5498c88a9114a29d45138a7b0c324fe429f8847108a2d4c3dc878114ce51c41a4942d13ce29bca3989fd05ee0cdc89882b709f612f41de93871469) (ReplayFast.packedGroup 6 0x7722dec777248a16f24a2c3d72771208e06d92f0826b01cc09a48138d3644723fac69727f11e2634d8f668ef3185c88a466f8c42443a168c1c705a1198e30b911503aa41522f2c6230cbd178e2e38c308b834f84076819a8b471854a1642f1852a0bc482b45498a8a152437d8fd50cea17f438245498be617dc7fd870485f70d5417d44b7827e00a408880cf033112ce1aa87ee895b0fa424b42fb8e121c2c33a85f30df90ade11191ae83bb122c33140a78d660a5437282b705f6008405384ad03ba0bdc25b84b3034e14e44f544b793d614fc4fd44b385f6008405386e5052a1acc15b84ad03ba0bdc4fe90c5094614dc34890b1210a12cc4fa89f70fea1662259c6b3052a1b945b88b73096e2ca20eec4ff09461a4436381dc895b029c17d82b7095a293c29f8a18895b4cf415b82fb0042029c4f885370d221acc85885491ef20e9c86290852116259c25984ad0b02160c6064549866a270a053c02105f614dc15b86910d661b1c14a86e5014e069c28e85050a7633cc2a484a30e4a20c49a082f713f60fd4a1e4549814e069c28286c7056e147467982fb00421a4435982950dca27c417b86cf1dba20cc41284b527c5029e01082b70d221acc36382950dca152425184ff014e0bdc0eed341106620946658cf302d64cec18740a78a92077401082fb052a1b9418885a30dce431405389f7286227e22d1c02120ce19e483d89fa8a93077420182fb056e1a4418885490dce4314053908520ce12842d14549856e50ec52744ad852a1b94413879520ae276a0eed33d0946008415b86910d660a5437284ad14f64d0c0ee89fc895b4cf425182fb0a6e1a4435982950dca42c425682f72682299c5bf8832895b00844fe41dd90661c5441285e32341076e19a8b2480430bec01081db052a077429f908513ae0d24a1389bc83bb0bec01081db0a6e0adc34882950dca46d45278a25094643148428a6d13ca4dcca18834904461fd431a81eb0ef229cc53282510c76187c83241db8a6e4f248da8a7a80430bec29b82b70d221acc14a83110a9214ec0d383f51ef2076c8fd906702da128433f84ad0e0a1c242f9834706aa05fc00c802101324da40ee83330bc9168e35982950dca29244ed945d2741076e17d8549056e294427f853b034e14dc66c86b3052a1b9418890670cf2029c53a942914ce189c0ed85a2814f419c25691fb0a6e4fcc24586231452029c0bf454985f614dc66c82b70d8e15240d3851d0a0a42dc71a85591e5915262a482fb0a6e336415b8691218a419c250867f1fb21c1432485c10d660a543728c1316ae517460b45c1852a1b94536943117e229ca2a4d1b114f5077631391fb07ea1b1c9b78549036e06e40ee848d2665076e45288a903b64ddc4da45498d56168a25bc5c722c50bee15b82fb094619bc4f885490b8212dc17d84a3056e0a543f78347284e270a2e0c4b70dce0adc3638789034e14742828f2b0b82152a3c4c4b705f6128c2508549056e1a44862908520ce1e24423880514962924a1089da8f1341f450c46ed8112441a337c4b705f619bc34886e505ee0cdc9d245c187ea12dc17d84a30942152415b86b3052a0c4429a8691149618345a986e9148e21142c486ab0c4e1fdc3768f850b96292225bc2fb09460adc52788130c42152431d86c7056e170428e81a70a0a3cac17d87890d66151c251869113e20bdc76e86cf128a20cc6e08f49096e3c5c9f38f750666415c5ad89da90271b1c15b85c10a3a069c2828f2b05f61acc2a4854709461414363851d14962864238860f1e46476c24a87ed14911e262e081a70a0a1b1c15b851d05f6128c2a486b319ea1e2440990c5210a208c6098b57182e07ac31d8f8b1d3a07240fd4823a18a421460990ad16ad204e17d84a3056e1acc36385c10a3a069c28285490f122f64409863b0a0a1acc86290850e0a304c5ab8675234607ac6078e9d0c3e3f1c0fc481397b21414363851d182e11c43078f2323b6125460987ed8d8220ea3c4c4a30d520d0c8878f751fc618a45238a4b0eda2862376c6410d823fe4970811906aa05fa2e0c2fb09460adc52782fb094215242a2852d0bee17f437d85878cea1c1217dc2fb0b82152434882950dca161c42290f30fda13fc89890c513ed161e37690ff0b0b0cdc4dc42fb8d221acc37282950b822d743738549056e1b1c15282fb034e147428287890b06178c2c2858719d61ba42a5884508061f2c3fb84c31f0a1b3c1c783d705f20e6c3d3876703b2329c8828b8514bd1e2634886e516ba209c42290ff0dd218249ac89c685f717042a482b70d221acc14a85530f12160c2f186e9108a1f2c3e887f7271e33dc3f684ff23764d0441b8cf309860bec17c856f0ada0f5c64d924b19cd1fb62a482b7218a29223c4c6910dca2d744138725108a1f2487f86e90c12270c9cd860d289e2fc453045c1856e1b1c2e087890b82160c2a48a1f0b82151467b4789834e14742828cf28b83152415b86910d661b1c14a86e5104a1c9441987c91046069c28e85051f0a1b3c26182f70f1217045968691104a20cc7c287250f9214142618c5d218a1fb431d86210cbe0a240f38e6d0e16164c1aa8a948fdb2dec40945c1871e1acc14a86e516fa42545bb85c10b8e164c5bc8c2f1cd91e2614a86910dca1acc39287c91046069c28284c5023a209441986cf0d8e)))) (q (q (q (ReplayFast.packedGroup 6 0xd340e482d722a60caa0bdc0a5046229943548679106e05ec41c8833101a1c54115860b06e6029c5df83a7874e43c45b543a78c62194c13c8b2486e719e43548a65046205ec052883710661c54165822b0c163a72165cfd517c908ae6218be30c263a720bdc0a514ca1e243fd87cf072e08c435484ff21b229ea052c23114ca17440bd83a7014a2f8c2e38c3b180a14fc30987f51f3e211c60c87b9219a2fbca1682cb034d05ee53282310b8e29bc1158a4302f60e9c052892f14ca08c41658f9f06e643343644373814e2e920bdc3a7014a24bc0bd82658cf23d341658a3482f719e41d380a5125e14fc53283970d5619d4822861304621a2c0bd81791c560cf464d87f51f3e21143e587f722164b3427d84f314a108ae11583a7014a24bc5fc853d0d5619d431c85bb0b72411453286a90a963c642c98e2b1cdd08ae35586750c7216ec2dc80a5125e29941d386a90a7e2e120f7ceb70b26392a0e4c6790cea144c09b84f2814b299411885c714de08c453285d10cea02942dd8639180a07240538bbc839308c453285d103910296052823114ca174460280a7177a072633d8b7f15d902963308675208a0fd43118f95039201540f783bb014a255c5428ac6814b0fd411886790a6a029411588bf09ee098e053892684570fd411883bb00aa2a1496980a7154507be1fa86790a6a0e9c0f78ac70bd22b3a0f7c6790d5616e433a904507ea188c7ca85d70a6e29941d3823108fa12241df802d07ea015400f81c91f9a05b4247848b043a0eac131822b03de0a1c132808d060606b486a83730336211441f833302621f4424d84e10ffe2eaa270cd410d921ac425184e08d93029c5d845d7891e188c1fa8f5920da10ea265c0a7177d0e9e3548a7a870b060c95c42cb8a7e0fb453283970806184c11890d5234e3e7c423884520761ee43e5909d08324ed41c280e114ca204c01d82310f12175c2ea839708061aac345867919ea0e9c78b86c91db20b2c777823913a10e9e2a984fb0ade132c716814d18210e1635586790b720e141d383a9120219d46798c192582305267ac4651e320e141d383a9120215d22f4cffb04621ac427f8a650cf619e4806934123960bcc5098b7f15da0cf4251823109fe2994345867b0cea33d482281a70bd214eca0386a4a01b184c41987151d393fee05382309fe742a4919492f8b0e2f54118892f014e2e7a7ead3c921a9161e32085869733029c5cc4931a7922f52497c931125e2ac27e3c5d10c6209e47d9492f869a24bc498c34f1ff124be498892f1ec22ac27ddc5371e9e28527dbc3e10af92e16201839717093e7e27f8849872e1fd442490d88deb171c37a4f67a6fa3d7681b87f49e9314dc86a4f058ba24dd276ec5d7040e4c9a74ed19d20ce069a74dc1b506ed2a161fa8f691e7d198631186770cea18e48228f8b152a19823bdc1b5150a1dea6e0c4fb0af1361e5e090e917cd289629c8a249a8314140d34cf7a78e435267ac63923d133ce33c867509dd33ae3548ac4970b152c78c46a58c264672118c6a5046229e2578c543086508c611884b30d4a26c256ac3970c2a14e456a4aef8cea47aa574c53915c7128c27e84c295ab119c40a4ac3a55242ec92b4a918b8a2b8a542c2cb06f1288e305853f072e288c3fa45f18b020ce42f8884720d508c61188af1170a1a9433a883b156d08c6577823115e22e143528ae90d4a19e48338ad514ca184c561853b21aa211c406846d0c5e195433a8f77152209e4542479188da46743c88f5c846308c4577cb850d521a945774ce78cea20ea118cb850d4a08c45614aaf81f61262511cfbb270d1ede3548679288508c635282310a7e288a118caf10cea20ec6738a65170a1a943458705218a18ac6758aaf0c261b8c2c0839708d24e1c40a87b70f721fa442388130f121bc42e28231163933ae3528ab699cf2e143528ae895e32e143528af099b313f475f4ccb82022fee0a68f9e970b1a9453c8b518cea517a532c6a514ca1aac5314a65970a1aac5ff86ab170a33645fe8abf06aa2e143558ccb16a2299434586790cea1c347fc85fd17f614b40f585371705336633a86ab170a412c1aa8abe99971aac5c28bff194f19d47bb4c9ba14a30ca5c7c3f50a692e165c790c517092e3e5c786ab16f619ec5bf4c5d807200f42654bb7869a46f25c7c6ab15c12e165c286ab14cd2e1633a87050d5618ec2fe8bb714ca1a2c33c8f97170a3fbc5c781eb170530ce8ab82d6985f0d3c88f90ca982f0cf41954c13a1521fd25dbc6ab176e2d8435580a7166e2fc61a7833d21c12ede5f886ab176e19d4607c6490e0d2fc635590f106a62dea5ecc5431eb12ede8788b7a971f029c5054b8b8d5e18342e591e4970b029c5db4b838c1a4e748ea86e894cb1aa43558a6496ff0d3419e91bc96fb0d643844b7b814e2ee25a6c62f0c622d325bcc5cb0b8a30ca5bbc6a316ed1f3623383ed0f992dde31d86bb16b52dce323845896e311645b7c3e307852d6e30f927112ee168432e8b579fe61b6a5a9c51d1e5915a6236860d0ad21e443744b2d86aa41a2594c35522052096148869f10492b960b4808d07c62b361f4845a959307443bb4a958426072412a81f294bf02440604141828204ec35f9198948f1a8437d4a1f8dae138c3444a199d7e369425e8eb693af058409349bda64e40dc86a41dd8c46) (ReplayFast.packedGroup 6 0x8c45328675035e069c7bb84e1064a0eec5b141af814a07041188a650d5219e483c8b67218a2d8c2e381af20ce2d12283c0a7177507260e484e18382029411886a90cea3ddc0538bf116710fbe0538bae8393299411881c11ece174430583ef09c2069c0e486a489c3070405282310cf219d47bb9067185e029c59843ef94ca08c40e08f67014a138433c867510763ddc1f744e1846229942e881c1034e1a9442287f70d663e121f7d06716750e561ca85d50b290eee3208fd2874f2ae41928ab4872324bc55541c1934a07040528675208e28f218dd3390e19087667380a483931e4ca3741c18cea02947bb8391046229942e883bb0c26070431781c9043a211c406946f0ca62d3c13c8b12843b0fd41c8823107762994309868b21aa14dc7d58a390ba251bc40e87f7043a28da0e4ca6504620e441dd83ef038207242e886130dc602945e88b3d0b0e2f4ca3782230d5e206c40c9381238e1c541f5850121aa132c5e741c98c260e9c0e48b4f10361c5487441c1872208c453285d10776184c0e0840306362f9c5a48d8708e218c48e9431b87761eda0e0c39104620294532867903822f0459e858717a63d3c29b931c83830eec18d81c117cd132e29b8faa86370fd41f780a50cf219d491a8f4f0a6a14dc18d41c187ea0fbc1c8823114ca1744052868b0cf219d429685350a6e43544238845207620143fb91a5043a48dc18d92351ff22d240e08be8863729941c890d5107e126c0b6834706364c8482b8af887df0e441188a650ba20eec309822d0d162ea4599863107de194c13c8b0687df174440e881b0fee1c5410e907f21aa2e9ca008b968777029433a8fd90cea02947bb83bb28be2a321ddc675014a20eca2f8ab30cea0294a2f8a650722184c11682310cf22b0454e83a720ce2a9a1d3c58102f620640e44391814a19d4a2f8cea86e7329c05242978d620eb431986f4845b2fc4052421d8d623cea0e4c62f1e0902960528a4283831abc31a85ae82f71b94a1540a58d5205ec052823114ca19e430981af0382467486a81a712624c64528900d106d070611886b3074e08745328613014a1a2c423903b0b2a0e441ca9327007608c442287f7106e203441f81af0dc6160415293c70d961b347c28d410a0e12bc76e8b5d038207241b98fb30ca2039c14b822d08ea0eec3e189650e4108b636585071a8220dc371822d263225921ddc47507761f0c86789810e4108b632880e700764bec38f870f0ece0fbc0eb822d101d0eee23a894120110dce0e483a7108a1fdc1dd41c9846221143fb868b014a1b2c6a0821d106e07241b943bb8462029c05288370c620eec26590cd0d9243c45ac44cb941643c45b243bb8c5e2d348788ba4874f087453280a5046221143fb883703920c940d383a70c5a0dca1d3c68b0dc6299411888450fee0294423903b0c261abc9e385950d9612bc5ae90a1100a0b8c2d84373a632306210eca65014a211c81d88450fee20140d786e3039208c45f1892f17c21abc7df90a105c644ca0e4c0a514ca0e9c0d78a65074e184c0e480a504621a2c4978be10d5e08743f98831107e33da192c6af0a76426a10ec7f1046207244978be10d5e29941d386130dc602943458679043a2f6c9e490d5108e211481d87f70b2a428436584fb095e33cc5ae83ab05c616ca10ec837105a20cc5e687151e923d3a0bdc17b15e50726354817b15e608c41b9838f0596069c53281c902f6029434586790c260eec8ce8845107e1fdc24d8f850cda0ccc302821d0a6a05b4192831d15450dce052823114ca1a2c1b981a7074e184c89d919c874f05ec3548af286e702941188a650d521a2c98c8373183620dc41c8b2520764e121b9d319014a08c4532868b074d07260e48677014a08c453286a90d163e2c31c863f278a069c1dd8c4106e62daa1ddcd41034e184c8ce853b108e211481d87cb0fee4c9c7c286d303a219ac17991a909890e9e3098595207620e441b8a50839319dc354867903923e2c31c863f18822dac1b9906718510dce11886af014a29947c2936110710b2e31182ca839307243458a65014a188c309833320d6211c81d8595071e0b2e245826587ea2bc20e4ca65014a0ccc83588450fee19dc0bd8231034e3e143578f8b0c722b9a0bdca65014a0724309823102f6069c8ce868b1a8221143fb86b30d95072635482310cf6029c5bf8bbe835f3d743c4417b814a2994354867902f620e4419903b0e2a1e2483382ca82f708c405386b302f60294354868b0cf219d441b86cb0d9a13ec17981b504562efc5d88927125207240d784f30afa1dec245818f04ca2e7a115c33d069a0dda0bdc0a504622994354868b0cf205ec11586b3014e3e143668bbd034e0bcc19e834d1d3505ee1b98a650cf20e9c0bd88330e2a0eea0bdc3a714ca0dcc33c817b108a0eee8338fd482f71a2c53280a506e6184c3f4859703a208c40bd83a71ece19e433a86b30d961b3427d82f309e6029c1dd9067173d0eee19e8c32874f29941b986130462069c6a0919d108a1fdc35991ca82f729941b98613014a08c4359817b034e51a48ce417b846205ec53283731ece4f145ed422b907220cc81d87150f1208aa1b9c2310d52132c53286a91886182c0bd8c1b014a0dcc40e83a686e7299430580a504621a2c33d87e90fee165c0e886b323961b346a082f3067a)) (q (ReplayFast.packedGroup 6 0x25c837434b829a047a138c2750f0609c2181c04f00a609d20f1c1e3199a0d2c173858b0b1e178c181421d8ca61e4c10e45e38bc633f2407c2ef18f11ede33e86770db51e0e2c5858f042607da2d9c5b319190d2e1a589b506a2178c66a410b8082163c2c6809f021600d22f1c1e30cfa17d433b90410db6178a381c2211e0d0d2e1a589e68c6b1ccc3ad81a083b72a345df81db172516ce4a78c88869709042c5834b0b16163c181434b83d629ba181c1fb1965078e67e8aef0bf616242fa858b0b66078c181865f0bc630ec18281eb0e061edc64f430383c616cc49882f30c061a142c5827706ca0ca41a5830318762ef435b863506921e2a181c21b060605ac18786851262180c1b2832904ee19dc2fa86fd05e617ec2c4865d051601bc1f4900112f2265c46d8a6512210d2e10d8931060605ac2fd86850b1217d42c58677060a0b7c2f1865d05160fa4800898112f1078e2d98931060605ac2fd86850bea19dc0f1821b06960c1416f85e30cba410414583e911ee02321a5c6851262180c1b28329043609dc33b85f50dfa0c0c0b582f30b12450449d830f069630c45de8b91066e1e0c590434b8cee17d449886fd060617ec32e9041051601bc1f488f71ee5078e2d986770bea24c437e8aef0bf616242c7865f0bc62b1c5b4830b060a0d2c0f18b91177a0cdc3db8ca28b6724c4577864d101e0c142d98965069619dc2fa86fd130625022d9c80f060a24bc2c486770bea24c437e89410c061a142c5883306ca0ca455983370b662ee2559c93119a1260e5468cd0906720cc4c1833b196924c667e8aef12620d7c1b58aa112ca32cc5598cd6958f2504621498384f220ca4b2c5890b162d945b485c516c10c0e33e86770db20c0c57c49318bf6180c1b5835f04dd0d2e2fd86030d0a427c1a5836b04dd0c0e2c785890bea17ec32f828903c21a14550860306ca0ca433b8fe30cba19f436c8ca919fa260c4b28cd10472317c567893106064b9c5634af98bc633f2578caf1191d178e40785890b1629c42f18c3a95e332242d68c9895df162c2c7920e95ab290c53d853b14b92b3e5bd8c3492cb16242c5896517fd25062c4858b12812b1e67e8cdb0b2632a245fc8bf19811ede61887b717212b065978b6c927716245c9893b177d2ace1238cc495572744553ca13067229ea494c779281a46da488c9110f0624a24c1c5890b16260c58d4aa3a0324862550c5fb0bea401a498ca8d12622e4a546d02d14cb0cec19c8b6c8d9b3fcc36649918b16163427383c293072c8c2e38b1e9303260c2e3899092cb30042e38c0692834cdc61b493b92622c9419a8ca2926330dc0ea8b24925f16242c58b870b8a2e32493c293066e0ad245fcc6d097a32da449cca9198a08d462f484988e22c62407c58b101d20ce2c4858b275d203e40785d10b8a30fa407c5890b1630b461a47e98c9e33123f0c5890b1e4c1a3dbc1d516411e0e149869d0442075448e878305691e260888fbc8ef7494c3b3c3e909391c3e3878a588e3f037438dc14d03411c3e0d38bf88deb0fa480246d39c22346411a8e1a8d93069c52c46ab9c6e3c942af8f2e8d533af473582351a7d1a9619d89588d170f5c84b466d8c321a342e591d320f9198633a867909c118166c284491e3917a63468b8a8bcf3c9c78f84431b15175e35f85268bab191c1f884628b87477429345b38b8a282a2d8c6410d82170a2d1c6a1211d165e1f183e908b116567bc8f692649150625d80ad0fc215022c3c3e300be139c01883be8a0f3494696821503e51386028805509f1137e49d89390069132e4d78a0d02f2132c8fe88931ec1132e1a68a0c863705e47f586810d0e0c6a20dc14b2289105602a929c88030a6460b43ef8a72168a1ddcf3f0bfa451a1d3c18f22dd070631a81c0872309dc199930e86e70fc49d9432587c20f0a0d7c6b5035d0bc6010860108024f0214bd3c30a69094635b82f084631c6c18e422d8836179c20a421d8c1a1baa0e0c34920ae07ac8288250835f18cc7d840a585322dfa010c021014a43140528679035e419c11881c1034e0c9453286a90cea20ec1d341af845a08740d7422d8b0e02920d7c231038206bc27f86b1014a2994354868b0cea3f6414b876d109208b214bc0a50cea3f6411881c1035e13fc354868b0cf22f145e58bc71f762e2a010ca65046207040d784ff00421a2c1b981a710920a5c192867920ce0e421b9c54d06e5008611881c1064a1aa41dd83ef00422a821f7caef01490eee3458a65046207040d784ff052e10fc05286a90cf219d41f781a70996469c83383ba899713fc861822c87df299411881c1035e13fc35883250d52471c57543bb8d5224bc5ef437389461ac427f86e30d4a14ec5ae88450fa21fdc26f82e526810c965a880a4845b30e414b8bec8393160456a41af839206bc0e080a504621aa433a91c1185e43143848347045a141c0538a0b0eea2c2a116c1c10462029c5328231035e07240528675185e431438285fd1416132c98e41c98392029433a8fd883930704118822d064a07240d781c1046229943458373034e14ec7e380a716110dce11881c114ca07247b393c5173107263548231038208b41f741af838202941188675035e412c1b981c9014e0d3c59a41c9a38202920d7c1c9038202941188675035e2d547e48325814e2eb20d7c1c1014a) (ReplayFast.packedGroup 6 0x152445245c78ba2171c4bd4b258c4218ec32f4b2380f601f458fcb23061e2c7a591c04100860aa41558d98963f01040218e53055e36aa589c53d08e23c92578c63927592aa630f8aa891eb0104021833311ea404a565c0410086008419e8f5e9553010c02285a4951b01147e2906112d523961cb853f11c92476351891c92e301ec03c807d00fe25624b4d2030689255e01090c0925f11c478a491d8086011431385a891ef188452348e5a1ea40dc7a248cf91a2418446748bf807e01146a28f1b08163ca241bcd330b2634d22efc5df1e89203e2e5896a8d9b1a3415782ad0d991f862c090228f231824309860d279a25b2386c60d0ddd098e1318f7b11490d5e306870c84c70d5c84282628f071b0c7b8470d8a9a1e42381c0a712450d5e1ab88a48d93243417b898a84c7255c131898c8d4f186c38146858122035447b8a5e8bdb088448e45e3878213e22dbc043008a189c2d245b3982620da21dc6a70bd90e8e1c0806d0f6645541d7439581da4fea197c0ef065d0e2e1ef83a28147033c016802b0142028c7ca93a707810cbe1f0845309310b3e01b804719050a5e06d92a084cb44bc01082ce83af406c0d041598d9228e208dc11b142504d63fb82f70d9d046e33a945f133d042e35b916282072e3c2a54017802e040c97c80d3016617ec7f3410382b2005c895810302b22a340f141038216056400b803f01a619f42fd86010d0a162c33b81d70206046c8a18265037637f40b4813507161162132c941071e17d4132410b82b2005c069810b2516058434285890b1e19dc081812b03ae4c1c1b782d88217056400b810b02060dc40ebd17b18c6036c65e410b802e034c9454103807e163c2c68394802f317c06f8103065e25a40eb8017197231dc06f8cc109aa0354631867d0d061a1433b843b02160a5a21dc0df12820e3c45f8a36802f0cbc081896903ae005c2c5843b0f060dc463a8c9315e2323c26a8a488877005c3c185b3087632141758cb288771e0c1b4880e865f16dc62f410398be0384674832f18be037c06a8c63163e05640b483e9020619f434184f90a3d0cbe0ac810318be03541978b1f18d50cbe1b883e90cfa1a0c33b86db09f245d20acc0171939040e62f80df01aa038400b8941071e18042fa858b02b20cbc2db857303ae15b463a8c611916323c64a8c97020613642088af108762f5a2dbc0e119d10cbe674867d0d0615cc630825f963e13e20acc67d0d0613cc62f80df01aa005c4a0825f02b21c343f0832f18ea15c42db85e319011f864a0858b192631a46608571020616dc6768cb108222f5a386c941071e18042fa843b0ae23272197c55301be035400b806900d625042c4858b065e31846458c8f02060e0426a8af107662f5c60687ab072e1f5c284432f928215c42db85e319f1056612f855318be0354070801712820e3c2fd86010bea10dc6488c7d18ce33841978ce308b205622f1c41109722f3a197c6010d0623920acc06b01a605648468c8684bf154c62f80d501c2005c0358941071e18042fa81d7086e324463e8c6719c2339467184d3036a0564643810b18de12f44b8415989a625042c4810719de2b2c1cb8aa880b305840dd401780d6250406e80d71626178c62b8c450206316c6278b1f18aa0e042d6801718920164625810702b20ecc230898e82b32c7c62a84d918b101664a08b1f18aa0e040858c4718b213649468820802f03742f18b1318ae316c06b8c450206313c58f8c550b5a01640278789002d01664a085890b16010c12f896a802f178c06e8b1301ae31140818c4f18ae316c58f8c550b5a013c4a0867d0d06180c34285890b16312c00b804102b20164628832f14160c54629819324ca13bc37a821715b6097e2c98c4c80b32c4c1b0867d0bf6016200bc0dd0bc6312c58980d7188a034c33e85fb0fc2005c12f80598e1a078a00bc5e301ba2c4c06b8c450206313c62681bf1282315c6238101163e31541c08059007a023c00b45e3925e178a58cc06900d62c62497c0d7125e31aa58fc453163d24be59192e9125d2c8e04b86010d063e842994b1f8b1616348be425f8326097c0654b19963204ca58dc381075d2c663a687b1075d2c4e0718cc4961745440d2c73f0eba0692577c1fd041a08245774b07879a1c8a57cc3d10e452bbe2c4858f03c23282559c71d203249f22f1c0e501c62acc2f18cbc92e319f433b89710db22fda567c69d28292b1e1ec847520161422559c0e5242d203e656880f199125260838cee8fd31fa467e411b8b1e163402780970235250666d93031281046e01a86830d0a061c0c1811a928325244a08cda929317ec2fa8948951b19f42fd83690e0d29960a29148929319748138948932f13648a24991879e4bba4c1c3390de1260625184c892cb17ec383496199fa1fa467445b78b6e258426884d318f5258666e84d918fd253e0ad911892830f944b0493b82d206ea498c0f1037524be30086830a5924460c081ba91ef452c05548dba3da05c23b2c3e3132113d6028805509e90e560279100864b10ac97c41d98ab24c2a085c04f0215075e2c5858d064904962848d410a15040e109825b1e71004611a89b880131d7c3c6875d0eca1cfc0a78039040e0ab4092811f05fe0024008810502061acc348872103ae076439286170fe60e521a5c101069520ce07281a28bc7))) (q (q (ReplayFast.packedGroup 6 0x10c00d801f1ff20074037801911e623ac306803f11de1abc6e386cd1ce1007602180450b4e4c5c2d24019803a01f413188a5003e3fe40fa80191e1e093c750406f914a007c7fc801b00de203c01f897d0b8a25ba01fc01f0a09006600f801900f2098c36080cf1af6007403e8263114a007c7fc81f5003201e436080cf12e201040218d651ab6351c12382af055a35bc6bb836b1ae5007e45282df069e007c01f898b0e06254a01fc8a5069e0d54458801b0c1a00fc3c88970807f22941aa80be803f22941aa8263115a22941aa82431166007c03c807f0d8201bc03d849d114a00fc022918f1fa502f634c8358803f01fc36088a506aa0d3c1a3801b003e0efc98080bc80f722941aa834f068e006c862807b017a02fe13188ac817b25c4148824305be02f4505894b125625fc4ae86e52226128c48e86b90f2a1f844b540bd85be22ec0f586b70c6225c414886c10dc61a643e98913122a245c25193ca8037006c03780bd056625b445288830b8e440c538401b84c601bc47688a5110625ec0f586b705be261c159896d0c261b8c00e801900361b0400f84df12e20d1c1a7891f0446094c88940bd80de0b7c4c382b312da184c121892d003a006400d86c1003e137c13188ed114a01fc1228553218a0f044bd83ab14e202f498c895e817b1abc4b886990486006403c82630d82033c020803f008620b41d68801100a34ec6dd8d811cce1c5441c82af017e02f415686d10a821bc21d5c06f114a1aeca2f88b8848b01bc159896d0d8201e403f849d04890d6619b91208567090c03785b712590916022803f048601bc496843d0a6e0b7c4c38971137a075446842438d82090c037893900f201fc2018499114a431449b8245056624f42e588be85672294022824d8d762cc481f42458d82090c49b806f127201e403f8403093224d42e288be848701e403f806f0d82100c24c8263007e010c03e824311da11a414686a91181090e121861d043e0fb4452897100de0b7c1228469130e1b8c7a58847270643144bd424580f201bc131807d051a01fc3608403093200640678971007e0acc13c8245046a093468142b38c3a087c03c806f04c601f4146863707da01fc3608403093225c416f8041008632fc6d08e4719760acc157881126c6206c42386550dd6261a121c06f05be234412188d6849b098c020803f003a010c6868d1d1a4e0ab41248506848b01bc16f89870c3225c434c86e30c6e01e403f86c108061264452801904c6033c01f8043008a32947318d591a3a104445c907d108e20fc9d5817b049a247c1ac8e5c848711a4307807900fe01bc3608403093225c40208043008a1b8c34c82430dd61ba412284111cc60abc6db4245808200fc0218d0d055e3472121c4690c1e18dc1f6807900fe01bc36084030932229400c8263019e007403e8847107e1ef44068655048a112c63283ab28164c0412181f51ac50916234860f04c6007403e82450492502c0f98cae8d8322943f686c106370d6418d46c184c622b43c586c104f222aa3f6c6c9003600640bf8fec8fa718343c8c34926291e2e03788b90d93191c79e46c192e201bc13186c90d821e2c476834f123e0cdc43787ed12f51e2e42686c90c1a1b044b882630f161e441aa88ac8f2318341a38699262a098c00e807d069e07cc17b932b26e2282a3c5c34704c623bc98a834f12411b060218045246a19d435d807f00de1b042d3801f24f60f0c364879112e21a643238ffd07f614dc22c86e908ca211c422880d0fee1e2c538896d0b8e4c323c5c2630caa195c318880f11dd1b263c582df109a1b223c5c2df00de261c16f826311e618c4323870b068e0d3c49186a5218a25fa352c6b70f1501ee35d883b00fe007c86283c128be01ec00d851123e110ee8db81d5093620d2037c8a523f201bc16f834480df1a94037890f0d7610ea037c2df00de17cc3e9885d132a235c8d983351245217647a833b119246cc46c47d380fa098c00e81f320c201147e2804305be1f4c47988d712ea25fc0f590488fa70a4403e8263003a07cc83082df00de17cc0228fc500861934371885d11b2230446788cd236607ac3e98e3d0b263a1242ec07d04c600740f982df00de17cc0228fc500f601e401f804300fe21744bc8a8d11d246cc0f589191a4238f411a886e90bb010c82f46a580860b7c131807b0036007403e86a5131a241c469898b067607cc1878aa912de07546e8813f28c204ea352c07b00fa217418788c505be2434487807b00f201f403f86a500fa098c00e81f300f6006c7658e8705ce0bac7758de906aa04ea42ec07d00f621741878041008a01fc8e0852310ca0bdc7638da71d9212f443f486585be227c19d886490bb236416f8995067601ec03c804300fa01fc18782f71c9a075455489788877411c45742df963e10ec452802105be1a0488785f30e0e0d5442e4b1f92e210ec03d804300fa0a945998b1f16463964156830f1d952c8e59982a516452c7e59982a5087601ec020807d163e36ba599c8a50d7610ec35086fd166317cc382488b9d5234ac11c8e4a88770d0c21d488384c6007403e81f326e121be11181c0901f171c40745498d3a443221dc8a508761a8435d850506be1b6a282d103114910ee2a4843b00f6010c03f852711162264441887f10de219428281d51cd92cbe0f581ae8a93) (ReplayFast.packedGroup 6 0x52c285903300f5185e08381708bd7162435186888b37059494044c9820e134c09944c781aa4e5444f44b586ea085c16c44a18d7a123635186da890f0f8422992d6889b479c31086bd20ba0dac80a4261871609849e784ee88334e8c39a42bb8d1e277436842b9836206b4046423f84f24d3a0d7c88d047e0ccc01d803905720cf415d890b11aa113414881af12e619c434e9412835f235420c89850076264c7bd834f236623c4323824303d624fc3b78803035e477c4b1441990b21062226c8590c2e18444b989850833247c4c942bb8576186c43142bb8dde2114436887d0d320aea15cc23f0666227443182b90442087c46f8f7b12490ae630d803700760ae4377423f86660d0c19f91dd10fa21cc01b803b10da1a7c15d876f10f2218c30e8221047d0b2e07a8498857700ec01c82ba85731dcc11f4063911a222444e889700c60ae459488a2857322f4446803d128221347bd86bb116e1a8c36c86db09f61464288830521ca0f1415c88b500720b2c49988e3075a07ac6ce42cb8d6a1b8c2c1803d00721a5c25184c70f921c94165829111f50b2e01c83ad1b790ae6086933e80cf1444033422d8a221afc4bb4065869a244a031c88d11120b2c30a806513121a5425a87fb0f9e018c243894c80c718544448989096a1fec3e787bb0fe61fc434a8553006e00f44a6853f083208b437a85eb00c5019e35f91ce80cb0b2c44682b9091a185425a87fb0f761f3c3f987f10d2a154c01b803d089a106411686f50bd621f4031c06100c6019c032803d00723174264850b0cd61f743e2800508ee17142d7444d8a6e14fc4a185110d7e3eac8e7844d0ae9123634a8615096a1fec3e7887d090f00f401c853f13010ae644482b90d36254215cc615007600f42cd87fb0f9e0ae424389508573185401e803b0b361ff43c286df007600e417983050572242a243c03d007213ec28884c70946258a165c88d1112225c16584871ef6264a243c8f1132600ec97f8951130a1a6c90d42cb807a00e43098695096a1fec3e7889110f221f416584fb098e128483342cb8c2612d42a187f30fe20b2c243857f036a216a165c5910596214424692cb20cd2146446885126262152165c48b0afe06e447a8027074a0b2a15cc29105711236186830b11de12342bf48919ef6228a444c8970d42151485891b511ee291c37f860906660cfc444803b0072230c46588c70d3a0a4ca098670911300e4448887310da22242e28293117d19c601d803d0d3a166a15dc7cb0f024e3c33882ba8deb00dc01e9364896b00ec01e86950b35041608284b50241006600c86f48f1300643c442f180320bc220ac019082908a600c82288b2b00642ca492180322a1248fc01916ed199e00c8666923b0064572491980323da248bc0192645245600c91cc922700647b0448d80321232488c0191f85243e00c9024921b0064808490780324b6a47ec019200523d600c91f48f4b00643d248f380323f02142c019050923be00c90a291db006447e48eb8032405a40fc019103d23a600c900087ef00641fb48e180323cda46ec0191f1d00d600c8034811b006404648d991ba3d5a46bc3cb0745234e69882351cb1234634a8f4690634c3441a8830919f144435f93bd239e063c0c48fb71055233600c83e91fe1232635f8a1e918b183c5c447ed809a1fb2020c3d90081196e32d91588b8f05a42e340bd852602f20ecc0dd03b123060268990917f185c56746a586921a9231cc04d0c71138698184e0852f011c14b48bb8d32249a45cc15b122122ce30d8982916314ec51248af8d1a2e0a128c34904a1203e0a2880e915b0404909450581de1412455c3cb163500fe1f1803e872b096c1ca48a58d762df21dcc4a70771227e06a8a5e9133008486e48838042435a16cc02105b10b6e01082da8d5b0084356487f830647fa43ac6770cf219d4160416382c6059436f48658c5a3ed2331c69d0cc521760108bf4906b1a4c8dc47a9807a1ea23b5c2030ed520b630793869023491c2af9394901f03fc08f47ed81ca2c1a3dec40b05bd1e2e0a280ff09b215046b340418ab60102119c2331eea28244f481d51cc2079c10c8703842e0dd2119ceeb1eea089c0f28e611a6e08cc75890ab1ec51bc602a8051094a4b92366c47b2112116c97a91768cb7006431f8f810d7a4914715802116b50e260b2918b07121afc28f438982ca45b216ec02105b9034680f8124803f188c57890610b1641748e2801f152a0e2432d40cd80323dca050c44f01a2033424e8497014218fc96a46c189b249da31cc3d100f9171e6fe85248b6f00dc5594009829e03740048f988a831ce43d880c3001e0eba283c03701aa1c4a282c453019913860b283e70a4e147c36b86d525320b048c284a72555137e201837f0741112e06e80e51a7d0eae37c8f6486b347ec89242df81ba49f2159c3d307b63c42132c039006e341a131c16504c9091653d853d14b9090e308821f04f208ea05fc0190d021a1c27083b9006901fe0c790a680fb00ec891407b829604ca03cc47108d22e82022c019008901be00c8b56808b400c36d40438c3e489a020c15109a604948198820807f139c02f80310785007e31186390912197200dd12b01e60de200cc01b10fe006405388988037006c43a401991c2006200ec0210db5006e5658019914a25c416f82630082)) (q (ReplayFast.packedGroup 6 0x32416a43a987522b020e3c3471eea071c0f3830b0e05071e7ba8347060a0dd41bb821703c200bc0e3918d05b512b66128beb075a302a23fce2d1a3249d46aa444d8abe157479144478abe37e2181c5f90be60c0a1d4c33508250a065da834916bd09260fc88dd0d7a213c2dd4243848606be1a481ae848702945814025804a21345134233838e16a20e9c6bd0b79009650d8009092a009415286a103a60a4c19a91b70f2e126c3b88233178e2f347bd86bb16761df41218ac9178508ce01282a5001212540e9800904662f8c35d945f155908ce1248a2708da18bc7bd946104662a2a124d1b70f2a1f443cb877109360cd414986a104922f6c35c83a917c21af4140877d168e2f745648242875315341d68f6b17a90a0615286a10c8a1af43be85bd17b90926236862f236e1e543e88f7b04662cfc35c824916863fe41aa8a8a849315341d68f6b167908ce30891b70f2e203422341d38012074c0528b9d173e11b454d83551e05074e5ca833f04660d3455241af96223dec57b402596221aeca2f8a8080131a848f3866f0666133c26e80250a8e00240d782490502074c588428196ea092635d906906be1b720d7c00923ce09240d790690cde27f20d7c00923ce06bc124c35f0dbd06be00486df004a09241cb91e70666133c26e800903a600942c8866f0616079c8f3836b06da23dc00484cf089a14dc0d7864d0d660ea40258eff1c4a3bf47558e5b04120f740aa82808493479c19984cf09ba009400481d30cd22c520e9c293125246dc3cb87950dbe40ec3c082f30bbd004674582eb1bd9002631088f70a8e11fc0e9828b0492197431580250b2219bc14481e7089a41048f380f306c20dbc13b84cf00224f3c897858109ba39843f585c90cbe20dc372800913ee1a944e9427f841e4942124c56d0959074e22691e70c4219bc47b84cf004a151c00890150d7e19942b68f6d0fcd00462c893cf225e1b1c29b81af0c9a0c2c1b6835f06d6079c820866521ca4be42b687e701a603bc38082490b92197c0e9827f0b263aac0088d3284ff34d4757823504fd197e71385931c4917266d985931b61074e0ea81d30096053413f85931d560a042e489c884ff3abc96f8d7a8493012c72f8e0f1b2e391472d8d5707ae08340a6824904fd11fe31091e70c7a401c31091e70a8e18f49f788f7004a16449e7866f225e133c2268537035e410432f8f7f05120dbc1b081e708fe1fc43f58e5f1c7e393c72d8d1b07ae083c025815328a11fc670e8e0f055a364a23fc7f1202a1afc8f3863d0c42197c1b0844d20823dfc826854708fe009426788170cde27ba40bc591072e4f3c28f8ecd1d12057c1758dea8fe3151c337866916e9151e2a388f68ef300c401982a28c2b022c043851e804b185401280428c2b19a453344dd8c42410435084dd23ce0cfc2268a0b099e19bc83d83a91eb600943bc86150fe221241af881703aa07ac57a4849a3ce0cfc2268a0b0d42188482084dd07523d6c01287790fe219bc30a907b11ee151426790150dbe1afc8978f6d0fce0d843f588179cb60e5c4ff47eb8fd6164c82747f183d62cda3f5cdb3055a3b523f3c6650cbe18f425640258c421a841d48f5b11ee1514337802503ce022c0418087061623d428f86bf20291de631086a109ba0ea47ad907b2082133c36391e7089a23dc29b81af067e193435980f306d60dbc1b08f7f1cf238fc70a8e931a463a2410780dd02a6164c1eb891b0fcd1ace1d486a120f623dc2a286212082133c36391e7089a14dc0d7866f0c9a199432f863d0d66125c041808101a603bc07c81f9025e1c041af901525361b7a380ce3f1c2a3a4c7448d9b1ac208242c983d7029a011c3f346b38112022c1f4812f03f21b7c1af8e8d1d1212f46cd43a98d4241ec47b85450cde18848f386b30eee4f3c1d486df07ca0dac33246b38d660dac71786df00664db2359c6650cbe0f9431e83a1092e00cc04181de8cd3479c592836120d118560f58b268b5f099c227860689bb479c19f8a02899f0d1c83491e7067e284c1a4834720d251d2209c34915f906e614d81e0836f06dc0dc85190ae6199a0dcc1b911ea12448fb43eb839a181a1cec4a527d50d0685785cb0cd2137217bc81702da3cfa15dc5c50ef10a8635888030fee44442d784cf0d950a7e0f08301165505ce1508173065509865908849162102fe17b86b30d9d029619f80bf281e0e740528fdb0dfe1c0435085f70c12290c4e88a6714ea29e40ea85d105ee1acc15d84ff1f56294205fcfdb148602fc7ed833f1eea299a05fc33f017e19ec7ed8bb7136902fe2a38fdb144e0e5c30a854514ba1644052869f0a6e0cfc7f18a7508e227447a287f30ff61fc43dd87cf07de104c5718a3507d629447a090cd02fa29bc05f85c5213e1fac43440bf8d020a7c1508261017d02967ed834110aa02943378aec90ab0d0419f8fdb17223f8c33d8bb715310d067ed834114ba3f5c4fe434190b60cfc7ba88591fb6078c29c8a6713fa0e5c34d90f1236a0d0442a88690a52074490d8883102629bc3fd86c50f9e2b8c528485b9fb6290a42ccfdb10b22dd40528ab090b30cfca1f4855867e21741a048518112437a05ec34901791f8614987e0870f0e1c1d24773812605ba3b7c2d9053607ca37ac0ff24251b4621383a08d1f00dc06f87228ce3158c0aa84ec8cd7) (ReplayFast.packedGroup 6 0x1e614a8a6713a227f41cb807882f703b4046402582f651840128a4282f700944d2412d81d603b41bd4025824e0d0c8ee8025025a2dd4a308a92825b05ec00481270686477401286bf0d4208e47aa812d039241cc4fe41c9872e154c24a892f13f104b60128127068627d2012c17b0aa6477401286bf024e0ccc00486a1025a08e47aa81c903ce090c238826f092a08cc0ea83971cc509be35f8293044241cc7a0816d063a126c124c77d14cd090e35f823903ce07240968293004a08840bd91dd024e0ccc00486a1143a07543be849b063a05b47a08553092a28542368e6a846708e453394611355079e093834303ce0c2c80a41c9824e0ccc0bd91dd001204b401286a104720a4c11086bf144229840ea877d1026126c3fd831d0f7605b41f78f41145d04b68ee80250d7e049c1a1833f06661a844ff81c9025a28220e4c6bf0d4207541cb881312821ff48cf8785051e07242a4417b824e0cfc0bd8a070d7e049c350823282f71afc09386a102f608ce28886dd06da15142bc417b824e0d0c4f9802523ba1afc0938343067e0ccc35084a5046618940bd423394360a4c35f8a53072e01e40e4c2f3202905ee2d0817b0bd504b62c486250b4208ca012c6a12086049c4e2833f13761b9411c89c7025a1a8483d802513a23dec8398fd3056e26fc31581c884731afc0938343067e1a842c486250b4241ec119402584860092119d19f02f71de499683a1046504b609383431602518453f4127824e05ec4dc8f7502f6271c2c086a10dfe151411c81270dfa17d429b90750d3a09244e08397025a270c13784a315c6478c3e4412d8d7e467c7aa812d1b723bbc15582af1db20b44732426f8d421bfc2a2817b04723dd44e386e5014a2c2458687cd0d7620ec582424982f61a8437f8545138905ee35086ff0a8a006c004826f014a05ec17d8a071252092435e890285f709bc0bd81d500361a8437f854520ea009417d91b704921e5c35d903b1026290a17dc01b04de02940bd86a10dfe151483a802503aa1a7437e85f305f60e5c4098a130ff63f4c3e78ae914090bee0528bab05f62a720bdc6a1024e41d44f580a504de160435086ff0a8a049c37e86090a6e3dd483a831113de27a44f9869b072e11c418987b513fa3dec35d89d3107605ec4f643139dde4f4c7794311824e00244fc43038622132a14fc6bd202909be7ba8a6705f626aa130c1e706161b7a124c293066a10ea11cc12700361a8483a802515fd08d6318862f0c5a2d2a0e7d1831e4d071e2388467145d06be52b8a1b08d228aa093c3050d421bf42fa8f750dfe06bc16d81270dbd06be3409014824f049c915826302ca00bc35f81e1053e022c2b7851e824f0c148d582d704c643e200dc6a10dfa17d40e3801b060a46ac16b82630db901e62a487f91e89006e35086ff0a8a071c1a386a120ea006c37e85f3263e3dd40048235039e51241378079024e171411c81af04c23fd211cc33513f906be350834720ea1bf42f9931f1eea00241308f15279e1b6435e89c8824f00247388f291a8a08e4130407980f21a8437e85f3068e4c7c11a81cf07520a0c181800928920c4c3728277038e41d400d86091eea1194428917f07d20f9412486bd024e39c46a28f1b0cae08e440c81af1392101c963412784de0c542e281271a72399411c89c8824f164c093426f938e0cd44fa41279cda38040938d99097a290a0e7c079038e0d1c35090750036002472c8d311df600ec104826f22fe12540e783e907c20f941e4843f04821b7c77a8ef11dde0dc40268e2301ba05548b4806d0e6e1ecc062923f1af2096c743426f9df60d1c3509075003634c40e38e5900f21bf42f9931f1eea0024779838d1dde4f3c36c826f0d7a2c5c61285c518410e36205859317b909be35086fd0dfe1b7c1b883aa8493233436c42358d421bf42f98347263e029450940c7810a031a0e7d20122fe031e045828c80f3071c35086fd0be60d1c2fc85f720ea1bfc004837506f20c2c1868079240215c42c881bb092a01dc1f483e107ca133c36c92bf071a092434081cf123214d203cc0c7068e0de40e386a120ea006c37e85f3263e17dc004823504de06d40c184dd02f22c3403c86a884df1a8437e83470be64c7c4da4235818e0d1c0e386a120ea1bf42fc8009065a09bc11a42d589a619aa137c5f9068e0cb400d85f3263e2c341a38379036a17e419683750be617dc354807909ba06c402780cd0b2e4afc29a407980f22e8c5d9407980f22e6c2368b94846b267c063c6a10dfe151406341f19c06382c3278e0c818f0d1c1ba8379038e1a8483a801b0dfa17cc98f85f90bee0024209830304de0b540758b410192031c0c18f3f0a6a238425581f1078e08d418a94491c060c5400484950b5212b470445a99c1611c411b8242846b0d1c35086fd08260b541ba837901d62d0406485f30bf209bc18180c70bee060c47081f11e7e14d425583c71eea41d49fb8009092a03341e481871aba071c00d8ea91de201342d482351cae34bc6d68de71dda090c4e3820501be03fc0a28397242116a60e383470d4241d400d8d311dde234c205824288270d1c35086fd0be64c7c1d484131d511646900849e88270d1c35090750036071c37e85f3263e104c1d488d2846b395c11a8d2e8a8f021445c853489bb117c2319201282d0ea618883a8899f))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb72409c0850102148a3fec0870a451ace1e683db1d7107de01981f68a0f141c3598e4304123a923fdc16b061d1eee4cf899d066e26ca2b5c7bb0c1218342b586ee86230c444cf47f993e6296c19b8a068fe7191c8188b728fe30d540cb47ed8b2626a23f5c9ad0b9626c20e3c64d0fd506be32681af038e11b450a47eb99be251a3f3c3e307891f46935819a8f9f05347ef47cd829a054c6d447c182be49aa3dec72d25591eee5bc8c3d18551ed68a08217217a1a223c5c039007a00dc68546358c6a1e2a2a4c04d0a91141e35985068c6b038c31a478b8c6a039c06f8d168efb00e401d80371a110f0e22d83e3078517462e88add0b962b6a008c77d00223b3a3bec77d1bbe0b9c6e9477d85d20bbc73d474385d20bbc73e470785d20bbc70945d18ba22a42381c58d20b11c060728049028e4a84949445f89b2041c58c43c38c8e117c22d83f907850ace07281a30ebe1d8439087ed0565188607186208dfb0b9c6e445c58b8a188236ec1012449171607385c48d670834102820b03fe3942354c1df0066070c8b040c181223e64060875d04f2256a062c091006e1c84062872d04f202aa352c6a51d6a0f2c75c46a587ae0f4475945078a0e07fe0fe920703fd141e103820f1c910316283873301891a8602982130119113693991371a25073e22681ce875719341d586098c1229620bdc04f02f51a767018d2b0f7a3ada34dc053011919be7ee82fe8cd319a479483d11e3919a61ed83cd1e41198e06a80e11ad5197e6b8914d1a55195e39e87430e661cbc9398469255919166b892411d7518d631a80dd01ca349a31acd1501c238622f8c5f11aa2035468a462b8c5618d407080db19fd18d668b80d51aa518ae06e80e501ae340a312c04f01d20232310d13919e235aa304c5cb28050eae1d585d1289917d610b821b05b917c606e80d71a01177e2b28ebc843b1834346821c8b933aec6d28ddd24be3b0a2e2c0d91aa516f602a83df011916a60838d4e8b4300a409f45939e52159479845918ba2171458e4549808e352a27ec0d901be33fa0aec15d24d5137631a80c2899f013457c44cb812a05c225ac40324f912b602480390e2612ae3a3851f099a208224dc3e309ce057c2924301860212d221dc4432482464c45542c581c21c4c39087330e5a49cc23380ac84030084162868883ff07fc100820f041639d20ffce8103fe3a9a060c1a120420302209c15f0829102610793b6880f105485f43f789aa48c423083b487df096c1e3c21303e50eae538847108da2f221d4c4490f150e361e684410f150e1e1c3838d1a86102469c438d8816103478c43879e2a34fc2088f24862735c42218eba85f7179c22284411b050a66103820b1c9508de445823711a5091614c8a13048a0d5417d42458626275414c801b053609143208a0b03f643aa122c6810e0d006e00d82990d020e1ca2f8a1280371a0400d83470e11006e00d82bd048a0ea218ec3e5093d0916340867b0db5006e4e883a9075629d43088221071a22a414c828f003629ec55383c7144e0914377883f09360c740b68910878f0eac53a801b14f60a645538611044222a414d829d0d0e0a3c1fb8fef0dde20fc24d831d02da22a448843ab8692279c1a3828707520c141ba438d870e0d1c0da838d07520c141bb43a994f2029c521438d870e0d244f381b5068e0a3c199834313a229ec110838d146a3f3c9aa816d144e0c743cc884b0fea290a1c6c8a905360a74343838d13a20e1c1a489e7075229d4308834314f60b0c19986870cf61bbc42387b90756419c51343ab8c5e0fb441685f1071e169c53343a9a88e0af4988438d8a6e245a1c3c9b505f60c441a383138d02303a188c34913350bee14c899e853f21dc19c88a08033013c00c426f87ce1b5436b82d1070e1a22124c3810f3a1e8c8b883b0848710241e980e108ea1f0c3e087a320323e4492a4239879a499a119c1c503bd079e08383d91292350433541d5841e00e40a7916883a7109c97c413d81ea0f949414127822204f203cc0ff131d00960b4851e801301e400486bb202900260ea8127067e009403c80091486074c509869f13a2294453384a303ce0a7c53741e78b020a4c37286b526ae0aea0eac1d3024e0cfc01280791486075450982930dca1a7c85884a10a6e294452e8a6f094613f42c186b50e4a1f24a3184c283ab049c19f8a1313a215140e982930dca1a8485a8a430d3e00948588a2714a2299c1cb84a30b023d148f087f283a7049c1a189fc8013002453a4079824e00241af8079220629d203cc1d5024e0d7c179833300f227447bd8ff9139209444db407983aa079c09380790df200941a183330466074c4fe82f3052a1b9434f823914ce294453784a30d72160c392877f15920ad211cc2950cc6171453741d38d421af40e98a510486128c35c82390b02299a121c69b0d3e27d211cc2950dca1c9412489fc8467049c1af910283cf0754093835f05e60ccc5218f7b1ff227641288a3a83a71a840e941d5824e0cfc0ea8a0283a7074c8688f5b0c8642e20eac12706d60d7c0128343067e00240ea8f7b263e3fe4872862b0c8e282c4f4869f140a26ec50689d51402128c35a8279052207ac1d68cab0b690756093833f142501e6093835f05e60d0c19f83330d421bec85885f30c524c7c5138a4300f2284a0e4c1cb03ed) (ReplayFast.packedGroup 6 0x304943837b031e193424a83c281833d449ff8fab102e17dc25282f111f61bec0608675030205a46ba84f885e33eac2fb8f7927da129437886bf148e0bc41a243c390d2214422e84c108710e1e09b84e7159a149a060c62109fa19343bd83c3087a496426683870be611fc0d780c08cbf3af4189865e8c43063c1bd46179d86460432f45f38be63b0c6ee8d2b1b4a386c03c901b03b1182e7588ddd05d23a9a302cddd14ca3692283c0ef0ecd07fe0ff85068c0713a40cd45f39a52376c6b68da3255a403c41045d58baa20822f3c8210e8e1d6c38d45d58e921d3480c873927ba09e444f445d90aa11742e4c55907e510e678d84391d6d171e04a86168b2f0ba41738dd48a930f441d440c1913a0302292c565106512de359903888674e24720853088033af42208eba87fb3b7c6fd82e91e150fce79391731d850f0e85883e707e64f3a1d2c60b0c22271a095c173080204aa059c02b016508d6869832c804f009c0b2882f109a191c29183fb0b2d03d65f9918c80c70c141be4027a18a1934013806301ea213493090e7007e064c2ea891a81eb009c87384b7004e03d401384b700c6057c02880f1129e15bc0dd8189027e1c2c01780290bfa238207ac3552106439c3e0940480c7009c0af806325ee009c07a835521cd03d607a8063004e057c385930926a503d6013815f00c64bdc03183a5004e12dc078815f17e604fa031c0272206421c41b88de804f009c0318235124d018e25b80f301e9009e031802707fa0f0c25b83fd004e1934409806308664be42bd4433907619f48628525210a1fca1fec81300c60ff21e1c3a508f614721d2c57b0a3903d611a84b7218a193407a83a5232e0f0c2158916874b03d411a8927096e204c11a80f50c9a0e94219447385f62492219d0c50fd6180c79440f5846a009c25b90c501ea11cc1f484330fce114422986e1016a4d6c28e443388e60fa425b8235004e03d440990c5210a48242a486470865152611a90c510262122239c235004e204c862857b10aa1fac3f644338baa1b8405a43fda18a21221d2c42b120508d67bd90c5109a08d4881881300120d3c4d689a7134a268c4cd89b3133e1ad41d684a30d2e1b8c14a81eb0b690266483834480c7421c2fe84b72206204c1a7853101324b0c0bf4027804e0da488188130b8e0da4384867f0e1617f4477402780c60d9c38585fd0e1219fc409802711de171a031c4b71fee009c862925d1026171c2b78553210a0ff40b48472804f0e940b484b701e2204c0dd864d109a235484385fd0ade440c35d83670be610cc86286c700c6100c3f390852412009a1d2c4b71026421c2fe80f102d2453c0dd856f0a61009e2a485190aa6214436d86690c4222dc351884f074a07f401342fb85f618142f34473896e204c8a190c50fce214443488b708e6130429183e71e36193c75b447390a222dc0f881010b9211cc327820b1dc511ce01c85490cd2188445b884f08e64842494c35506f523561f4857322f122de3348d851e3a37e47938ebd01b20ea2427c2fb268e09ce06d80e71ae103d613980f50af512de42784b721cd213e46a884f116e249e2a1851c91ab213c40988b70a3a2354862857b08f6212246ac16924ba23542914813916e0d6c493835524c2204c9f04927916e06d428e484f916e20bc41d867f0c9a213c48b8f4e909f431445b84b7210a20bc41d867d0c8e0f0c409884e8fe709cc3f943fd8c8e49741e180eb019600b41fe8b70905f431425b88b7109116462c889c68b5f16bc417452587d21492492cab9156e17a455a492381be038475e491192221c22331c0df0cc512de45b835b0a3a204c1aa9261036a4f840af84b692370f0c48bc3e90ada1492488c70b0d02445a45bc8b7060a22dc485c0210d761b6a11cc441047117c6004834489fb13f42f8470387ce431c9e7936d0d461c0a23fce3308fe38e2481c56d092922de8818f7b06aa0d3c00488b691f7193424a88c691ef05340a38d8e91e30f5c1e88f1291df15bc29648e3829a054c6d548df8bfa14c21f5c3eb0d11171674c82eb1db508ce119860688bb171442a885124da225a1c5c38b235a117246ac3e70879234e71d83ab1c65231e4638387142e22c450d48cba1560dea463c1af1e49230e70f8dcf05d6385a013c02711d922fe4d889a5014e267a21cc64f1e290fce21e8629216210e41f983a4917b193c6c64621828a053c6f242b78c423b120e0c99f133626644d682b7038122de4ce899f13661f4c4cd44fd81c613f245ac237133122760a381531bc9225e6ff8ddd0c9e37e2310ce770b5a3aea2e2c6210b89224675182e91d5922366f98dd905ce3792445c107012a216c0d0488986a60a3243ecd2b1a8a193c69f4879835e21ce0e38f2890a321cc6d2452590a21492439cdc70c9e36fa164c02105921b6a436c20b1fbd21a67928ec10c9e3cc2431cec11b4a130475b41ef83de3b1242ec3e9093d216e7f0817090b300242a540c19a7e03046c240bd9336267c4d980bd133921567c38e1a85870b0c85e47f38c8e0f0c41780cb0bee00b42cb8b6f0fe5213e41780cb0bee00b45b841c184f20702424c9ad134e26944d192c9136120de0c7923c83933e040e482dc8c07268c23489a083730b6c0dc82d684e3180c1384819920e0b6a2a4c0490a91205e1f393488ffb022c3fe429b8536)) (q (ReplayFast.packedGroup 6 0x21f42a5800b25220db41e48363068607fc8978851028a20843a687470d1e4624448400b912e1334005426580f207c63a3875b0e3d02c6060800d0162057c274854b0dee519205ac55f1d7a10c479440b1800e003492980b1013b453c04e400d800e003406080b5284a494c271906d020502d60f8800d000e0fcc24d9157099a02d40c09090816b100c05a41f1801a001c24d915707e6100c929893b099a02d62568854801b0034003925320da4242006c0070162030443e889708061334006929107c60f9c84892590306214433182fb104222dc168874d0c9e1ce49398d70801b21f444b84cd10aa18d40f8814724b22144006871e8163225c26692531276002e42a863503e249642f38850800f030432685150d7e145c003800b25ba41c41b683630db600843308913230d002e06088590182001c05a84e30016172400481810205002e05a84e7000e002c17d840310fa02c4273865e8163453405840b5816a0994003427d904215043a642658d7e13e433c820586da1b6a05ac8970182001c00586bf0592214428b8515099a01541f98145009200e405a8ebd1d8a35c4222827307b620843a687390e4649cc0fe923b10f902d60a28049080600e405880d90baa208443e874d11be081479440b1917a3612005c51701d606ec0c19090800f145c35f85150182001c273800b10b20b24326885511fe100c21280b11c52346471d8e391c6238b46aa844904921ef2058c855003207f43268507087e38a41328d191b2a38ec70d8e311c5a037c12480b50e5a053c70f80b104321b4a13dc71f28961d7413e8aa2816b013446b400b8c9a145406080b511fe001c27386bf05921334005885d092a034c077843f04f6031616880c51a563aec75b84011ae10b466a28f211e3610046c640c58f1623c410680c505a205346878db91a92100645580912326030a168c0570e423df438987370f56030c4558d7e818b015c6de8d3d1b06053406242bd9a8a45346c6427b89c61afc9e786a30bd61b6c15e85930ece4424381400b8c9a145406080b511fe1afc16484250f16100c00384e70a2e002c6d28d2b1d763adc352814d01ba013430b8507003210fc0fe83a280171afc16484250f16139c28b800b1a8a371c7908f1b029a01341e5944b03fa09ec13e80190d0a3632005c429084a40fc35f82c90806002c27186bf05a21b5c4649109057a461a168c3a706f5002e3c584e7001605344718d911a1e36e46de88c905be0e04168872d1b321e8c4a2400b841a139c47880e30a2e1b844788e091a7a3c4c16f85b70e5a012c00580570f463a5c00c8945042239a205ac00709ce030435f82c90a2e1454266840110b1027605a809d1e7d10c63348430880319a4428814d00720fcc20184ad085e10e425b8ebd08023b1475d80e50abe09249bd44b788060fcc07184b71e523c842af8441158512de334820d0c9e3c7402683a3232e0bea256c66910a2053401c887d0c6a12b42188ebd0802157c25b44ad9e523c842af925a8863083432786e11e39001e06086bf0592145432684cd000e21546e788ff10b21094163c265009234646ca8e3b1c3638b40a28821041a037c3454007858e030432688590852109481f851511fe1afc1648517099a001c21884ac8ba7174c1cd44ad828e01246d28d2b1d8a3adc41080dd07ae1d34302807d095a0a94725820305c239da218c5150d7e0b2428b84cd01c6051c201864d11fe10c444e8d448863038c0a3864d11fe100c2128431113a343a218c20d01c6051c41084ad0e8e0f5c3ad8f991a71001e16488f71a22377406e864d1bfe083400387611f31001e01b8739099e37dc0038495090e10fc9398d4c800f1cbc01b8403084a02b46fa800725450b1e35f82c910a200e444b814700921334410874d0e8e10c475e8ec501ca0f6c389807d0406083c7258e771d4e0b1c9224431912e133406086bf0592214441087470eb61d3401c814701c6235444b804911be3ca442c8205885e10c481f8f1b2542082c1028ee31ce20b1c8f748df841a193c26787231e3a0f5c21c842f250923560a38f9910f922760d0800d8eb61d743a39019001a04ca434c14703410b26164912e83e3215426681f1112e213e0a381070eef075c09946ef820e263a1d2d03508b50aee1d28af30dde211c81d8ae715c22a6415d8a888b9303c449d40c1909e21a43bb9253018224ec42a85c902b1213e3bb864d1ea21dea424c4a51eb11dde004877701821fac434483b94b2069c55e483781ae068a408c0e5102120ce06e927689930554264423f8c2208fa32dc0530cb520be306946e81eb03c407a42718bf609c2409c16112611b461f286d08f1319fc13143f9809e1e221dcc3f9077101be1f4806e8b6f03742db466d8c5a19b23f9c32106f51fb65018a070a7628423f5c9b3135214ec4d245938dae145c0a040c18182164c9248f9a8b2703041b680c102d61fac2938d8907920fa44288855007205340ac88690aca177c2c98f1d01c6083437047eb8eee21544348fab27fe0fcc2fb8559148e4b123bbc64d1ea24ffc24a476786be0662385c19306f51b860268fde870f0e1c0ca46b38012149a060c0c11f3517ce0a284ac88ff4d442dc84a709f111761f480f909390f0e84a877707ce43b485e40c18182060c0c8837a85e319d49ec40c1a4b23d447d593ff102e) (ReplayFast.packedGroup 6 0xfce04480810939073e21481cf07e510a60e78e34838b0714983442387ca431a203c3e52691100604980951a090fe623e863d24e225521f9ce390ab638ca08fc151023d0fae08092bd27210f0e06a83c18b8e47b489b43b986722a0a1d9c4d1079e142a1d5c27114b90e9607f8cee872b00240ac4387a04244da1b9c699052608c219fc2ab17f50b6e00d82da86770aac665427d89aa09f2191ca1113f60cd44e74321941a29cc19c89ca861327e4539833714190c1e06b84dc85a343e43408f5685930ce419d89e8851b1b943f0427184e20a32006c30900190b0e247848901190aee0449472851b38dc795855d1e5d0a0e4588a410a7a285a13dc20d0e4509c61388e390ac63cb2138c5550ab238d212fca79040b290c096c0a71425028607780a0819318f423140c187d21992005c0090015011630087a51e7d002e02286bf001619dc55086da808b001c005858d0b1e18044d780450de2248205ad455062e088453e4045894a4cba006c3070119002e005800d0012152c9fa400d80160114a3090730d7e145484891df218a4dac1d3800c808b0d3c8ef40438d4e02d4783400b8d7e0114004851500860cf453d80c10016290c4e889fd144e2394533400b8d46187c00592290919030602183f509ee26d205ac613138d02660159438808b001c02189af069a225448a40438be2005e35f89568017010c3518fc505864322003c00700160dac1b783610f6e005c2c4858b193a33f467486090abe33ea00bc64d0f6e0fa433e86830a4e057c13d825f04e1002e022800b002e001c326800904f63d4437c864b07f6095c42b40458016005c003836f001201140608158808b002c1a1912f0012494c326800704f60d848ef836f06d6005c37c8045072a095c8cb8e410132205c2959329212a065c46988730e1e139c22580c88133002c0048045000e1be4326827b04ae0e541b091df002e108c3879329212a08144394045800e0d848ef89b5008a1294003836f002e03cc315800b0dee1934004827b05060d0c897925306c20cfc1b584cd0336066481a8603266205d40af86890f6a023415193db07861df41e4840703960bec05a83ab05a1011600586f720f500761748daa801702649f480070132005c022801d06d60d8409683f11e823d0c04f82830c96095c22c862709ca105400585170d59007604c801706e6001c32684a51e82215c22d90ab231e139c272847f003a0c8c2f5827a803b001c1b5864d003a09ea022c09907e2001c1b0836f06d6005c32683a526623e9c09684f7008a09ee0638c090a4d011628a86bf008a00841a24099800e005c04c80f304f50a168ab9153032d09ee2a588c7102e3eaa05ace99016a080c7944099800e0d8400b809923be0a1428a8007051a001c1b5836f06c204b4848818d04f64f82142c00701320a14146cfe9285d0a16003801706d60dbc1b0809923be04b40279091031a4f84142851704f7096c3878011040b11b451a40c991c606842af8dc50ebe3b8478f81d51e65030635580c11c66156479340c18aae159471c40b59e3a38cc3e6804d08963f7a04cc017016a14541f383e300ee001c1b0836f0c9a13eca1790ab087a14dc25283f5120210dc31380c70d5a43bc239860302ee05e404c919e816b02d4003836f06c2477c0cd89b4816b001c1b584e902be50bc2938faf285e05e400ec01d0689005e326800707d2167c8bf941d0182001c00b864d07d2167c1b0836f040a021c28b8f51215619348bf859f07e210a406480b508aa4b42064c0fb033603241464205800e19341f4859f1ea20fa4293864d000e0fa429b80c106c20dac07d86a10b3e3f2c839836f06661afc7d4805508a640d4022848d00420aea060c0070c9a0fa48bf815f0b86001c0af83e9002e0444326859f22fe0fc407d852702be01442748045004225a200bc64d000e0fa47a0859e800f001c00b864d12c20fa406088ff0b12162c2c780090686079467e88930b21005e06080070cfa25841f482c90fd225042c4858b0cee14dc19984fb285e09ec67e8aef07ae005c2b582051939005e6428049002e250401e88f71fbd09ee326896107d223fc4a0803d0bf618043b283f92062118c201845d198a33f462f8c9d18e6015c1eb814d04f50b26164918a85e317dc79f42c79bba0af61748eb0813b424404e4233812a20420ffc38107960eca0e3c7630a9d05fe2af81a2818b424442c40b181ba213a006c3c11f51002e08c817f0646467a003c0070182002c1f4918b0c9a23fc26692530ef64a44293849f02be1094058800d070e066c19081ff038e509432683e911fe4a4427e877b24a6127c21283b90852149c03983f1087e462c26686ad018a129449084e508a20faa0ffd095220a0d12006c007001619343bd80c107d2494c24f84250a4e057c86692912316133422982f1272600320e3c2c71b9d00360e3800c81630304005864d07d2001c929849f0a4e057c0b580870ef64a4447f80b1016b1094214840307e2433421f80b5220a16949c986751f52114411940b58ba20af2058c3e9093e10a422a85af06f500367628dff1c76371c07185e68017003400380c124a602c404e800b00a2138c274815f22ae126c1f993db0a4e022c2a59095016a061c2a3891d0bfa16ec43c40b590a221f401b88550c6a053405a81588017030444b8049099a))) (q (q (ReplayFast.packedGroup 6 0xb8c1848009210a08b41a48321014e1dd451e432186920884538827910de21941998f7514c50b8e7ed8a0b1fb60c2450689bb0012283c171908504590c267ed8009096622fa181ca6b014e28ea116c9e7045a2ca44cd42018402266a116c22d13c50806100830313b508062668599036a279c1aa910309663fe44f189e10402009c23f4303a8c2279a164d1590edd0a1630d86ea849b0b24191417b81b6110c2a040ed829603fc41084bb224d02fe287851311d10196021806500ce02fc2888027136902fe1de83030087019c28d85190a221b9c29b8043049a2ca405f8347033203b40bd80cd08fa006c14285f4817f1b9c55580be849b0ef403385110a6e26d48818027068e1b9c1908a0d149617bc51e40438a86019c288853700862ca4373845907f61172021c067025e4db4021824d0dce117422c830888bb0de4247837a88b30ccc03182c88613019c288853707f5010e1de80670a221b9c29b84590d76440c7bb8027068e010c19980630611010e22e8a9f095a0a54021445d8d2e1a545fe44598dce14dc22c834506f20d1c1648537017d1166031830506660dec1fdc347017d0ef6033851b0a3215b433342a189520f848be8fe527ad0226a30857d06b61b2437683550332070497185a10fe1019e2a28067011212cc2be806701120d6c1aa945f28c23cf4930867f0bfa12220e0c09f25c50226033857d0112070424584812382431484289b3135a267c4d389a31342266c37185830c66088c30c83ed107a2cba0e0c089038108b64ec80a713a908064f289e113b60a844ef408981120804033408980ce022411692ff117d0a365268a37014e2812116c0890383019c45f9085218a43ec3dd81c1135d02262be80670a6e08b41a791030a860222116d0c50902213483989b3135a26bc4d882a1134d08061a78910811342147cb91f90112126455794350c55022606380890c55019e0338a7a825f4dac016406780ce26d4032825e80cf15f40338491092623d205fca51148617bc50940678a860a342be853700ce08040978b0f07fe20fc42287f7108e1ee43718465045a289c5218a3513fa29e496780bf097a12bc638883484031294232820104be1b14302422d894a11941de820080cf0a342be8067144e29d45218a35144608b45334067a1fa019c1f093bd094a120c1fd83bd1e9a033408884592126480c467847c88b304447d790a521250a362a18537136a290c5288a27161e154c032828d07fe211c42287b9101a1f2c3fb848c851b284c25186970dc60a5435c845d13fa076c3798845051a43cc5338a6f0d461162246c8a3144e229c5288a751486123453c84ff2682176c2ec8ad31c6a053c46281aa8c6b03bc846462b8fe60df2100ca2714ea29e43368a6e83c7078c100462783c650421cec1e3073909be0f1826e8143078c050461783c61e221c4c1e30711098e0f182628c13078c8cf414183c60502303c1e31f1518160f1888284af078c12b411983c6046215fc1e3057d0b060f182c08c07078c94c44eb83c613aa2ffc1e322c904360f1810c8bf3078c30345b383c61a221ffc6e90b66300a019c5f90bfe1972016c02d00660ffc470458587f64de219ec33d11310b26164858513750a863468c23108a1fdc371862d0b960a8445746018c5a507a2fdc08722a516ce61186970d1a28fa246ca7914f6294451385b314850dce55f88d115890cde19b8372883b3cd424643f987f21992203c41d080d0e8e01e83a2858b011c16240d182aa0342095c34d02550fde1e783f684930f5c12445f7897219c22eac0fb07d223f2198c3310ba917c619c86a68bab0b741a2400b8a22002a0f1c5fb0cfa1c140f145c7860a1fe2011c0230b8d174607892ec8b8f01cc094429ba2b20a6c0f944b78d1a12da2cbc88d05d2165a2e1ce1d05d638522b0cef71dea158477940898112022c18745bb8856214a003c007004d16be0788b408a7b1b0c4b293ea8137026c29e424b8406133a097cf6f12ce44bc09780890495165e1778e808aa3109c94244fd8aa213f43f245939c463be42af8ef28b233af475d8d711d6e10ec701458f8ab63afa2c6c74b00f5162e3a185971bc1092e25284f109e61b14415409b848e092a022cf3f008a026a2c4c6750cf213ca0fdc445226d033e0778588805707ec0fc802b0106033a2c4c4530a8d15ae8ac8fa30e2d145e28b85150119159637e8dca8497092c6af455787b2142a2a3c3e1093914f67398d688a6b05ac28f44fd8e7249ca27cc51d0a02153479644dd8aa62d4a25bc5cb18461e4c41740bf8d2602fa171c5cb05c508a61a68228895b08841118afa8527128c37282930d3e20a2247c305068912367c983c48913150c29a817725c6066c376926a88ff14dc2bc447d868a0dda1c8ca5d0d9229742598a5d06aa0e5423e8a4514ba295c52a8a2b1652296c306862f14b21a34a2285cb1002200c4028715103a20e4375865307224e3223ed46714b90b8ea109335047d0a869c682e3054111ce99a865088cf190c9a6400381b6000c89b422982f208a2231cef51bd2134c77c445d860a1b7a10ec5cb0439116635e86d888ab1ae414a882688a31e64425870c83331f440cc4229a3fa08a2225c02111b110e6081852e886319e433f86da885337cc76b82eb1d29026e2fb85fd07ea026a1e1c09501b60f0c2e384672471) (ReplayFast.packedGroup 6 0x49ba121d3051b4a3b0c6b880131d7a11142a988210ea208f63cd854e84774c146d280ed1d6e004c75e85530ade3b0c75f84d307b208ec6b882730752208475d874d250a1f14201882284773b0c9828da51d7a465c43f83851a5610fc491823b08064a142c2423b87b2134c07f84750b1a1f0a076c38f260a03b450c856f10c503b69828da5028a004c75e80ed0aa608ec11e91971a56248c1218ec10ade3b0c1a78ebe847b004c75e823b01da0f4c2a98d7104e611d43e187bf0f461ccc1cc800f018508ee21f838503b335c40d0c4451d85049e0938ff71a55049e88d92ae81db100c20581268027154c2b985711d863afc760814b09a603b475b84b907aa16a47018cef002613b42018411024f4a1c69540ed9d8615cc75f84d30ae23b0409380ed1b49049e09383830ae63afc76185710aa6076498292971c0606842d481e587ba3b120eccec30ae63afc269814b1ae24c14a358e02824f3b0c2b98ebf0ae23b042a98ebb079e049c6d293050ae2101c298412789a6049a063ce1b0af215ec0068e03020e386c7608ec3018e34ac0ec809310b5031e8fd80c6832b065c0ca8f8904ce09ac2ff40c78aa6386c70183e91d860794240823b0d82031a11dce1b01ae081e8928d7083cb0b2c21f81e50d820f0475d84531ae10796083814701ae35c41978ebb09b2265c0078b18834b248c049840d0e5202b20d0cec1099a3afc25c8eb722ae37742bc857509e24c142a88e031a560576049841a824f12ec1d24105801a380a069c4ab0eb50036760800d00ff1564761400d8132068404c8105024e034c0ae807f1bba0ee44ce8ec1101e1cfc3ae85251d7a0034761415d877226740b58eb1034a49246d281e502ba377440782ef0e7e39dc3ae82150462068a069c09901a606820d2c19f06f1034e0cf8099020a049c103857b1d8600340698ddd00fe05748ef89fc81a704140d2880e801b053409383e9013205ac08281e502ba3774532880f09b21cfc75d875d00aa068c0698231001a1ff20f2c021099a0792103c9f307220084266935d1b4a07965328ddd00fe138c2748eb1003616ca093c0991d823afc0938ddd1d86134c07681a1a6ba3692093cec11d7e158c0828099033e01fc0938eb1099a0684010801b09d63aec1e781e50af226a20f2cec11d7e158c0cf818d0af235c406b80d0834315e44f9410581323b040cf82a51f1a36940828ebf0ac612ec1034105820a037406b83731a55041608284cd01320a947c68da5029a00e40cf81a10eb61d843a388211bba01fc27383791d76002c0f281e983fa133c76241e58ff60262082c09902d60a947c68da5029a00e41798ec1198e330c0ae8ddd03ca0d1c1af8ea905620a9c1578e4b043208c40d0875b0eba1d843a3873f22be041443183e710421ae43c385230daa3b140f48203249a133c75d423181ca035c75e80191ae1079604c816b054a3e346d282f3033e3ac41bc81e50666208435c82ef05da39dc10a830f0dae08c406980e511ba0fa475e42319d8a36940a68ec1198e330c0d0875d0ec21cfc8af81050d3e218c33983e70f0a0ad40e8863925560e0c75d42078af228e2093c1270af20e420f2cda5029a3b043a487470e7e1d6c8af852510c63af476182a103b235c4695809f2529026681580991d4e063c6ee8207054a0d441758e7722b2392c15689671b4902660cf862b033e081c1be82a501320d1415290b103ca26ac82d8998840f40ac1a38ea702a605b4760819f0c560df4103819112520d446b88ec3045a0a843ae875f0e7e1e344fe818f1bba203c6d2833306860b4c14c82ff05ca29ec4e8821f0d1a186c1188a12840f0ccc0a9899d133e0d0c14a8319133226cc3cb861b044208c43b8868d047a08ec7cc82070cdd111e1eb8ec487e7455c6ee43b9828e05346ee90f71b490dce8cb8d7084fb3aec189827c818f031c75d434f89a62b1a150c559106d096631885cb08e650820dbc5110d7e410c33c84f50dbe06dc3328491092603320dbc1b70a221b7c10d86bf208619e427a830d00ce243c12c41b78a220fec0db42938d76010c82541dd8d7618ec825804303b9096636f83710afd04be25d8508818f3ffc29740b5812a03fc3ad875d0e661d1c3a9873f243e20840b7880f22be1ae4149406f9f02070c7d293ac808f024402380dd006e0b140d5404387e601bc22c836506aa0d3c1b480b50dbe002428d80270a3223a40218aea816b01bc23e845906ca0d541a9834f068e1b7c30a8f6d1112002414a8277123e242c3dd80b50f2e1e643b8884b0fd60dcc0978adf018e271a097c8d1150e17b454b406fa38204bc171806e818f1a5c2f8406fa0e60d4c063859f181211f41b2836106aa0d3c1b48277218a3f4c12c82a100de1eec0108141088e0ee456b444791861484223855f0b8901be2c9806e854320ec29382a080df2a3c4378ad080871aec02190870bfa11742bd852d0cf201ba150d0730d86190431d82a1039d04be862845906aa0d3c3619073025e4d2a1f9c355074f0d3c45f412f894a0da422e850f074e04bc2f142a187e60a8223fc511004d11f61aa834f133d117603385788593084c164445986aa21821fdc05112090ef6010839c864751841c843098d7e1822181c0670aed0b8e17194671fb6002445f42e386120b8c004830286130b8c0048309139a0c8605389c08613)) (q (ReplayFast.packedGroup 6 0x380c08081b1011a07f407686b3145103b67618da51c0604040d880951d7e07647609135257603b20eccebf1c0636940808013064a34ac06a81d91432109424b84231e9907660a881e5242106c66d283c907d20f941f08ebf1d6e286475d81510702112426883af0f5a1cfc09040ed82e2380a042c0231b4a03b41b68ea7029e02dc701803902b6004c04281bb030e3b0c02b8d7104e6111489b873702871024762408580463694076836d1d4e053c05b8e0308ca00e4009808501d603c40d881d91ae21004695914d1352268c201840b08e211bc75b89af058a121431e82990b3a0e2a076c051004603b40c4815b1b4a067c4058ea71d5204ec018802910320aac4ce40ed8046369405b8e031d520404758831501da061c6b882731d8602542228419226d03b675480b71c06056c009813b2252044c08a832b01da16cc29e84e915b2163c76140ed9d620c5408d402382124632009c01300463afc0aa80ed1c35004e01180131bba03b470d8153029a3a9c6d28109034a008c0768e1b002637740a68da50212050c09f41a589d2138c1604105801a386a011c02301da386c082823d0466154c0768e1b004606941338d7102da090a133c0d7070e20da0d2c023034a3afc1198ec302da03b470d80131bba154c11e82431ae2025441b84490eb63aec3a9919101fa05c2121c0ef086508f6011816d1f36004c6ee8023034a3afc0af8051027e00bc2ca4233804615ec076c02300263774076823303023e6a119c1a51d7e004c6ee823322de380a119c0ed004606ce0b68f9a81db069475f8ec30ae63af40098ddd129e380c0d98da5020203b40c38d7104e6025422281fb91b6030a0d9c013241a37720d2c1a51b4a07ec0098ddd036a43da0d2c4fb004615e40d280231d82004c6ee85531d8a0f740d984cd245a380c0888181214906ce0118ec1002637744a78e03226a040439e875323ae061c0d941a580463b040d291351c0607ec00980b71bb907ee0118dc0834b069475341b3899635c20d2c0231d8212ec2a987450fbe143476240c7841e133a016c0dd01ae081c6954023818e008c75f856f1c36004c6ee91571b4a05342b68ebd01ca3b0c2a981a30eb61d843d587c5005a143c2738ebb08824aa4953925709be3ada063c4cd005b008c75f856f0ada3af40098ddd22ae36940638d7124d2154c70d80e5029a068c3ae90190ada3af42b78e1b00263774028802d06b2150c9b6869c818f386c76180131bba057c063926b1c05031e0a682328047004c6ee805109f6019c2b88ec3004613342688ebb241a004c6ee894f1c063af41ec8ec30aa636940a881a51a5603c48cb8d71088a031a0d2c039002637744a78e031d863af40ad892301da06cc0c380571ae2111489b92750e6e3adc39081fd0b7903b600991291bb9008e0098ddd00a213ec033815b004606047d740238026377402884fb00ce15c407680231c0634ac0098ddd02b6154c75e8ec307b236940a881010fb213ec50c81a51ae203ac0c38093124600dc42f81fb0eae05c20fdc3d90aa61e743ed87210aae07f42de8ebb1d8a11042e783b4834b111427e40ed9c06004c6ee805109f6019c2b88ebd1d86154c8cb8d7104e6111404a80c3047a1cea063c003080602e205bc1110302436a011c3f30027004c06380231d7a15b475f8ec309a6019c02dc3fb1101008e02d80b70026031c011806680b703b46b880b70026386c92c81651d86380c222913f099a136475d922b04c60f8c02d8031249d03b68cb8d2b009e02dc0098e1b01ca11940a3855303461d7480c80ed24fe02b475b8403250a3aec761857d0d8205be92c8e0281db004c06380931c06496403340b78026386c07280c70a6e051c2a98cc71986369407f80b71a56068c912875b0eba1d84399874720321cfc3d087c5131e203c25186b90522209434f87250e4e206c3e480ed1ae2013c03384fb09860f4c205870124fe485481c8479001e18442e9938a81db4ab444f9273012210142078843015502de6d280ff0026386c07280c70a6e154c6638cc301da3afc76180b7261606a43ad92770d82489439984d709b63aec148869f07c61c943e484c30e0207f417a8ea702d618940fd40b79c06004c0638543016d03b66d280131c36039406384fb07b2465c0338d7100aa09f2009c55300263af40768e03020e06942b78ec31d7e134c0a583d919de01ec33587490e9a1d1c80c87550e72090c6d28a1902de34ac944842f012e4a14322416f820e3af4024892301264624902816f14ca0cd417e8ea906da3a9a121c1a50ade3afc76184d301da380c083807b0e9a1ce42a980131d7a05841218d2b1246099c07581fb83f635c2133c3d902960124269807b0e8e46240fe874d0f8a19ac133840b1d6e16f475d8ec50882173c1fb426788f2176c762424382c217420d2cec101da380c08380131d7a3b0c0d28d2b0486465c7018d7104e60f02121cebd088a0dca11dd2851d6d03b60768127a60a3692076c23b1d82004c75e80ed1ae2090c0a280ff024d03b6009887f070a16148cb838508ae03b475b83df002608ec21a9284848703b475b8013260a369411d8ec109763afc1f382430306465c43f83850c964ac41f884350d99090e9828da51d86004c75e8d7104e60e3475d80ed1d6e4c146d2823b1d8212ec75f83e700260e0c12184cd2566) (ReplayFast.packedGroup 6 0x203fc0571c36008c6ee8107005a0524023800f02da000403f84cd02661d2439f8ec301063afc042c4e5010a0d8c75488ad04c63692042d197033901fe023800f00fe3afc76180838aaa156c760842b1d7901fe009861480af011c007808508563b0403f8047001e02142138eb7007a020c6b880d700ae00b40a9800103fa004c1c881ab099a0f5493b8ebf09ce3772042d16b001e05b400990910721020e8cb8047801e100c0168d2b008e386c0a9872b05bd011e023802d004608ca023cd2b012600dc0078403000200b40fe80571ae203540238e1b004637740a480830e421cb4056408381063af41ed8ec48107004c2238eb7084a16e476090b1216d011e6b880571a56003c201816d000200b40fe80830116004c0a9914d183e16dc21f846b1d7a151c311905d21220f12007c001005a07f4041808b0026021402b8d710152386c0a980d7008e125c05c843f1a5649cc761803704ce1cdc39a85590aba1c847608ebf0712003a023ce1b02a607f40418ebd03b202e470d80471a5502a60428d7100ae05b4054912b1a5502a601680231bba05240418013000207f4045803701aa02a475e8497087e4a149398eb70e6e111c39040a981aa02a401b802d004637740a4800103fa07643898733034211320ecc3d30475021601682f3010a386c01181d8810b000400984871d7a00b40df912502a6004c2438d2b124600dc75e81a3110a050c3af400fa5b2369475b8101251d0006041800f000202e46954001810a380c01b802d1d76000470d80231bba041c082874d0f62052400780830116004c0f4806b1246125c21f8ec309b20ebc455837f07423ada082c0231bba0524099804589b23b0a000cebb000234ac06e80371d8a00b40a9804d03fa0f447ef400180020214041807500260c940228ebd0722159c11e40019d8200b40a980851c06003c75d804d03fa022c009938910a63af42ef83cd01ca09ac0d5875b0ea60002042c085001e3aec041914f020a081c70d41059a563b0c06e80371bba00b40fe84d9020a06446b8844924e61cdc3a588c100f23afc92c8da4820b0b1c0164085804600b4179818f2056386a007cebb005a0bcc042800f004604143108e02832b109c75b41058046386c01681531d82100c17981fd020a01fc0118e1b183e068c69587610f8a065475b81d31d7a495c7614195809a00f41e581aa820b008c70d80d70e1635c2007c0851d82100c75d802d1bba05240f68e1b020a380c0838ec30ab213644cb8c1f0d82003c69580e516323af421f8194847b185475f41ed805a0bcc11e81ed1c0508f60428ec102da004c85b86290df619e47ac423385e607660c5860a810b3aec026802d03fa0214695803703b2386c0118ddd029208cc75e8923079a1c4c10387331c06490411e4233805a076470d80231bba05240428d2b006e3aec2128eb7040e380c083823301aa08f66b8818b057908ce1e5804d03fa004c391874d246204cc75f84cd0c29081e01681ef80460bcc0f6c1850c1507660428d2b006e100c75d804d005a07f4043815301ba076475e84251d6e0f2c2db8e0322a61f3c6d241d981ba00dc75d804d079a07649a381bf8abe3b0a042c4031d7600b4215842f1d7a3adc0f68e1b02a603940df808483db3aec1c0802d004637740a481d9010a09cc0c18ec308be380a0eccebb037f11047614085809a0f4c01e81fd0e261eac3d480870116004c954934707463362016c1fd010e020c0458ea711ba086473b8e4b1d8a06fc0428e1b03b204f40168ebd047a3aec1038403046610bc75b81ef07020e6c3d3879f0ed21eac0f6923f048210fc7c4831284670adc75e80e51c9600ec73b804b00263b042ef81ab028e05540a68ddd1d7e369408484e110ea07bc9a985a70b7e3072103cebd027a086472580830116021c46e8e7703fa020c8a78e030466039401d804b0e261ccc920820684d71494760423d9d4e076409e82191c9600ec041808b010e237473b804b010a386c0168ebd01ca07f47ef814702aa05346ee8ebf24c63692016cea703b204f40428e1b0432392c01d80830116021c46e8e77009607f400981d31d6e07bc016885322f216ec201842d0c9a1794760905d0c7e3e246b880d7047a45f420e837f099a0e6c2fb87a11d7e1c7427381471bb908f67628ebb056e0e042ee8809073500b675381d903a6086404580830026021470d802d093e10b42d288ff1d8207bc761855914a500b621f821903de3adc09e8e4b0076020c045808711ba39dc0258ec503fa004c32688f9229e00b48928e031ae244dc39b879d0f5e1c8491f85e1028e055475d86c71bba126c75f413d9d8a004c1ed83d707a23af475b8ebb027a24241c183f883b33b0c75380851c3634ac06e82191c9600ec041808b010e237473b804b1d8a07f40ec8ebf047a0f5c1e88eb71d760e0c0098219010e022c29386d7255508f60fe8ea70106022c04388dd1cee012c10c8e4b0076021470d8d2b01ba3f7c70d8233828e05346ee81e5a2ae36920ecc15507ba15740d540ed89a63b0a042c0231bba020c045808711ba39dc1778f8280a30bac73b4023802601440ad80231b4a021475e80f9117241c470181871d86040402b8d71036202340fe80ed03b23b04062c615018a149a0ecc15b0046021475e80f9002622e4838818700ae35c40288ec31b4a)))) (q (q (q (ReplayFast.packedGroup 6 0x1334022813280af01040b6800f1d7e00040098ec1135214e429d89a1136621242d1851c80ab05b400080e501ba035c75e8d2b1ae2113c80e8530808b1d1c3ad8f98808300044d2402da32a44da007cec30aba004c4d480018026003c70d802d1ae201546ee80011d7e010469580dd00ae3af40228e03001a3b0c2ae84d300b6121c2128eb707aa034202dc0011d7e01546ee8ec309a6003c70d855d008234ac06e80131d760f3c0684045805a35c402b8ebd001e386c0208d2b01ba011480c80011d7e01546ee81470026041c16f8403090e3aec0eb923080af000475f83d9001e386c2b380411a56037402a8ddd00263b0c26980d0808b01546ee800f1c361d24022805710421bbc6d2935d1c05015e02a8ddd000203b475f40458e92011402a860a808b000475f80551bba00b46b8800f1c36064470184c91d850006022800f1c3600048b54051812605c2020c02d06e5000602280551bba00b46b88001003205940b58ea7057a36940168d71001e386c00981911c063b0c2ac8ec100a2121c201842b1a56037416f90190081014602a8ddd1d76136453282a5055a392c9228050808b01546ee802d1ae2000400980571d7a00640b2816b1b4a3a9c02d82e91d620bac73b826900be20840228eba80bf03bc24380cf08a6188c051405b9b4a00b46b880ef001e386c3a487470e7e1d6c02d80dd1a56025c0e9906d1c0645447d0886280b701546ee800f2616386a02bc00f1c3601546ee814701ca016c6d2805700aa377402d8da5001e386c072802d1ae2017c0c88eb105d23a9c0b58ec3028e004c26c8ebb03460f8c069405f9d8601546ee805b1b4a00e40078e1b01ca051c02480131c064c2c36092770ebe3aec26683e30a6a050c753405b9d8605bc0b2800f1c3601546ee81470026016c6958833183e1334205859b1d6d016e02a8ddd005a35c40078e1b000203a4312841507ce3aec75b84d9256e1184377405583ca3b0c0078e1b0026047402a80e501ba3af469581d300b63afc50c855d1471016e0078e1b0002057c118405580aa003c38d8e1a80ab003c70d814d023a00b46b88ec3031a380c009875d0ebe1cfc3ed915100aa3afc50c855d226a350476083b31d764a14201842f183e34aa02ac02d1ae20634701800f1c361cfc8a88ec303260004009815f00323af42af81a714b20e440058378805b003c0168e0300be01546ee818f06f10156761805f001e386c0168e0300aa003492c8da5029a035c000801301fe016c0b580790a4e034c36a81a31d8a157c75e85491d764b6475b83d70be608241018e4b1cee070c0ef8529057d01e61e483e307523aea02fc05f099a003c70d802d1c06015492c8da501ae3b0c03c85e71bb901e602a805f001613340168e03001e386c92c8da501ae004c0af84e727b63aec75b8449079615043b0871a80bf3b0c0098391005a380c02a800f1c36003492c8da50abe3af49748d2b00be10fc224854d1d76294486287e680bf02440a6830680b73aa40078e1b01ae0cfc75340559d86003c70d8ebf02aa004c2ae88370ebe1f6c02d83d900a9016e0078e1b1d7e05542ae88370ebe1f6c3ae90190eb61ccc0168e03001a14dc06b8013198e330c75e92e91a56024405680ab098e49cc30e821f0c6e20541ea8055824a13341c8402d801e386c0168ddd028e035c445402da2ae00b2020c75d0e3500b60078e1b1b4a035c38d8da50202025442d400f9d86008c6ee80010026003c75f8169005a35c402780eb0032062c20a808d1d7a3ac475d83e709b23adc95b87b30ea20ba44108ea71b4a0bbc8c6921d1cee00bc301810d241e1b1428e402d801e3afc0118ddd002600b426684d91d760f8c012402d817600b40078ebf00820fa41f383e30b21010600082b9005a008c05d819d1bba380c08380551d761124020874d020a0d9c75340418e721ec49399241115634ac75e81d31d6d00b609381831ae200b475e8273001e3afc0118ddd00020e3475d805507c60ae2016c1851d62003c75f81690046377400080f907d21a6c1778e76801f008c6ee84d302960004009800f1c06041c03d87490ea21d543ef81ad008e3af407c804106ce00b4758819d06da15547548ec1062a1dcc80e8d2a80833a9c00980231bba003c70180471d7a03e426981ad020e01ec3a687b109f600040208375031635c402d83e507c23adc75d84491155016e02d808c808f134c2ad81e68083008c6ee83630579003e0f78ea702ce4c14007402d89f60e4409283fb07920232007c1851d62060c6b880231bba134c27d80010026369407f80411d7a03e40d8808d0d360fec73b826d049e239a000c02d05e6000400780230c15003e000941b005900060238da5005a000475f8157001e380c0c2818f0322386c6ee8ec31ae2134c2ae80d700af40bc03c4047801e17ec70140018002003c1038e028003021c04580130a4e003c701802d1c3649646d280011bba03fc16381911ae2035c023800b067e3aa2023ce1b001e380c76180011bba00b4179809924b236940a980870116004c1c8855f1d7a4ba469580d31f3100060078e030002044402f400f801e00b4009804700ae386c0118ddd0292041c03f8391099a04cc3a887df01063afc0f381251d7a0f540ca408380ae386c0118ddd020e00b40a4801300fe0e4426681330e921cfc023816d010a) (ReplayFast.packedGroup 6 0x2804116864b00dd02ee05c84fb0176282c2f49319273102ee05380b994860166a3080588123057c04c4063936a016603189a7218a26b435a8059135e18b44d284a305c626cc34b86e3210a08b40f58091021616d42e583ad136221344d1409185220a544ce8f97133d018e83c822d00c641cc4d186c305c626cc02c89af0c1a1b8c8e890c50e0a267c18889ad0bfa088c35b81eb04a60bda031c6c3074e1c2202cc63b00b23f4c4d3405980c626a44d284a305c626cc34b86b900b218ec17189b30dc621348d98f7b012207744d1899f040226aca2789a107da18dc14a82231701018e266863b134a0b8c4d985530a7601648d9931f1ef602444cf8347008626ac2f78613066602f4031912d21f501668fc88be800f001c02c4037800e00da05ac00708b902ce003830280cf001c0334065800e0192055c0070ba902a600385168147001c15c409f800e0b0a04cc0071199025e00385948123001c48f408d800e46fa043c00712310216003890e8107001c47e4081800e23ca03fc00711d901f600388ea80f3001c40f4077800e23a203ac00711c100d6003803480e7001c0464071800e0332008c01100e2157c0398dd71bc60b9c6f8407380e63a441748e7e80e70bac1778ed280e301c438385c280e315946e6406f8c5a172c30091d90ca1017e1b392ca80a73a1c027c2eb1d95001e00388a105c622a2003c8a908b2001c3f78894800f001c44d85b1111e18b43738053009e017c43583530c9209b413a886704ee089414f821c80bf001c44d85b1111e172c02981eb1d41001e32685b1111e01c4029807700be221c7bd822d03d6001c43b91b30c8e21ec24e846d1d31001e2d8888f1ef608b40f5805f00e601c402983490fa63a544388355008643ec0dd800700c5017e02f887708fe1aec039807100ea01dc7bd90f9045a1f4c4ac405f914a218202dc6192392467202cc021120e16ca02bc2210672114418b40558a6214bc2fe867f0e09011631d8606808310bc07a4037817e144c2878667286615b47d54023872226a2009c109034a04fa007c3911025003616692448003003470d80230002010475440018666004c000800d1c3601146d288131a5601640758d710122003c75f816120e23af41ec8037004637740a589a9116a0b1402a82cd1d4e083c7624055801a386c009800100b203ac6b8816120e23af44098d2b004637744eb83c31c0501160068e1b002600040078ebf004637740228ea900aa26a445a8057054a0aac7538f8305de491473b4057823a267453282d10a0226c202ac0450002003470d801321c6008c6ee80f10b5e3a9c1ba82eb1cee02cc0f98353136901160068e1b004601061b683630c15003e0068e1b0002004c6fe83891b4a00040068e1b002637f40b48527001e002c896400f801a386c0118ddd02d200040098dfd0a4e06ec0788d2b01d635c48388ebd001e3a9c75488b50dea0bac32b8e770cb626ba007c0130002003470d8169004637740dd8dfd0b5e3e0c1b3836d01d63aa445a852705de0c140048e770ad61eea006c00d1d7a00040098044801b0104701800f1d7e0004006916f1bb9003602a800f1d7e010470192591b4a0fa40068d2b01ba000400981310e361d740699019010205ac95680ad1d4e182c6b8808f05d6032c1348e7680ab003c75f80411c0649646d2800d1a56037400083b900aa35c404f85051d863aec02b8ddd01fe13643bb405780020104701800f22de3afa02ac00d1a560104701800f1d7e00041dc809100aa377408891911d863aec224830680ab00346958403001e3afc0208e0324b2369406e80010772004c07f8055099a1dda02ac09107d2147c15d843f060d00360208e03001a0104701800100264ba475e8045837e26a2020c04500ae37740838049001e3afc0b5804100aa00041dc80131d8a04f402d8535099a04cc3a6807d1c960864312946b1ae1016e020800f1d7e3b141f483e701820f8c75e8eb71d76000400989a9232e26bc6b8831308e24904124873680af003c75f800100be01e2022c00f1d7e000402b8ddd21ee01e46d280450016439a02bcea700aa003c75f80010772012402b83c907ce3adc762803d2811015e02a8ea705d201040078ebf0026330c1c48da5008a0ccc8cb8d71016a1c6a022cea700aa0cec7544041801e3afc00080131a5601040b290f71bba0114753805700b6147a02bc00f1d7e0f241f48ebd04fe3b12022c001001e3afc02090f71bba041c69583b90026020c04583c907d20f8c0228ebd1d8a263c9288209040613347258e7700de1472020c0571a5601540b6800f1d7e00041dc807f1bba010404183e91d7a3e7434e4083801e3afc009805b0a6901067538da51a5600041dc8055006e01fc6ee804100ae3adc7ce927d0726490c02487410e420bd41a5407f9b4a015c0078ebf033e0004009815f00f2017c753807f0a3e002c1be407f80aa05b40078ebf07d20f8c75e8ec51d761a740ea872c80f3003c75f815f0026056429383e922d5017e0af86d70281015e695805702da003c75f819f0002004c1f3805f1bba057c9ed851f09c6002c1be88b502063dd4137405f801e3afc00083b9002601e428e84cd00bd01e60078ebf07ce015400083b90026016c30a85351d4e0bac73b8f9d24fa100c9e783a1094207da02fc0932289016e08380010772)) (q (ReplayFast.packedGroup 6 0x1d6c0c68753011d030e00180b5003102ee04e80a1003210fc77c84e70ada3bc42248d790c6a090a050c0630032000c21f8ef9014206346bc844508923bcc77883e1077e02d42b68f78814300642a980031c46455c6d7814d087e3814080809d002a068c912875b0ea602ec047cdaf1c0a040477b84c11dde05c40478093252a34c204ec003003210fc77c8ef30afa11040c240198032018c1c880190006388c77c855f0aba3bcc77a83e9006f057c28f40198006388c77c8019006e3bd42ae89a8806f006421f8ef909ce3bc422084491de635e41f480a0803310fc0018e231df204dc00c855f0ab215747798ef71dea0fa427181910a4e35e40c6850723ce040a00cc1370006388c8ab8daf029a00e421f8ef91472069c52c803709ce06447788d7908823bcc00a8019034607f43b084cf1df500de35f8daf1dea4f7c25d8ef7006e347c36c40379df23bc42778441094e4884779402da2ae36bc21f80031c463be427381911de235e4220818d1de6381436e801581c6037406b8ea91a6235e48928f89084210b412b4003820a005477a80031de63be42ad80ca8007000c00a8ef501f200dc0618e05019200b40c381391af2463404a8daf01360544080809c805b00dc01640c981863e6c00140c3806e03e445c403782fa15c40d98003800644a2016c15b20e1000e4a78e05002a3bd477c81871af20254906802d000600dc77980f9013636bc0808ef502a2025404ed2bd0241026e9ef840707ca109418e8497250a032201bc55b0721000e77a8e051af202540168571000500b67028daf02023bdc95e91348007154c7028daf02023bd40a88d791de60f6406d8445226e000c39b873b08061d043e38477024204249ef928508b5005600a81b521ce00dc00ac15b01fa027400a813920e1005604e83e9121a02dc70280fd09ce13340ad8ef90276061c0c48d791dd6064400a918d1b5d00566bc80f907d23bc4016800101b200541e88efa805b086c3508ecb05ce3a1a00ac0391af202540fe804d018600b439b80150e42053c765821b042a3bec04d876b1d0d027605b8e0501fa139c77884cd1df23bcc1e6844101d6061c6bc80db248210ec016817b0e6a3bbc1bf87e520324a9477b809d1a6212d49b640eb9df203f42738ef11de611041e6804d09c613a4266815b205243dc01881131b5e00e407583690002039c0b98eef11561ecc1b38ecb0282053c036417387ce4d442f5852681d73be47788ef30882477c55d80eb08b503f60ad813f01fa439a075c0eb127503f64a78e0502fe34c404980fd1df2061c0c481731af203540c141919df210fc22481858b0e3bc20c1c0cb019a15340fd417f822a03f4014894f1c0a3be42e48187031205cc6bc809502e21d6439c852f1f42032c0668ef30a9a036c89b417d816e3812033cef700ce032a0b7ce5903c63dba0b5c425279e3dd42a5415781ae05268cb8d78828f0ba477541439c463b2c0a980390e421d7c0af88691bd10506765820f1df5022e10a8e87011601e400090e306ce3bac123822d04da465c1ad823713a104f66d7906314c9014e10c821100a504d621f8443070a35e2098c29d05b101f610b807c825b0fa42b98024823b1af43628522813b10bc04e40f1a462118408e409d81e215bc943854b0012027428e41278bae147a08ec4d503fd0446072817e821b0fa48ad410b842601f2016c4490059032e52e8323135102e627b8062812f056497f8a5c8113518401380ca806b05f401a405580aa0224031822904bd022602a80a5021202240318a4314f614fc37183ed0c5e183c20187f51446211c53387b9101a105c32a89d104f208bc116938314de1af405c93bb0a96025a076c1b5017b00dc05a40b989420c1405e405f836a02d202ac0a500aa100c2a580b900c5015605280890806193402a8a4100be125407688b11e49017e08580a500aa017c53b405582120224201810d0a7e1fd442387b9105a0e3c3268f2500aa4fd4376802722a6370a086c10d021628fc02fc47f210e440c2fe857900be14b2086c0890806193424a810d162628e2086c53f1e49042e044860f02164214862822d04b228ea085c109014a042c044810d0cda4fd4862802727ca2922086d3f5149e009c9f2410b8a7e4fd4862935f149d02961718009014a097a084ca35021228c4044860f210a431411682591459042651a80b39652018a044c64d080606bc2348a350166009c0448062816711a420180b3080600dc0d740b3835e28d49a584650f0602cc0ad8faf030206241dd4105836a018a076c39514b500160728441000903a608382d481a7034c30d89d081a7290c25186e70aa62b5434685010d621ba442287cb0fee1314367811d05e6034c4fe833d0259034e373855315aa140434686e9108a1ac409a40cd819a292c52880d18c763cf403140cd851a0334527860d14a2009c50280d1045a43ec3c889f081a33dec52840cd85c62942065c1b5017215e2060c34d00c502fe34685010a9a1c62044c1b5011102f635186bd21661284821934521a20c2c35440bb8ada019a05cc1b528c2009c0334037806e01be1148062806f00dc862851104bd00de01b806f0a22016453c406f817201bc0538a0c80df02e405d80a70d2213ec08d8a1114161abc2e590b5137627fc36586110eda20e45048805101a42549bf823f102e) (ReplayFast.packedGroup 6 0x1c9748d311df2003477892d91dde4ba46988e2301ba0fa408685351df63b2c0028daf000637a402483d7041e050a006ce23000637a40028daf01fe13640f8898e800f3be477b812d1c4615640114005800a004c0018de9020e00140068ef3000e006409680031bd200c477a401980323bd4002800d1de6001c09640198e9200646bc8755006e465c6984037800637a408380508033000c6f48107000a003477980950032018406a80d91a623aa401b8eef084e44aa01bc00d1de6001477d8749000637a401b8e87007a3bc41f08079009d00f62d680f0806f00140068ef301f205840018de900921a8410983e11de20e0407887110b5606f40fa825d04aa17fc97c4019812a000c6f4814b0e9a1ce43a48107000a003477980f902c2012490f824100323aa477d922f1cb2085c03983e507c23bbc778803d070203c412587110b563a1c0de81f48033000c6f4814b001a3bcc0248efb07ba083491182cf1dde074c698400f841a3bea006c019000e0014006800f231a15bc087851d0012040a007c019001a185c297400d9dea0f640018de9009200340a5800f1a6246243a380191c0a041c018400f801a00140078ef5000637a40a580191c0a041c0208eef232e35e414b874d0063118c03d400d9df6083c0068eca805b156c77c400f801e3bd41ec8d3101c23bdc20684650ac20064702927d0e621f1c23a843f000637a4396874b020e001c9188ef121723bbc21e84b9142d003e23285610032001c002800f01ea46340878bd8800f001498280071dde00b477a83d5000637a40a584cd000a38140838ef900f61d343a887c50fbe00c42d4812509723bdc2b88ef3006e03d42018823029100de002802d1dea13340018de91c0a041c77c807b0ea21f7c0a580071dde0f5401881250b5212e477b85711de635743a490190e8e01246988093081646240708141015e0b341b88236806313340168ef5000637a470281071df201ec3a684f1000e3bbc1ea814b000a058402485530aaa156c77b8ef320e20f84051832503fa34c434782cf1d5235e403b80ce805b001c77784cd000a000c6f49305005a0f8c1f4850f1de23bcc77c92b708821e743f192a51dee4634897810f02060bc4887402d84c600140188ef7000e3bbc2668161000637a427281271df23bc42b983811de608e4220879d0fc64a92003c4cd000a000c6f4802d07ce4c14702810700623bdc00385530ae63bcc77c803709ca3bc422092a50fc61f943ce874b0f8a4a9c099837f00d24db42019256806f098c0164007800a00b41f38161000d00c60b0856f000d00b600280031bd23bd477c84f1070600c40169221260a3bcc0238e04805b00c40018ef5099a00146f48ef7006e00b469840378b121bfc51488128063000c2788383000a00c469880410da215d2018c0031dea13340028de9005b4c140ae8e0480334c140024013a60a3812006c209040639640068e86800b388c77c80050aa6157c2ae8ef31dea0fa41c44007824e098a002c0cb000a000c6f48e23002a001c266925924ee3812003ce23002a001477c8165000637a4711812924b2098c0188e05000e1b04778400787c604745b74005816a032a001c005000602d400380130045001600380050026000c711920d0f8236bc5858e04800f000c7118ef90aba3bd42af8ef307d2004c2a98036800b004c0018e231df200142af85590aba3bcc77b8ef502be0432002c0130032000c71180051dea057c0038f6d0c2a147c20983e707d23bc47778ef31df6013401e87c1027e0274702802f0566099c10682031af23aa41f78e86800f001477a80031c460054016805d07c6057c00980031c4648343e0813f0b0e00fc6d78e05006200a40898115023a119c0d485eb2336001c1709062805b000c7118015000a3bd40af801300323bc4026806d1de60f34906813f013a36bc01881a3207200e43ad8761080606ac3d587c526da11dc7778381005a0ec2036c0031c4600540028ef50ada02740028ef50026000c71181a30eb61d4c90687c1011d005607280151de5001600184fb016a000c711815509f6004c00c8ef9034e05649068daf27be12ec77b806d1de20f3c26883b30fae1f743d587c5076a0ebc1bf9221000a3bca036d0b91082347c905846680273be40018e2300263bd42ae80a101950016072800508ee00b62e68efa8027139c77884e309d2028426680031c463be405d809d005a157c2ac8ef31dee020c00983cb02d63bba009cefb07d201340af80031c4601b47658013015636bc000820d0f9d020e06e81571a6101b6107804d0032000c711806d10da1ecc75483b501f61a842d68e86805b028451c81a714b2145400c80031c46030c77989a9019238141338d7901de064c01680e31d52020c1bb40c9814226a40018e23031a35e406b802c8187133427380c31de102ee01c803b02de36ba050c0031c4602ec6d7814d014215f42738ef11de6154c26680c3879a00640018e231df2044481c875b08061eac95492791dde0dfc9b640bb8142000c2be84e904c5028600180b50006388c00a8553005b1334016809d82be000c7118153029a3b2c0098dae802b037406b80151a6235e423d9124805b00640018e231df2071c0d140198006388c77c843f22ae36bc0a680190aa6028404e80150186139c2b680bb1de200b422481a31af2))) (q (q (ReplayFast.packedGroup 6 0xe4401b8283000d00de01a8361051200541438009078e2a5414d81cb1f5a0d1200cc03706c200c40018015050e4d9c00c815f0b82018a01bc3610006005446580f308623d6200cc623051201dc00c83e726a6197201ac031051200540b28019086247cc92c85328063005436f402d80fe1b7a00ac28b00e2005401991f306ca0dac016822706520cb433d86810d0e045c36c8901006900b6182836b0019005618682890012000c0428099013e152c1d5400f85120a2c35f80a9001e01c495f801507c213ba00ac6bf05160a24054800f0db219ec1438071076e3dfc1b2836b12ee005c13081b7099a00240018033065200540ed8f64802b1b1c14085c71dca38847738e551d063ba40aa80e50076082402592b4801f0a2414580a90dbd003600480128007000c0b0915306de041407b800302c206ec095800d005a003a006c021005a03dc082800302c206ec1b7837106d228a4094915707fa04c400a854b042e1a841cf800c805b000c0b0836f06e20da47ba8d5d0252003414e8300804b3f14006401981321b7a00ac5970851000e1b48371002a00642cb80b706de000c040832a80070dc41b7801505b60074001401986de000c1b48a9500320ca41b8801505b60076052824c80330dc41b78063002a0b6c54a836903960fbc7dc81cb0546007408b819c802b0dbc0018063035a005407b837106d23b5c155802d042600640c08df31e1a299426984d91e1210547804019805a006400a836f00060dc41b48ed70556018c7038025006e067412d8030806f084c1b883691ff20b8c0e4824c804b0dc41b48ed706de000c155814f030e0092018c2c913f900b600a836f00060dc41b48ed70556053c0318429016e061c70380259afa02541f54019802a0dbc001837106d23b5c155806301ee0cf41138019085202dc11a8e2f1a6e26e200cc36f06d22a547dc4015802a00641b882e71b55005600a8d9e8047097c00481da802b0da46da836f06e20b6c9228014803b044c091401586de000c00a80b71b220c541b88dab06d22a5419682d71b320aa44f4401986d236d200ac3691b6a363c1b8801c800f162c003400f849a003a009c24d0009003e1b78004801b06e4094802f260e04c2003ce8f0b1637bc1758ed0800b003400180831c45000e006800f1af2035469880db1de601ac0038ef5000637a40028daf01fe051477c846300f61d443ef8013064a3bda009c555025d003e8cb800d1a62037c75480031bd20dc47658369028d00360038ef5001a003c0168ef2801f003c0068553000e3bd40018de9000a36bc77c84630aba15547118ef701f2026c8ae400f800e3bd40068ef90ab63bcc077855d1c46000c2318de9000a36bc07f81450072012403d87490e9a1cfc0098723001e4f7c090400f87ca003a009c0071dea000c6f480051b5e03fc0a285030241003e0fe814102ce01ca006c0071dea000c6f480051b5e03fc0a2803919a6333c0078013097e12c40068ef1079e00543a087db25e6047c2858291106220d417c820920a500560028daf000637a40a2875f0f8600540d18e22802b001c77a80051b5e003c00984bb1dee005477985710195005600c80151c0900660038ef5001a3bc41e78005000637a46d780ff1df21104074847707ee172c77d401588ca001c77a800d1de20f3c09a847508ee015422d858510fd00360038ef5000a36bc007801309763bdc9ef80031bd24a142018425085e3bcc69883d9002a0064702800d0e5a1f0c95684751af210fc1c2400d800e3bd40018de9000a36bc0a280390fb64bcc006850a803303fc93e900f00f50056002800700263bd46d784bb00cd004e0018de9000a45746d7400f800e000c231400d85f23b2c1b8800e800f000c6f480051b5e03fc0a28cd3199e001c2a9800d1c460054009922503461d6c3ae87470e7e208440784a30d3e0a4417a91e30efe0ad41048efa801f003c0004013800e003471180150aa6000c6f480051b5e03fc0a280390092068c0d5875b00261d1c77988210ada133477c8ef709b24bac7788eef250a11ec85c400d820a001e00380031bd200146d7800d07c63bc400c882109b23be200ccefb1de6000c6f480051b5e051401c874d0e8e1d6c00c84cf018e08347658ea906e21c6c711401981c2036c0a48d30801b001c77980031bd200146d780ff028a00340b480250a4e133436381330e9e1d343c780231d9600641758e870216000410582fe8047000c6f480051b5e051401c804900f2000477d80e707b609ea00cc0031bd200146d7814500720124765906300fa0004073820b0e46004e1ed8efa801b001c7798e230196157c77c4007801a0fa400380131c4605a407c80c500e5004e00380831c0a000c6f4800d064a34c404980051b5e051405884cd1eda14747ce80ad0806152c8f3885c801b3bdc0068e230196156477c400d801a0fa40b48ef70a4e3d4c3f5400d82d20fa40038e05000637a40028daf028a149c0068eeb031635e4a3584cd025900361f480f900e2000c6f482e91d95001e00384cd001a0fa407c816900e6000c6f4800500a6022c09e400d800e13340028daf000637a4711915d001a004c69892e9084e3bdc2608eee8027000c6f4800504ca36ba006c007099a000c6f480051b5e03fc0a281330e8e1d6c71183e9001a1c7c698400da5d23d444294007825a) (ReplayFast.packedGroup 5 0x284c01b800b13fe015405f8a0d23820332005ca011426154c08d83f50016153403180cd007a0e741228013001a0112009ca13006e2834a3384b71415002e00580cd0a021b1c26e400b87ea00dc3468a130aa6046c361839d1f56424400982450a6e280c6a08569141a18ec3118045228e002c006c1cd003d000600080cb003a0034010804d048a28041ce804b019900060268a13002a00041a9822d04f226ea026c33906410076152801c80970d5c50140438d92018a015c64d07fd00a61ab8a3e800300040218015a106477c03187090fde3fe4930804b036a02d400a856d0fce08b453481eb145e0bec0158e9f1d2e110474c4015816a15ec0148015033100a60e092e3032e00a497e404b8112018a024c31b00c500660138697003200ce14a8a430946009c34b8781009200cc9df858114de299c9a286a303a21b6c17988bb12ae0032024c0270d7a29bc14a93be808f009c0698a78800f0294003400f814a003a020c0a5155500fe0528438807b02943f6403b814a2b5201cc0a514ed00de0528a10806b0294536402f814a28ca016c0a514e5009e0528a7a804b02942a5401f9e7e13dc3bc808680332114459401582be066a009c02f0052046403a401181da018a005c627064e14ac2fc400982f2018a002c01701da0024a17800928c229eca30800502da00341148a1314ea183419b822113a10016252800b0009003e9e48a7a801b27f4031800d0d9227b2006c05901a227e4013800d00be032a006c35b045a01644f8854d0d72519c4fb83ad165e201c3ea8f6b13dd002e00586bf09e6060405a818f026e000c1bd830b0016002404b81cf04e2027c2a54005801200140bc80170499001e1a2801280070a4c1438009002a000c037800706ba0d14012400780de000c00483450019000e001800705160a2400a802d10b1000e0108007002a188c01a80030cb2109420f86db1f8a17e434081c505b9000e1448015006a0cf400c800f00060a2c0168287003e07e436f90e701960d740084035802a003c1458289005a00dc01a929f0dbd00de2cd86de806b188c14583f5086e058c97640198032001c007800305160a2400a802d0012152c00f833304560a1c13b822d14de21bc50940338dca1152018c53f00b500961ba800306ed0066007801505160a24016800d08961b7c0b2859b0049003600a800306ee0d340064007800e0a2c1448031002a00b4007801902ca166c012912e8033001c001801506ee030400a800708960032003c031002a003c144800906c200d400380910f82057c03b813f07ce00cc01781131f8a0784198400780320d841458289002a00b4007800900c6)) (q (ReplayFast.packedGroup 4 0x8b40038005068e14dc1de816d04460a3c18f8799109602cc01540138026018a001c01900c5000600686bf0006000200cc4b30001005e30f8001947a000453a806306aa440c53880a70636477c5d64001800229d200ac063045206d405e800c802708a4006400180920002007c1791fa1003600080cc80170004066820514f200841848005052a0004066820514f243f4013801b13a200ec02b4001801a003c000804100162742007c00104bd0036000800f001a0004013400d802a004c00080050672003414240158002009c34b80011485004e00089d0801f011c065400b80020014110802700c606d40328a430066006400787950ffe0fd49d4400180c62ca41aa84b30d92133400a80cb000229c427c8a2e8003002c00a80cb0d9200040148a308003002c306801501963fe4364868d0d62140400086eb108a1fdc36585cb145a0d5c51d400b8d9200bc1aa80151ff200d42598b29005a0eb431980cb0a9a00e428083408007002c00180cd002e001a001d2ff0006299c0028013008241aa009d2ff0019000e97f8003000a1a8ca1b8c27045a1b6c4ab8a6f05e6008c128400d80662112005d2ff004d00165098063000a032c1aa8014800b284c02180630016283c5008037001a28345018357000a0332006c00b141e2cb4509400b9402) (q (ReplayFast.packedGroup 2 0x1e00a80cb000e011c5284007800e005401283f50172097a003c005001200447a880cb146a290c0058a2700620e5c0318a6727da3e6c0bb81751ef2005c046800680174ffc004c00d00c60d3400740058026001402c8026800b0014004800b000d002600884a5001200fa002c60d20f201248ef93f52696) (ReplayFast.packedGroup 0 0x600040134003800a000a000c0050006001c002806f0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29496 : (runProg 6 (evenMask 217) (s29496,get4 s29496 0) p29496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h63 h64 h78 h86 h91 h96 h106 h109 h111 h116 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s29496 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3786,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z978 4),(R (R Z4815 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z5782 u63 63) u106 106),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2747 117),(R (R Z7319 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z168 68),(R (R Z4016 u14 14) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1208 u32 32),(R (R Z4909 u15 15) u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2064,Z6218,Z2064,Z2064⟩,⟨(R u121 Z2938 121),(R (R Z7587 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4290,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1431 96),(R (R Z5087 u63 63) u86 86),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2248,Z6719,Z2248,Z2248⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7781 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z732,(R Z4707 u63 63),Z732,Z732⟩,⟨(R u1 Z1663 1),Z5399,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7020 u116 116),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R (R Z4845 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,(R Z5842 u63 63),Z1954,Z1954⟩,⟨(R u117 Z2781 117),Z7444,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4044 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1280 121),(R Z4977 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,Z6354,Z2083,Z2083⟩,⟨(R u121 Z2973 121),(R (R (R Z7632 u64 64) u116 116) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4410,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1476,(R (R Z5189 u63 63) u86 86),Z1476,Z1476⟩,⟨(R Z2291 u106 106),Z6808,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3353,(R (R (R Z7832 u64 64) u116 116) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z4739 u14 14) u15 15) u78 78),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1760 u106 106),Z5535,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2607 u116 116),Z7112,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3874,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1129,Z1129⟩,⟨Z1982,(R Z5868 u63 63),Z1982,Z1982⟩,⟨(R u117 Z2843 117),(R (R Z7500 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4122 u86 86),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1317,(R (R Z5017 u15 15) u106 106),Z1317,Z1317⟩,⟨Z2154,Z6474,Z2154,Z2154⟩,⟨(R u121 Z3036 121),(R (R Z7684 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4551 u63 63),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1533,Z5251,Z1533,Z1533⟩,⟨(R (R Z2370 u14 14) u45 45),(R (R Z6877 u64 64) u128 128),(R (R Z2370 u14 14) u45 45),(R (R Z2370 u14 14) u45 45)⟩,Z3415⟩,⟨⟨(R u1 Z819 1),(R (R (R (R Z4758 u14 14) u78 78) u86 86) u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1814,(R Z5653 u106 106),Z1814,Z1814⟩,⟨(R Z2663 u116 116),(R (R Z7166 u64 64) u128 128),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R (R Z3976 u14 14) u15 15) u78 78),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1165,(R (R Z4890 u14 14) u78 78),Z1165,Z1165⟩,⟨(R Z2028 u111 111),Z6042,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2908 u116 116),(R (R Z7538 u64 64) u128 128),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u4 Z347 4),Z4198,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1340,(R (R Z5046 u15 15) u63 63),Z1340,Z1340⟩,⟨Z2213,Z6654,Z2213,Z2213⟩,⟨(R (R Z3104 u116 116) u128 128),(R (R (R Z7731 u64 64) u111 111) u128 128),(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4611,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1634 96),(R Z5302 u63 63),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2465,Z6962,Z2465,Z2465⟩,Z3472⟩,⟨⟨(R Z913 u86 86),(R (R Z4780 u14 14) u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1851 68),(R Z5701 u63 63),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2692,Z7244,Z2692,Z2692⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z986 4),(R (R Z4820 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1935,Z5798,Z1935,Z1935⟩,⟨Z2753,(R (R Z7382 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4025 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1226 96),(R (R (R Z4920 u15 15) u63 63) u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2068,Z6298,Z2068,Z2068⟩,⟨(R (R u121 Z2945 121) u125 125),Z7597,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4303,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1436,(R Z5106 u86 86),Z1436,Z1436⟩,⟨Z2264,Z6734,Z2264,Z2264⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R Z7790 u64 64) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z737,Z4721,Z737,Z737⟩,⟨(R u65 Z1698 65),Z5408,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7033 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3839,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1964,(R Z5852 u63 63),Z1964,Z1964⟩,⟨(R u117 Z2787 117),Z7461,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z228,(R (R (R Z4048 u14 14) u63 63) u78 78),Z228,Z228⟩,⟨Z1299,(R Z4993 u15 15),Z1299,Z1299⟩,⟨(R u121 Z2125 121),(R (R Z6398 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2979 121),(R (R Z7651 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4420 u63 63),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1495 u125 125),Z5196,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u109 Z2328 109),Z6825,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3372,(R (R (R Z7842 u64 64) u116 116) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z4744 u14 14) u15 15) u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1764 u106 106),(R Z5544 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2611,Z7122,Z2611,Z2611⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3878,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1135,(R (R Z4871 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1995,Z5962,Z1995,Z1995⟩,⟨(R u117 Z2847 117),(R Z7510 u116 116),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z327,(R Z4134 u86 86),Z327,Z327⟩,⟨Z1326,(R Z5022 u15 15),Z1326,Z1326⟩,⟨Z2161,Z6498,Z2161,Z2161⟩,⟨Z3072,Z7692,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z554 4),(R Z4567 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u27 Z1564 27),(R Z5258 u106 106),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2388,(R (R Z6900 u64 64) u128 128),Z2388,Z2388⟩,Z3424⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4763 u14 14) u78 78) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z5660,Z1818,Z1818⟩,⟨Z2669,Z7189,Z2669,Z2669⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z3982 u14 14) u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1172,(R (R Z4894 u14 14) u78 78),Z1172,Z1172⟩,⟨Z2033,Z6082,Z2033,Z2033⟩,⟨(R u57 Z2917 57),(R (R Z7551 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4230,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u27 Z1347 27),(R Z5051 u15 15),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2225,(R (R Z6670 u64 64) u128 128),Z2225,Z2225⟩,⟨(R Z3179 u64 64),(R Z7739 u116 116),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4663,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1640 96),(R Z5309 u63 63),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2475 u64 64),Z6972,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3505⟩,⟨⟨Z917,(R (R Z4785 u14 14) u78 78),Z917,Z917⟩,⟨(R u68 Z1862 68),(R Z5712 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2725 53),(R (R Z7256 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z999 68),(R (R Z4824 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1942,(R Z5806 u63 63),Z1942,Z1942⟩,⟨(R u53 Z2757 53),(R (R Z7410 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4033 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z4934 u15 15),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2073,Z6326,Z2073,Z2073⟩,⟨(R u57 Z2949 57),(R Z7602 u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4312 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R (R Z5137 u63 63) u86 86),Z1447,Z1447⟩,⟨Z2274,(R (R Z6763 u64 64) u128 128),Z2274,Z2274⟩,⟨Z3319,(R Z7801 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z745,(R Z4728 u63 63),Z745,Z745⟩,⟨Z1720,(R Z5414 u63 63),Z1720,Z1720⟩,⟨Z2560,(R (R Z7067 u64 64) u128 128),Z2560,Z2560⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1081,(R (R Z4856 u14 14) u78 78),Z1081,Z1081⟩,⟨Z1970,(R Z5859 u63 63),Z1970,Z1970⟩,⟨(R u53 Z2810 53),(R (R Z7473 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4066 u15 15),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1307,(R (R Z5001 u15 15) u63 63),Z1307,Z1307⟩,⟨Z2140,Z6430,Z2140,Z2140⟩,⟨(R u57 Z3002 57),(R (R Z7659 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z493,(R Z4512 u63 63),Z493,Z493⟩,⟨(R Z1499 u125 125),Z5223,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R Z6847 u64 64) u128 128),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3380,(R (R (R Z7851 u64 64) u116 116) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R u96 Z792 96),(R (R (R Z4748 u14 14) u15 15) u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1788,(R Z5558 u63 63),Z1788,Z1788⟩,⟨Z2635,Z7137,Z2635,Z2635⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3906,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1151,(R (R (R Z4875 u14 14) u63 63) u78 78),Z1151,Z1151⟩,⟨Z2009,Z5990,Z2009,Z2009⟩,⟨(R Z2880 u64 64),(R Z7520 u116 116),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z332,(R Z4174 u86 86),Z332,Z332⟩,⟨Z1330,(R Z5037 u15 15),Z1330,Z1330⟩,⟨Z2194,(R (R Z6566 u64 64) u128 128),Z2194,Z2194⟩,⟨Z3076,Z7701,Z3076,Z3076⟩⟩,⟨⟨(R u4 Z561 4),(R Z4581 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1587 96),(R Z5271 u106 106),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R (R Z2426 u15 15) u63 63),Z6934,(R (R Z2426 u15 15) u63 63),(R (R Z2426 u15 15) u63 63)⟩,Z3430⟩,⟨⟨Z864,(R (R (R (R Z4767 u14 14) u63 63) u78 78) u86 86),Z864,Z864⟩,⟨(R u4 Z1828 4),(R Z5665 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2677,Z7205,Z2677,Z2677⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z3988 u14 14) u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1179,(R (R Z4898 u14 14) u78 78),Z1179,Z1179⟩,⟨Z2044,(R (R Z6165 u64 64) u128 128),Z2044,Z2044⟩,⟨(R u57 Z2928 57),(R (R (R Z7566 u64 64) u116 116) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4245,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u27 Z1363 27),(R (R Z5055 u15 15) u63 63),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2237 u111 111),(R Z6682 u116 116),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3183,(R (R Z7753 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),Z4683,(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨(R u96 Z1649 96),Z5357,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2495,(R (R Z6981 u64 64) u128 128),Z2495,Z2495⟩,Z3531⟩,⟨⟨Z956,(R (R Z4790 u14 14) u78 78),Z956,Z956⟩,⟨(R u117 Z1900 117),(R Z5752 u63 63),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2736 53),(R Z7262 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R (R Z4840 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1949,(R Z5813 u63 63),Z1949,Z1949⟩,⟨(R u53 Z2761 53),Z7428,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4038 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1268 121),(R (R Z4951 u15 15) u63 63),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2079,(R Z6342 u116 116),Z2079,Z2079⟩,⟨(R u57 Z2953 57),(R (R Z7622 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4398,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1470,(R (R Z5177 u63 63) u86 86),Z1470,Z1470⟩,⟨Z2285,(R (R Z6792 u64 64) u128 128),Z2285,Z2285⟩,⟨Z3337,(R (R Z7814 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R Z755 u111 111),(R (R (R (R Z4733 u14 14) u15 15) u78 78) u86 86),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1734,Z5523,Z1734,Z1734⟩,⟨Z2584,(R (R Z7094 u64 64) u128 128),Z2584,Z2584⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3862,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1093,(R (R (R Z4861 u14 14) u78 78) u106 106),Z1093,Z1093⟩,⟨Z1974,Z5864,Z1974,Z1974⟩,⟨(R u117 Z2833 117),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4106 u15 15),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1312,(R Z5010 u15 15),Z1312,Z1312⟩,⟨Z2147,Z6466,Z2147,Z2147⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7671 u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z532,Z4538,Z532,Z532⟩,⟨Z1509,Z5233,Z1509,Z1509⟩,⟨Z2359,(R (R Z6862 u64 64) u128 128),Z2359,Z2359⟩,Z3386⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4752 u14 14) u78 78) u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1802,(R Z5576 u63 63),Z1802,Z1802⟩,⟨Z2659,(R (R Z7151 u64 64) u128 128),Z2659,Z2659⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3966,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1160,(R (R Z4886 u14 14) u78 78),Z1160,Z1160⟩,⟨(R Z2024 u111 111),(R Z6018 u111 111),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2895,(R (R Z7530 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4186 u63 63) u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1336,(R (R Z5041 u15 15) u63 63),Z1336,Z1336⟩,⟨Z2207,(R (R Z6625 u64 64) u128 128),Z2207,Z2207⟩,⟨(R (R Z3099 u116 116) u128 128),(R (R Z7711 u64 64) u128 128),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4595,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1595,(R Z5284 u63 63),Z1595,Z1595⟩,⟨Z2458,Z6953,Z2458,Z2458⟩,Z3446⟩,⟨⟨Z888,(R (R (R Z4774 u14 14) u78 78) u106 106),Z888,Z888⟩,⟨(R u4 Z1836 4),Z5678,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2683,(R (R Z7226 u64 64) u128 128),Z2683,Z2683⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4001 u14 14) u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1186,(R (R (R Z4902 u14 14) u63 63) u78 78),Z1186,Z1186⟩,⟨Z2056,Z6190,Z2056,Z2056⟩,⟨(R u121 Z2933 121),Z7579,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4258,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u27 Z1403 27),(R (R Z5063 u86 86) u106 106),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2241 u111 111),(R (R Z6698 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3204,(R (R (R Z7767 u64 64) u111 111) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u109 Z641 109),(R Z4692 u63 63),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5385,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z7000 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3539⟩,⟨⟨(R Z968 u91 91),(R (R Z4795 u14 14) u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1909 117),(R (R Z5773 u63 63) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2741 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z980 4),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1924,(R Z5783 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2748 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4022 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1213 96),(R (R Z4914 u15 15) u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2065,(R Z6222 u111 111),Z2065,Z2065⟩,⟨(R u121 Z2942 121),Z7588,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4291,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 Z1432 96),(R Z5103 u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2253,Z6725,Z2253,Z2253⟩,⟨(R Z3209 u125 125),(R (R Z7786 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z733,(R Z4708 u63 63),Z733,Z733⟩,⟨(R u65 Z1689 65),Z5403,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7021 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),(R (R Z4846 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1955,Z5843,Z1955,Z1955⟩,⟨(R u117 Z2782 117),(R (R Z7452 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4045 u14 14) u63 63) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1282 u91 91),(R (R Z4978 u15 15) u63 63),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2086 57),Z6362,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2974 121),Z7637,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z464,Z4414,Z464,Z464⟩,⟨Z1479,(R (R Z5191 u63 63) u86 86),Z1479,Z1479⟩,⟨(R Z2292 u106 106),Z6809,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3355,(R (R Z7836 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R (R Z4740 u14 14) u15 15) u78 78),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1761,Z5538,Z1761,Z1761⟩,⟨(R Z2608 u116 116),Z7114,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3875,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1130,(R (R (R (R Z4867 u14 14) u63 63) u78 78) u106 106),Z1130,Z1130⟩,⟨Z1984,(R Z5871 u63 63),Z1984,Z1984⟩,⟨(R u117 Z2844 117),Z7501,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4125 u86 86),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1319,(R (R Z5018 u15 15) u106 106),Z1319,Z1319⟩,⟨Z2157,(R (R Z6489 u64 64) u128 128),Z2157,Z2157⟩,⟨(R u121 Z3037 121),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z546,(R Z4553 u106 106),Z546,Z546⟩,⟨(R u96 Z1539 96),Z5253,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u109 Z2376 109),(R (R Z6880 u64 64) u128 128),(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3417⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4759 u14 14) u78 78) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,Z5657,Z1815,Z1815⟩,⟨Z2665,(R (R Z7169 u64 64) u128 128),Z2665,Z2665⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R (R Z3977 u14 14) u78 78) u86 86),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1166,(R (R Z4891 u14 14) u78 78),Z1166,Z1166⟩,⟨(R Z2029 u111 111),Z6054,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2909 u128 128),Z7540,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4213 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u27 Z1343 27),(R Z5048 u15 15),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2219,(R Z6662 u111 111),Z2219,Z2219⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7732 u64 64) u116 116) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4613,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1635 96),Z5303,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2467,Z6965,Z2467,Z2467⟩,Z3475⟩,⟨⟨Z914,(R (R Z4781 u14 14) u78 78),Z914,Z914⟩,⟨(R u68 Z1853 68),(R Z5704 u63 63),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),(R Z7245 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3795,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z987 4),(R (R Z4821 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1937,(R Z5801 u63 63),Z1937,Z1937⟩,⟨(R u53 Z2754 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4026 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1228 96),(R Z4925 u15 15),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2070,Z6302,Z2070,Z2070⟩,⟨Z2946,Z7599,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z418 65),Z4305,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1438 96),(R Z5113 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2267,Z6740,Z2267,Z2267⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z7793 u64 64) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z739,Z4722,Z739,Z739⟩,⟨(R u65 Z1700 65),Z5410,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3840,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1070 u86 86),(R (R Z4852 u14 14) u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1965,Z5855,Z1965,Z1965⟩,⟨Z2806,(R Z7466 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4050 u15 15) u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1300,(R Z4997 u15 15),Z1300,Z1300⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6403,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2981 121),Z7652,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4494,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1496 u125 125),Z5199,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u109 Z2330 109),(R (R Z6828 u64 64) u128 128),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3373,(R (R Z7845 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z4745 u14 14) u15 15) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1765,(R (R Z5550 u63 63) u106 106),Z1765,Z1765⟩,⟨Z2613,(R (R Z7127 u64 64) u128 128),Z2613,Z2613⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3879,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1137,(R (R Z4872 u14 14) u78 78),Z1137,Z1137⟩,⟨Z2000,Z5966,Z2000,Z2000⟩,⟨(R u117 Z2848 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z328,(R Z4165 u86 86),Z328,Z328⟩,⟨Z1327,(R Z5023 u15 15),Z1327,Z1327⟩,⟨Z2162,(R (R Z6529 u64 64) u128 128),Z2162,Z2162⟩,⟨(R Z3073 u64 64),(R (R Z7696 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4570 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1581 96),Z5263,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6910,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3425⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4764 u14 14) u78 78) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),Z5661,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2671,Z7191,Z2671,Z2671⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z3984 u14 14) u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1175,(R (R Z4895 u14 14) u78 78),Z1175,Z1175⟩,⟨Z2035,(R (R Z6098 u64 64) u128 128),Z2035,Z2035⟩,⟨(R u57 Z2921 57),(R (R Z7556 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4234,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u27 Z1349 27),(R Z5052 u15 15),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2230,Z6673,Z2230,Z2230⟩,⟨(R Z3180 u64 64),(R (R Z7740 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4674,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1643 96),(R Z5312 u63 63),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2480 u64 64),Z6976,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3506⟩,⟨⟨(R u27 Z935 27),(R (R Z4787 u14 14) u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1871,(R Z5737 u63 63),Z1871,Z1871⟩,⟨(R u53 Z2728 53),Z7257,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1002 68),(R (R (R Z4825 u14 14) u63 63) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1945,Z5809,Z1945,Z1945⟩,⟨(R u53 Z2758 53),Z7412,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4034 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1242 57),(R Z4940 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2076,Z6330,Z2076,Z2076⟩,⟨(R u57 Z2950 57),(R Z7603 u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4378,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1449,(R (R Z5150 u86 86) u106 106),Z1449,Z1449⟩,⟨Z2275,Z6767,Z2275,Z2275⟩,⟨Z3323,(R (R Z7802 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z748,(R Z4729 u63 63),Z748,Z748⟩,⟨Z1723,(R Z5417 u63 63),Z1723,Z1723⟩,⟨Z2576,Z7073,Z2576,Z2576⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1087,(R (R Z4857 u14 14) u78 78),Z1087,Z1087⟩,⟨Z1971,Z5860,Z1971,Z1971⟩,⟨(R u53 Z2818 53),(R (R Z7478 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4074 u15 15),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1308,(R (R Z5002 u15 15) u106 106),Z1308,Z1308⟩,⟨Z2141,(R (R Z6446 u64 64) u128 128),Z2141,Z2141⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7660,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4513 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1500,(R Z5225 u106 106),Z1500,Z1500⟩,⟨(R (R u109 Z2346 109) u125 125),Z6848,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3382,(R (R (R (R Z7852 u64 64) u111 111) u116 116) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z793,(R (R (R Z4749 u14 14) u15 15) u78 78),Z793,Z793⟩,⟨Z1789,Z5568,Z1789,Z1789⟩,⟨Z2637,(R Z7143 u116 116),Z2637,Z2637⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3935 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1155,(R (R Z4883 u14 14) u78 78),Z1155,Z1155⟩,⟨Z2010,Z5994,Z2010,Z2010⟩,⟨(R Z2881 u64 64),(R (R Z7521 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z334,(R Z4178 u86 86),Z334,Z334⟩,⟨Z1331,(R Z5038 u15 15),Z1331,Z1331⟩,⟨Z2196,(R (R Z6567 u64 64) u128 128),Z2196,Z2196⟩,⟨(R Z3078 u64 64),(R Z7702 u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4582 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1588 96),Z5278,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2454,Z6940,Z2454,Z2454⟩,Z3441⟩,⟨⟨Z879,(R (R Z4768 u14 14) u78 78),Z879,Z879⟩,⟨(R u4 Z1831 4),(R Z5667 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2679,Z7221,Z2679,Z2679⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z3993 u14 14) u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1180,(R (R Z4899 u14 14) u78 78),Z1180,Z1180⟩,⟨Z2046,(R (R Z6166 u64 64) u128 128),Z2046,Z2046⟩,⟨(R u57 Z2929 57),Z7568,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4246,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1394,(R (R Z5056 u15 15) u63 63),Z1394,Z1394⟩,⟨(R Z2238 u111 111),(R (R Z6685 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3184 u64 64),(R (R Z7758 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z637,Z4685,Z637,Z637⟩,⟨(R u96 Z1653 96),Z5358,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2498,(R Z6990 u116 116),Z2498,Z2498⟩,Z3534⟩,⟨⟨(R Z964 u91 91),(R (R Z4792 u14 14) u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1903 117),(R Z5755 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2737 117),(R (R Z7264 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R (R Z4842 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1950,(R Z5816 u63 63),Z1950,Z1950⟩,⟨(R u53 Z2762 53),(R (R Z7433 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4040 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1270 121),(R Z4967 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2080,(R (R Z6345 u64 64) u128 128),Z2080,Z2080⟩,⟨(R u57 Z2954 57),Z7623,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z436,Z4399,Z436,Z436⟩,⟨Z1471,(R (R Z5182 u63 63) u86 86),Z1471,Z1471⟩,⟨Z2287,Z6797,Z2287,Z2287⟩,⟨Z3341,(R (R (R Z7817 u64 64) u116 116) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R Z756 u111 111),(R (R (R Z4734 u14 14) u15 15) u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1735,Z5525,Z1735,Z1735⟩,⟨Z2585,Z7098,Z2585,Z2585⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3866,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1098,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1098,Z1098⟩,⟨Z1975,(R Z5865 u63 63),Z1975,Z1975⟩,⟨(R u117 Z2834 117),(R (R (R Z7488 u64 64) u116 116) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z281,(R Z4114 u15 15),Z281,Z281⟩,⟨Z1313,(R (R Z5011 u15 15) u63 63),Z1313,Z1313⟩,⟨Z2149,Z6469,Z2149,Z2149⟩,⟨(R u121 Z3026 121),(R (R Z7672 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4540,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1518,Z5247,Z1518,Z1518⟩,⟨Z2360,(R Z6867 u116 116),Z2360,Z2360⟩,Z3390⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4754 u14 14) u78 78) u86 86),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1805,Z5582,Z1805,Z1805⟩,⟨(R Z2660 u116 116),(R Z7156 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z3973 u14 14) u15 15) u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1161,(R (R Z4887 u14 14) u78 78),Z1161,Z1161⟩,⟨(R Z2025 u111 111),(R Z6022 u116 116),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2901,Z7531,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4188 u63 63) u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1337,(R Z5042 u15 15),Z1337,Z1337⟩,⟨Z2208,(R (R Z6626 u64 64) u128 128),Z2208,Z2208⟩,⟨(R (R Z3100 u116 116) u128 128),(R (R Z7722 u64 64) u128 128),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4599,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1599,Z5293,Z1599,Z1599⟩,⟨Z2459,(R Z6957 u116 116),Z2459,Z2459⟩,Z3469⟩,⟨⟨Z899,(R (R Z4775 u14 14) u78 78),Z899,Z899⟩,⟨(R u4 Z1837 4),(R Z5679 u63 63),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2684,Z7234,Z2684,Z2684⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4008 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1189,(R (R (R Z4903 u14 14) u63 63) u78 78),Z1189,Z1189⟩,⟨Z2058,Z6206,Z2058,Z2058⟩,⟨(R u121 Z2934 121),Z7582,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4269,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u27 Z1404 27),(R Z5069 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2242,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2242,Z2242⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R (R Z7768 u64 64) u116 116) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u109 Z644 109),Z4694,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5386,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z7007 u116 116),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3540⟩,⟨⟨(R Z969 u91 91),(R (R Z4797 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5774 u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2742 117),(R (R Z7289 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z982 4),(R (R Z4817 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1928,(R (R Z5785 u63 63) u106 106),Z1928,Z1928⟩,⟨(R u117 Z2751 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4023 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1216 96),(R (R Z4918 u15 15) u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2066,(R (R Z6230 u64 64) u128 128),Z2066,Z2066⟩,⟨(R u121 Z2943 121),Z7589,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4294,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u96 Z1433 96),(R Z5104 u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2254,(R (R Z6730 u64 64) u128 128),Z2254,Z2254⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7787,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z734,Z4713,Z734,Z734⟩,⟨(R u65 Z1692 65),Z5404,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7026 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3835,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1064 117),(R (R Z4847 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1961,(R Z5846 u63 63),Z1961,Z1961⟩,⟨(R u117 Z2784 117),Z7453,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4046 u14 14) u63 63) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1288,(R Z4991 u15 15),Z1288,Z1288⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6377,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2976 121),(R Z7641 u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4417 u63 63),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1481,(R (R Z5192 u63 63) u86 86),Z1481,Z1481⟩,⟨Z2293,Z6812,Z2293,Z2293⟩,⟨Z3357,(R (R Z7839 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R (R Z4741 u14 14) u15 15) u78 78) u106 106),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R Z1762 u106 106),(R Z5541 u63 63),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2609 u116 116),(R (R Z7117 u64 64) u128 128),(R Z2609 u116 116),(R Z2609 u116 116)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3876,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1132,(R (R Z4869 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1986,Z5954,Z1986,Z1986⟩,⟨(R u117 Z2845 117),Z7503,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z304,(R Z4126 u86 86),Z304,Z304⟩,⟨Z1322,(R (R Z5019 u15 15) u106 106),Z1322,Z1322⟩,⟨Z2159,(R (R Z6490 u64 64) u128 128),Z2159,Z2159⟩,⟨(R u121 Z3039 121),(R (R (R Z7687 u64 64) u116 116) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4555 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1551 u78 78) u86 86),Z5254,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u109 Z2377 109),(R (R (R Z6883 u64 64) u116 116) u128 128),(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3420⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4761 u14 14) u78 78) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1816,Z5658,Z1816,Z1816⟩,⟨Z2667,(R (R (R Z7171 u64 64) u111 111) u128 128),Z2667,Z2667⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R (R Z3978 u14 14) u78 78) u86 86),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1167,(R (R Z4892 u14 14) u78 78),Z1167,Z1167⟩,⟨Z2030,Z6077,Z2030,Z2030⟩,⟨(R (R Z2910 u116 116) u128 128),(R (R Z7545 u64 64) u128 128),(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4214 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u27 Z1344 27),(R Z5049 u15 15),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2223,(R Z6666 u116 116),Z2223,Z2223⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7735,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4619 u63 63),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1637 96),(R Z5306 u63 63),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2469,(R Z6969 u116 116),Z2469,Z2469⟩,Z3489⟩,⟨⟨(R Z915 u86 86),(R (R Z4782 u14 14) u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1857 68),(R Z5707 u63 63),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2723 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),(R (R Z4822 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1939,Z5802,Z1939,Z1939⟩,⟨(R u53 Z2755 53),(R (R (R Z7397 u64 64) u116 116) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4029 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1231 u86 86),(R (R Z4927 u15 15) u106 106),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2071,Z6306,Z2071,Z2071⟩,⟨(R u57 Z2947 57),Z7600,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4306,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1439 96),(R (R Z5114 u63 63) u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2268,Z6742,Z2268,Z2268⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R (R Z7795 u64 64) u111 111) u128 128),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z742,(R Z4726 u63 63),Z742,Z742⟩,⟨Z1706,(R Z5411 u63 63),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7036 u64 64) u116 116) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3841,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R (R Z4854 u14 14) u78 78),Z1077,Z1077⟩,⟨Z1966,(R Z5856 u63 63),Z1966,Z1966⟩,⟨(R u53 Z2807 53),(R (R Z7467 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4054 u15 15),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1302,(R Z4998 u15 15),Z1302,Z1302⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6406,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R Z2998 u106 106),Z7654,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4498,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1497 u125 125),Z5201,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z6833,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3375,(R (R (R Z7847 u64 64) u111 111) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u96 Z790 96),(R (R (R Z4746 u14 14) u15 15) u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1782,Z5555,Z1782,Z1782⟩,⟨Z2623,Z7131,Z2623,Z2623⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3881,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1143,(R (R Z4873 u14 14) u78 78),Z1143,Z1143⟩,⟨Z2004,Z5974,Z2004,Z2004⟩,⟨Z2859,Z7512,Z2859,Z2859⟩⟩,⟨⟨Z329,(R Z4166 u86 86),Z329,Z329⟩,⟨Z1328,(R Z5027 u15 15),Z1328,Z1328⟩,⟨Z2189,(R (R Z6530 u64 64) u128 128),Z2189,Z2189⟩,⟨(R Z3074 u64 64),Z7697,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4577 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1582 96),(R Z5267 u63 63),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2406,(R (R Z6916 u64 64) u128 128),Z2406,Z2406⟩,Z3427⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4765 u14 14) u78 78) u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1825 4),(R Z5662 u63 63),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2673,Z7193,Z2673,Z2673⟩,Z3712⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z3985 u14 14) u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1176,(R (R Z4896 u14 14) u78 78),Z1176,Z1176⟩,⟨Z2038,Z6122,Z2038,Z2038⟩,⟨(R u57 Z2922 57),(R (R Z7560 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4238,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u27 Z1353 27),(R (R Z5053 u15 15) u63 63),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2235,Z6674,Z2235,Z2235⟩,⟨(R Z3181 u64 64),Z7742,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z599,Z4678,Z599,Z599⟩,⟨(R u96 Z1644 96),(R Z5339 u63 63),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2491,Z6978,Z2491,Z2491⟩,Z3527⟩,⟨⟨Z940,(R (R Z4788 u14 14) u78 78),Z940,Z940⟩,⟨(R u53 Z1874 53),Z5748,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2731 53),Z7259,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3808,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1004 68),(R (R Z4838 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1946,(R Z5810 u63 63),Z1946,Z1946⟩,⟨(R u53 Z2759 53),Z7414,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4036 u14 14) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4946 u15 15),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2077,Z6334,Z2077,Z2077⟩,⟨(R u57 Z2951 57),(R (R Z7604 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4382 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1450,(R (R (R Z5156 u63 63) u86 86) u106 106),Z1450,Z1450⟩,⟨Z2276,Z6781,Z2276,Z2276⟩,⟨Z3331,(R (R Z7807 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R Z753 u111 111),(R Z4730 u63 63),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1726,Z5521,Z1726,Z1726⟩,⟨Z2581,(R (R Z7081 u64 64) u128 128),Z2581,Z2581⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R (R (R Z4858 u14 14) u63 63) u78 78),Z1088,Z1088⟩,⟨Z1972,(R Z5861 u63 63),Z1972,Z1972⟩,⟨(R u53 Z2819 53),(R (R Z7482 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4085 u15 15),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1310,(R Z5007 u15 15),Z1310,Z1310⟩,⟨Z2143,Z6454,Z2143,Z2143⟩,⟨(R u57 Z3013 57),(R Z7665 u116 116),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z523,Z4530,Z523,Z523⟩,⟨Z1505,Z5226,Z1505,Z1505⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R Z6854 u116 116),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,Z3384⟩,⟨⟨(R u96 Z794 96),(R (R (R (R Z4750 u14 14) u15 15) u63 63) u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1790,(R Z5571 u63 63),Z1790,Z1790⟩,⟨Z2639,(R (R Z7144 u64 64) u128 128),Z2639,Z2639⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3958,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1156,(R (R Z4884 u14 14) u78 78),Z1156,Z1156⟩,⟨Z2013,Z6002,Z2013,Z2013⟩,⟨(R Z2883 u64 64),Z7522,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4181 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1334,(R Z5039 u15 15),Z1334,Z1334⟩,⟨Z2198,(R Z6594 u116 116),Z2198,Z2198⟩,⟨Z3088,(R Z7703 u116 116),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z564 4),(R Z4583 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1589 96),Z5281,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2455,(R (R Z6945 u64 64) u128 128),Z2455,Z2455⟩,Z3443⟩,⟨⟨Z882,(R (R Z4770 u14 14) u78 78),Z882,Z882⟩,⟨(R u4 Z1833 4),(R (R Z5671 u63 63) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2680,Z7223,Z2680,Z2680⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z3994 u14 14) u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1181,(R (R (R Z4900 u14 14) u63 63) u78 78),Z1181,Z1181⟩,⟨Z2052,Z6174,Z2052,Z2052⟩,⟨(R u121 Z2930 121),(R Z7576 u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4250 u63 63),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u27 Z1396 27),(R Z5059 u86 86),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2239,(R (R Z6686 u64 64) u128 128),Z2239,Z2239⟩,⟨Z3202,(R (R Z7762 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u109 Z638 109),Z4686,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5362 u63 63),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z6991 u64 64) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3536⟩,⟨⟨Z966,(R (R Z4793 u14 14) u78 78),Z966,Z966⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5756 u106 106),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2738 117),(R (R Z7271 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R Z4843 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1951,Z5838,Z1951,Z1951⟩,⟨(R u53 Z2763 53),Z7435,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4041 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1271 121),(R (R Z4969 u15 15) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2081,(R (R Z6346 u64 64) u128 128),Z2081,Z2081⟩,⟨(R u57 Z2955 57),(R (R Z7626 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z440,Z4402,Z440,Z440⟩,⟨Z1472,(R Z5184 u86 86),Z1472,Z1472⟩,⟨(R Z2289 u106 106),Z6800,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3351,(R (R Z7822 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R Z757 u111 111),(R (R (R Z4735 u14 14) u15 15) u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1736,Z5528,Z1736,Z1736⟩,⟨Z2605,Z7100,Z2605,Z2605⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3868,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1100,(R (R (R Z4864 u14 14) u78 78) u106 106),Z1100,Z1100⟩,⟨Z1976,Z5866,Z1976,Z1976⟩,⟨(R u117 Z2835 117),Z7491,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z291,(R (R Z4117 u15 15) u63 63),Z291,Z291⟩,⟨Z1315,(R (R Z5014 u15 15) u106 106),Z1315,Z1315⟩,⟨Z2151,Z6470,Z2151,Z2151⟩,⟨(R u121 Z3027 121),(R (R Z7677 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z541,Z4542,Z541,Z541⟩,⟨(R u96 Z1527 96),(R Z5248 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2362,(R (R Z6868 u64 64) u128 128),Z2362,Z2362⟩,Z3412⟩,⟨⟨Z811,(R (R (R Z4756 u14 14) u78 78) u86 86),Z811,Z811⟩,⟨Z1808,(R Z5583 u63 63),Z1808,Z1808⟩,⟨(R Z2661 u116 116),(R (R Z7157 u64 64) u128 128),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z3974 u14 14) u15 15) u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1162,(R (R (R Z4888 u14 14) u63 63) u78 78),Z1162,Z1162⟩,⟨Z2026,(R (R Z6025 u64 64) u128 128),Z2026,Z2026⟩,⟨(R (R Z2906 u116 116) u128 128),Z7533,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z345 4),Z4190,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1338,(R Z5044 u15 15),Z1338,Z1338⟩,⟨Z2210,Z6634,Z2210,Z2210⟩,⟨(R Z3101 u128 128),(R (R Z7726 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4602,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1605 u91 91),Z5294,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2461,(R (R Z6958 u64 64) u128 128),Z2461,Z2461⟩,Z3470⟩,⟨⟨Z905,(R (R Z4778 u14 14) u78 78),Z905,Z905⟩,⟨(R u4 Z1838 4),(R Z5697 u63 63),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2689,(R (R Z7237 u64 64) u128 128),Z2689,Z2689⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4009 u14 14) u78 78) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1195,(R (R Z4904 u15 15) u86 86),Z1195,Z1195⟩,⟨Z2059,Z6210,Z2059,Z2059⟩,⟨(R u121 Z2936 121),Z7584,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z387,Z4270,Z387,Z387⟩,⟨Z1409,(R (R Z5072 u63 63) u86 86),Z1409,Z1409⟩,⟨Z2243,(R (R (R Z6710 u64 64) u116 116) u128 128),Z2243,Z2243⟩,⟨(R (R Z3206 u125 125) u128 128),Z7771,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u109 Z645 109),Z4698,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5388,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z7008 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3550⟩,⟨⟨Z970,(R (R (R Z4798 u14 14) u63 63) u78 78),Z970,Z970⟩,⟨(R u117 Z1913 117),(R Z5775 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2744 117),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3791,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z984 4),(R (R Z4819 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1931,(R (R Z5787 u63 63) u106 106),Z1931,Z1931⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7369 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4024 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1217 96),(R (R Z4919 u15 15) u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2067,Z6270,Z2067,Z2067⟩,⟨(R u121 Z2944 121),(R (R Z7596 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4302,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1435,(R (R Z5105 u86 86) u106 106),Z1435,Z1435⟩,⟨Z2258,Z6733,Z2258,Z2258⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7789 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z736,Z4714,Z736,Z736⟩,⟨(R u65 Z1694 65),(R Z5407 u63 63),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7030 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3837,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z4848 u14 14) u63 63) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1963,(R Z5849 u63 63),Z1963,Z1963⟩,⟨(R u117 Z2785 117),(R Z7459 u116 116),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4047 u14 14) u63 63) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1294,(R (R Z4992 u15 15) u106 106),Z1294,Z1294⟩,⟨(R u121 Z2123 121),Z6381,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2977 121),(R (R Z7642 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4418 u63 63),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1487,Z5194,Z1487,Z1487⟩,⟨(R Z2294 u106 106),Z6823,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3359,(R (R (R Z7841 u64 64) u111 111) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z4742 u14 14) u15 15) u78 78),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R Z1763 u106 106),(R Z5542 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2610 u116 116),Z7118,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3877,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1134,(R (R Z4870 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1990,Z5958,Z1990,Z1990⟩,⟨(R u117 Z2846 117),Z7506,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z321,(R Z4133 u86 86),Z321,Z321⟩,⟨Z1325,(R (R (R Z5020 u15 15) u63 63) u106 106),Z1325,Z1325⟩,⟨Z2160,(R (R Z6491 u64 64) u128 128),Z2160,Z2160⟩,⟨Z3052,Z7689,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z551 4),(R Z4563 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1553,(R Z5257 u63 63),Z1553,Z1553⟩,⟨(R u109 Z2382 109),(R Z6899 u116 116),(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3422⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4762 u14 14) u78 78) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,Z5659,Z1817,Z1817⟩,⟨Z2668,(R (R (R Z7172 u64 64) u116 116) u128 128),Z2668,Z2668⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R (R Z3980 u14 14) u78 78) u86 86),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1169,(R (R (R Z4893 u14 14) u63 63) u78 78),Z1169,Z1169⟩,⟨Z2032,Z6078,Z2032,Z2032⟩,⟨(R (R Z2911 u116 116) u128 128),(R Z7550 u116 116),(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z353 4),Z4220,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u27 Z1346 27),(R (R Z5050 u15 15) u63 63),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2224,(R (R Z6669 u64 64) u128 128),Z2224,Z2224⟩,⟨Z3158,Z7736,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z589 68),Z4651,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1638 96),Z5308,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2472,(R (R Z6970 u64 64) u128 128),Z2472,Z2472⟩,Z3495⟩,⟨⟨(R Z916 u86 86),(R (R (R Z4783 u14 14) u63 63) u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1859 68),(R Z5710 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2724 53),Z7251,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z990 4),(R (R Z4823 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1940,Z5805,Z1940,Z1940⟩,⟨(R u53 Z2756 53),Z7402,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z175,(R (R Z4032 u14 14) u78 78),Z175,Z175⟩,⟨Z1235,(R Z4930 u15 15),Z1235,Z1235⟩,⟨Z2072,Z6322,Z2072,Z2072⟩,⟨(R u57 Z2948 57),Z7601,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4310 u63 63),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1444 u91 91),(R Z5134 u86 86),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2273,(R (R Z6747 u64 64) u128 128),Z2273,Z2273⟩,⟨Z3317,(R (R (R Z7796 u64 64) u116 116) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z743,(R Z4727 u63 63),Z743,Z743⟩,⟨Z1712,Z5413,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7052 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R (R Z4855 u14 14) u78 78),Z1079,Z1079⟩,⟨Z1968,Z5858,Z1968,Z1968⟩,⟨(R u53 Z2809 53),(R Z7472 u116 116),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z251,(R Z4058 u15 15),Z251,Z251⟩,⟨Z1305,(R Z4999 u15 15),Z1305,Z1305⟩,⟨Z2138,Z6425,Z2138,Z2138⟩,⟨(R u57 Z3001 57),(R Z7658 u116 116),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4510 u63 63),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1498 u125 125),(R Z5207 u63 63),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z6842,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3376,(R (R (R Z7850 u64 64) u111 111) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z791,(R (R (R Z4747 u14 14) u15 15) u78 78),Z791,Z791⟩,⟨Z1787,Z5557,Z1787,Z1787⟩,⟨Z2634,(R (R Z7136 u64 64) u128 128),Z2634,Z2634⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z3895 u14 14) u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1146,(R (R Z4874 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2007,Z5978,Z2007,Z2007⟩,⟨Z2878,Z7513,Z2878,Z2878⟩⟩,⟨⟨Z330,(R Z4170 u86 86),Z330,Z330⟩,⟨Z1329,(R (R Z5028 u15 15) u63 63),Z1329,Z1329⟩,⟨Z2191,(R (R Z6565 u64 64) u128 128),Z2191,Z2191⟩,⟨(R Z3075 u64 64),Z7699,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4579 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1583 96),(R Z5270 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2423 u15 15) u45 45),(R (R Z6931 u64 64) u128 128),(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,Z3428⟩,⟨⟨Z859,(R (R (R Z4766 u14 14) u78 78) u86 86),Z859,Z859⟩,⟨(R u4 Z1827 4),(R Z5663 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2675,(R (R Z7201 u64 64) u128 128),Z2675,Z2675⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z3986 u14 14) u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1177,(R (R (R Z4897 u14 14) u63 63) u78 78),Z1177,Z1177⟩,⟨Z2041,Z6146,Z2041,Z2041⟩,⟨(R u57 Z2926 57),(R (R Z7563 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4242,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u27 Z1358 27),(R Z5054 u15 15),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2236 u111 111),(R Z6678 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3182 u64 64),(R (R Z7747 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4682,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 Z1646 96),Z5354,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2493,(R Z6980 u116 116),Z2493,Z2493⟩,Z3530⟩,⟨⟨Z950,(R (R (R Z4789 u14 14) u78 78) u106 106),Z950,Z950⟩,⟨(R u53 Z1887 53),(R Z5749 u63 63),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2732 53),Z7261,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1948,Z5812,Z1948,Z1948⟩,⟨(R u53 Z2760 53),(R (R Z7422 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4037 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z4950 u15 15),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2078,(R Z6338 u111 111),Z2078,Z2078⟩,⟨(R u57 Z2952 57),(R (R Z7617 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4386,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1469,(R Z5174 u86 86),Z1469,Z1469⟩,⟨Z2278,Z6787,Z2278,Z2278⟩,⟨Z3335,(R (R Z7811 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R Z754 u111 111),(R Z4732 u63 63),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1729,(R Z5522 u106 106),Z1729,Z1729⟩,⟨Z2582,Z7086,Z2582,Z2582⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3861,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1090,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1090,Z1090⟩,⟨Z1973,(R Z5862 u63 63),Z1973,Z1973⟩,⟨(R u53 Z2822 53),(R (R Z7485 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4097 u15 15),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1311,(R Z5009 u15 15),Z1311,Z1311⟩,⟨Z2145,Z6462,Z2145,Z2145⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7666 u64 64) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z526,Z4534,Z526,Z526⟩,⟨Z1507,Z5229,Z1507,Z1507⟩,⟨Z2348,(R (R Z6855 u64 64) u128 128),Z2348,Z2348⟩,Z3385⟩,⟨⟨(R u96 Z803 96),(R (R (R Z4751 u14 14) u78 78) u86 86),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1799,Z5573,Z1799,Z1799⟩,⟨Z2658,Z7146,Z2658,Z2658⟩,Z3674⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3963,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1158,(R (R Z4885 u14 14) u78 78),Z1158,Z1158⟩,⟨Z2016,Z6006,Z2016,Z2016⟩,⟨(R Z2885 u64 64),Z7525,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4182 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1335,(R Z5040 u15 15),Z1335,Z1335⟩,⟨Z2202,(R (R Z6598 u64 64) u128 128),Z2202,Z2202⟩,⟨Z3094,(R (R Z7704 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4586 u63 63) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1594,Z5283,Z1594,Z1594⟩,⟨Z2456,Z6950,Z2456,Z2456⟩,Z3445⟩,⟨⟨Z885,(R (R Z4772 u14 14) u78 78),Z885,Z885⟩,⟨(R u4 Z1834 4),Z5675,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2681,(R Z7224 u111 111),Z2681,Z2681⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z3996 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1182,(R (R Z4901 u14 14) u78 78),Z1182,Z1182⟩,⟨Z2055,Z6186,Z2055,Z2055⟩,⟨(R u121 Z2932 121),(R (R Z7577 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4252 u63 63),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u27 Z1398 27),(R Z5061 u86 86),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2240 u111 111),(R (R Z6697 u64 64) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3203,(R (R Z7765 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u109 Z640 109),(R Z4690 u63 63),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5384,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R Z2502 u111 111),(R Z6999 u116 116),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3538⟩,⟨⟨(R Z967 u91 91),(R (R Z4794 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1907 117),(R Z5758 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2740 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1027 53),(R (R Z4844 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1952,Z5839,Z1952,Z1952⟩,⟨(R u117 Z2780 117),(R (R Z7443 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4042 u14 14) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1279 121),(R Z4975 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2082,Z6350,Z2082,Z2082⟩,⟨(R u57 Z2956 57),(R (R (R Z7631 u64 64) u111 111) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4406,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1473,(R (R Z5186 u63 63) u86 86),Z1473,Z1473⟩,⟨(R Z2290 u106 106),(R (R Z6805 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3352,(R (R (R Z7831 u64 64) u111 111) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z758,(R (R (R Z4737 u14 14) u15 15) u78 78),Z758,Z758⟩,⟨Z1750,(R Z5531 u63 63),Z1750,Z1750⟩,⟨Z2606,(R (R Z7106 u64 64) u128 128),Z2606,Z2606⟩,Z3632⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3873,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1101,(R (R (R Z4865 u14 14) u78 78) u106 106),Z1101,Z1101⟩,⟨Z1977,(R Z5867 u63 63),Z1977,Z1977⟩,⟨(R u117 Z2836 117),Z7492,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z297,(R (R Z4118 u15 15) u63 63),Z297,Z297⟩,⟨Z1316,(R (R Z5015 u15 15) u106 106),Z1316,Z1316⟩,⟨Z2152,Z6471,Z2152,Z2152⟩,⟨(R u121 Z3028 121),(R (R Z7681 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4545,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1530 96),Z5249,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2365,(R (R Z6873 u64 64) u128 128),Z2365,Z2365⟩,Z3413⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4757 u14 14) u78 78) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,(R Z5586 u63 63),Z1813,Z1813⟩,⟨(R Z2662 u116 116),(R (R Z7162 u64 64) u128 128),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z3975 u14 14) u15 15) u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1163,(R (R Z4889 u14 14) u78 78),Z1163,Z1163⟩,⟨(R Z2027 u111 111),(R (R Z6026 u64 64) u128 128),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R (R Z2907 u116 116) u128 128),(R Z7537 u116 116),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z4197,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1339,(R Z5045 u15 15),Z1339,Z1339⟩,⟨Z2212,(R Z6642 u111 111),Z2212,Z2212⟩,⟨(R (R Z3103 u116 116) u128 128),(R (R Z7729 u64 64) u128 128),(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4606,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1633 96),(R Z5297 u63 63),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2463,Z6961,Z2463,Z2463⟩,Z3471⟩,⟨⟨(R Z911 u86 86),(R (R Z4779 u14 14) u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1848 68),Z5700,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2690,Z7242,Z2690,Z2690⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4010 u14 14) u78 78) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1207 u32 32),(R (R Z4905 u15 15) u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2062,Z6214,Z2062,Z2062⟩,⟨(R u121 Z2937 121),(R Z7585 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4275 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1420 u32 32),(R Z5076 u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2245,Z6716,Z2245,Z2245⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z7774 u116 116),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R Z646 u78 78),Z4702,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1659,Z5398,Z1659,Z1659⟩,⟨(R Z2506 u128 128),(R (R Z7015 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3563⟩,⟨⟨(R u4 Z976 4),(R (R Z4814 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z5778 u63 63) u106 106),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2745 117),(R (R (R Z7292 u64 64) u116 116) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29496 ok29496)
