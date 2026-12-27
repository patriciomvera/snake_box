import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s21266 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 123154362794068) (lf 155655) (lf 155655)) (node (lf 15637815465) (lf 1022424877082640398) (lf 15637815465) (lf 15637815465)) (lf 118211661586583) (lf 16577650871)) (node (node (lf 10403029131) (lf 102260219002924) (lf 10403029131) (lf 10403029131)) (node (lf 1499191) (lf 140754334023716) (lf 1499191) (lf 1499191)) (lf 140202833862863) (lf 3178765)) (node (node (lf 7896026202252887867526) (lf 1080963973643927606) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516145) (lf 1153011673955860492) (lf 516145) (lf 516145)) (lf 62129454243941) (lf 3490135)) (node (node (lf 10403111055) (lf 1135026961187029076) (lf 10403111055) (lf 10403111055)) (node (lf 14698504331) (lf 8191345251910836518950) (lf 14698504331) (lf 14698504331)) (lf 16040911055) (lf 117656804573228))) (node (node (node (lf 7158066364012550996100) (lf 1008926172358901850) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879669903) (lf 1022435872601735188) (lf 11879669903) (lf 11879669903)) (lf 12691792317210304249880) (lf 2056315)) (node (node (lf 1216014781350232070) (lf 139646433132588) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 9076653869361651925158) (lf 1022438073504071728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332555800609) (lf 3162391)) (node (node (lf 10805780629) (lf 9371873833230728282170) (lf 10805780629) (lf 10805780629)) (node (lf 11953940559313576148996) (lf 1153025967741452302) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 909421) (lf 3391845)) (node (node (lf 1318945) (lf 9298194958719975735382) (lf 1318945) (lf 1318945)) (node (lf 14966972615) (lf 8117450199120411656248) (lf 14966972615) (lf 14966972615)) (lf 974965) (lf 837768495797583924))) (node (node (node (lf 1368199) (lf 1035953267547095140) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 1022439171270885398) (lf 1450033) (lf 1450033)) (lf 9224362949183415074970) (lf 2089087)) (node (node (lf 11879587985) (lf 1144040757645852716) (lf 11879587985) (lf 11879587985)) (node (lf 4228341787) (lf 1022435875420307518) (lf 4228341787) (lf 4228341787)) (lf 141302345441441) (lf 3227941)) (node (node (lf 12550627475) (lf 9298185936127558189114) (lf 12550627475) (lf 12550627475)) (node (lf 127008023109831) (lf 8117396136133673811988) (lf 127008023109831) (lf 127008023109831)) (lf 1958059) (lf 3424627)) (node (node (lf 810740302977712260) (lf 9372026976508780085344) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 16175079569) (lf 1153042464174211142) (lf 16175079569) (lf 16175079569)) (lf 1859795) (lf 1144013270459334708))) (node (node (node (lf 1384581) (lf 1008905279020367916) (lf 1384581) (lf 1384581)) (node (lf 12282388643) (lf 1022435873407041568) (lf 12282388643) (lf 12282388643)) (lf 53332690034775) (lf 17249050849)) (node (node (lf 10182836929063844724740) (lf 9298167918430513791028) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8389042221) (lf 140754334302278) (lf 8389042221) (lf 8389042221)) (lf 9003074083391570215076) (lf 3195205)) (node (node (lf 14832279693) (lf 9298140911126400680014) (lf 14832279693) (lf 14832279693)) (node (lf 1646789) (lf 8117423164328507850784) (lf 1646789) (lf 1646789)) (lf 1974509) (lf 3473791)) (node (node (lf 3288670247) (lf 1022418279878557708) (lf 3288670247) (lf 3288670247)) (lf 51132995510293) (lf 2023543) (lf 1035930177937129530)))) (node (node (node (node (lf 548875) (lf 131950455947348) (lf 548875) (lf 548875)) (node (lf 1400995) (lf 1022439170734014478) (lf 1400995) (lf 1400995)) (lf 9076798002144061571270) (lf 16443580601)) (node (node (lf 1155085) (lf 1026922976333217836) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 1022424878693253158) (lf 34638307581975) (lf 34638307581975)) (lf 140202699612375) (lf 3293453)) (node (node (lf 3825410071) (lf 8486484158687564480566) (lf 3825410071) (lf 3825410071)) (node (lf 4228259873) (lf 1153025967607234572) (lf 4228259873) (lf 4228259873)) (lf 13282128667113555558440) (lf 3277145)) (node (node (lf 14966546575) (lf 1135033558256894036) (lf 14966546575) (lf 14966546575)) (node (lf 1941725) (lf 1153029268558086192) (lf 1941725) (lf 1941725)) (lf 1958095) (lf 123154362794028))) (node (node (node (lf 565253) (lf 1080983766396960858) (lf 565253) (lf 565253)) (node (lf 16040583345) (lf 140752723279892) (lf 16040583345) (lf 16040583345)) (lf 15101272217) (lf 1007675)) (node (node (lf 1695887) (lf 1026940568519524396) (lf 1695887) (lf 1695887)) (node (lf 9076653868811560468630) (lf 140752723509296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123710025212121) (lf 3293463)) (node (node (lf 14563942553) (lf 1135009369000935482) (lf 14563942553) (lf 14563942553)) (node (lf 1026930679425286276) (lf 8191345238716696985614) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 909387) (lf 3457383)) (node (node (lf 1843361) (lf 8486511200076538052698) (lf 1843361) (lf 1843361)) (node (lf 8781650092016033906830) (lf 8560280143281303289912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 111830139851395718072385586) (lf 981883683739484212))) (node (node (node (lf 598023) (lf 1144039658604183652) (lf 598023) (lf 598023)) (node (lf 11216124826914660876304) (lf 1022408385213284378) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 68725987057755) (lf 14093884496544365527102)) (node (node (lf 1543675923) (lf 8486322028001467220020) (lf 1543675923) (lf 1543675923)) (node (lf 1126004372998013082) (lf 1022425980218163268) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 843875) (lf 3211559)) (node (node (lf 14698111123) (lf 9371981919621785370682) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489772093574) (lf 1153029266679037972) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 2056363) (lf 3187075)) (node (node (lf 1368103) (lf 9372026978707803340900) (lf 1368103) (lf 1368103)) (node (lf 6107603027) (lf 1153043564893814872) (lf 6107603027) (lf 6107603027)) (lf 8389566565) (lf 1035927978779656246))) (node (node (node (lf 1646737) (lf 837769590141796396) (lf 1646737) (lf 1646737)) (node (lf 1482805) (lf 140752723378208) (lf 1482805) (lf 1482805)) (lf 69825498701911) (lf 3260675)) (node (node (lf 12147925139) (lf 9371972909123995729972) (lf 12147925139) (lf 12147925139)) (node (lf 8523341879) (lf 140752723837016) (lf 8523341879) (lf 8523341879)) (lf 108203214782563847118798918) (lf 3162439)) (node (node (lf 120957017735308) (lf 9298185947122674466894) (lf 120957017735308) (lf 120957017735308)) (node (lf 1908937) (lf 1153042461624074272) (lf 1908937) (lf 1908937)) (lf 1957999) (lf 117656804573189)) (node (node (lf 3825541157) (lf 1022435872064864268) (lf 3825541157) (lf 3825541157)) (lf 52232775720983) (lf 7986798679) (lf 1144016568860000314)))) (node (node (node (node (lf 1204357) (lf 139647037456468) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 1022399588717477908) (lf 12550758539) (lf 12550758539)) (lf 9076798002144061472918) (lf 17248755897)) (node (node (lf 1206988890464952324) (lf 1144016568389681196) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 105015777091751) (lf 1044959919260631078) (lf 105015777091751) (lf 105015777091751)) (lf 140202699579599) (lf 3244303)) (node (node (lf 5972893717) (lf 9298194941127789690934) (lf 5972893717) (lf 5972893717)) (node (lf 3825606689) (lf 1153003977508569102) (lf 3825606689) (lf 3825606689)) (lf 15638257865) (lf 3473755)) (node (node (lf 14966841495) (lf 1144052852273938516) (lf 14966841495) (lf 14966841495)) (node (lf 1695823) (lf 1153042462697816112) (lf 1695823) (lf 1695823)) (lf 1657386792662171696) (lf 138546786959365))) (node (node (node (lf 1613957) (lf 1144034161180262490) (lf 1613957) (lf 1613957)) (node (lf 16040386703) (lf 1022407285433204758) (lf 16040386703) (lf 16040386703)) (lf 104576584825608357357961290) (lf 2056379)) (node (node (lf 3288473615) (lf 1135030259721961516) (lf 3288473615) (lf 3288473615)) (node (lf 101717107974297) (lf 1022424879901212728) (lf 101717107974297) (lf 101717107974297)) (lf 17248821471) (lf 3244315)) (node (node (lf 1270046982567772170) (lf 8855401027962940342330) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 98530627489893313900199942) (lf 6789077440436839301140) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 109412288176133264657432618) (lf 3457387)) (node (node (lf 12013854883) (lf 9298185953719744233562) (lf 12013854883) (lf 12013854883)) (node (lf 16175079631) (lf 1153030369009254462) (lf 16175079631) (lf 16175079631)) (lf 2007251) (lf 1026919677798285319))) (node (node (node (lf 598041) (lf 1144040758250029158) (lf 598041) (lf 598041)) (node (lf 3691421747) (lf 1022439171539320858) (lf 3691421747) (lf 3691421747)) (lf 15101305051) (lf 9445881521099734106302)) (node (node (lf 10403094675) (lf 9297996781644673400884) (lf 10403094675) (lf 10403094675)) (node (lf 483373) (lf 1044959921273897028) (lf 483373) (lf 483373)) (lf 1859747) (lf 3408183)) (node (node (lf 10805797005) (lf 1080977167783460942) (lf 10805797005) (lf 10805797005)) (node (lf 7047028807) (lf 1153030366324899862) (lf 7047028807) (lf 7047028807)) (lf 7584194661) (lf 3416479)) (node (node (lf 12282306727) (lf 1022395190134030348) (lf 12282306727) (lf 12282306727)) (lf 14430134419) (lf 7852564533) (lf 927843786880041018))) (node (node (node (lf 7379454317793767374980) (lf 981884780365135916) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3557072917) (lf 1022418281489170468) (lf 3557072917) (lf 3557072917)) (lf 69825364451407) (lf 3514795)) (node (node (lf 10256632912558071889926) (lf 9372080995515052818484) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1564859) (lf 140752723886174) (lf 1564859) (lf 1564859)) (lf 131407143297191) (lf 3408207)) (node (node (lf 12819112091) (lf 9298239990318203011150) (lf 12819112091) (lf 12819112091)) (node (lf 1695947) (lf 1153025969217847332) (lf 1695947) (lf 1695947)) (lf 8523735143) (lf 98965106622508)) (node (node (lf 11342766245) (lf 1022398488803180558) (lf 11342766245) (lf 11342766245)) (lf 103367511432038939215151126) (lf 2023655) (lf 981897977524863054)))) (node (node (node (node (lf 1597575) (lf 1035945571099918422) (lf 1597575) (lf 1597575)) (node (lf 3288702989) (lf 1022413882368851988) (lf 3288702989) (lf 3288702989)) (lf 53332287332377) (lf 1153056760913395896)) (node (node (lf 1171471) (lf 119852807913516) (lf 1171471) (lf 1171471)) (node (lf 105015642742935) (lf 1022421580829409328) (lf 105015642742935) (lf 105015642742935)) (lf 9371954918371161194702) (lf 3227925)) (node (node (lf 10268893333) (lf 8265069188806141919290) (lf 10268893333) (lf 10268893333)) (node (lf 13624729795) (lf 1153012773601722382) (lf 13624729795) (lf 13624729795)) (lf 15638241449) (lf 3375457)) (node (node (lf 999903581619568790) (lf 9371954913417183887446) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 12322920488879339945998) (lf 8117423177522647384120) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 141303419314353) (lf 139646903238700))) (node (node (node (lf 319495) (lf 1135030260326170720) (lf 319495) (lf 319495)) (node (lf 1071953479747289230) (lf 1022424877619511318) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 104576584825607806998102042) (lf 1153060609606975724)) (node (node (lf 11879456911) (lf 1135032458745249836) (lf 11879456911) (lf 11879456911)) (node (lf 12416622761) (lf 140752723574840) (lf 12416622761) (lf 12416622761)) (lf 17248821469) (lf 3244321)) (node (node (lf 1269907) (lf 9298140900131284402234) (lf 1269907) (lf 1269907)) (node (lf 118211393167559) (lf 1153018271562596372) (lf 118211393167559) (lf 118211393167559)) (lf 1941675) (lf 3457393)) (node (node (lf 88255274414894044026257412) (lf 9371972933313251541088) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1974497) (lf 1153043563148984382) (lf 1974497) (lf 1974497)) (lf 2023635) (lf 1080962875541815348))) (node (node (node (lf 1384583) (lf 1144052852743716988) (lf 1384583) (lf 1384583)) (node (lf 12550840499) (lf 1022418281220735008) (lf 12550840499) (lf 12550840499)) (lf 1843421) (lf 17249067261)) (node (node (lf 12013723795) (lf 1026919677798547508) (lf 12013723795) (lf 12013723795)) (node (lf 8389091373) (lf 1022438074980466758) (lf 8389091373) (lf 8389091373)) (lf 128108474179749) (lf 3506491)) (node (node (lf 14832328845) (lf 8412679181188222074958) (lf 14832328845) (lf 14832328845)) (node (lf 13490512069) (lf 1153018271965249562) (lf 13490512069) (lf 13490512069)) (lf 7315693613) (lf 3359103)) (node (node (lf 15503646887) (lf 1022405085738827788) (lf 15503646887) (lf 15503646887)) (lf 51132995624981) (lf 2007221) (lf 981886982408585274))) (node (node (node (lf 2885787659) (lf 1080963973643681836) (lf 2885787659) (lf 2885787659)) (node (lf 1098979476296319140) (lf 1022435873675477028) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 15101321435) (lf 3227913)) (node (node (lf 12282175639) (lf 9297996782744185028662) (lf 12282175639) (lf 12282175639)) (node (lf 17114325175) (lf 8117206980551277395980) (lf 17114325175) (lf 17114325175)) (lf 8781695141208057757862) (lf 3375445)) (node (node (lf 14966595735) (lf 1135024762163740756) (lf 14966595735) (lf 14966595735)) (node (lf 13893198019) (lf 1153042461892509732) (lf 13893198019) (lf 13893198019)) (lf 17114734831) (lf 102263641554988)) (node (node (lf 11879653541) (lf 1022407284896333838) (lf 11879653541) (lf 11879653541)) (lf 122610110881943) (lf 17114783959) (lf 1135020364855738446))))) (node (node (node (node (node (lf 548871) (lf 125351037140999) (lf 548871) (lf 548871)) (node (lf 15637881001) (lf 1022425976594284558) (lf 15637881001) (lf 15637881001)) (lf 122609976533143) (lf 16577667257)) (node (node (lf 10403045515) (lf 963872580610506796) (lf 10403045515) (lf 10403045515)) (node (lf 34638441930791) (lf 1022413883576811558) (lf 34638441930791) (lf 34638441930791)) (lf 15101321423) (lf 3195149)) (node (node (lf 1253401) (lf 8265105215404137693238) (lf 1253401) (lf 1253401)) (node (lf 516129) (lf 8117315066942334484492) (lf 516129) (lf 516129)) (lf 62129454243913) (lf 3178841)) (node (node (lf 12819062935) (lf 1026943867054456916) (lf 12819062935) (lf 12819062935)) (node (lf 1663117) (lf 1153042462026727462) (lf 1663117) (lf 1663117)) (lf 1958119) (lf 119855693643820))) (node (node (node (lf 106501) (lf 1026940570734198874) (lf 106501) (lf 106501)) (node (lf 12819243175) (lf 1022438071625023508) (lf 12819243175) (lf 12819243175)) (lf 15101272279) (lf 1024123)) (node (node (lf 1187983) (lf 1135024762163740716) (lf 1187983) (lf 1187983)) (node (lf 9076653869361651925142) (lf 1022439173015715888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1585320401457348696) (lf 3211543)) (node (node (lf 12416393365) (lf 981886979388637242) (lf 12416393365) (lf 12416393365)) (node (lf 97926681115941660810297348) (lf 1153029266276384782) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 893003) (lf 3424613)) (node (node (lf 1297089471455625232) (lf 9371981935014948159574) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13893165199) (lf 8560172056890246201400) (lf 13893165199) (lf 13893165199)) (lf 958547) (lf 98964972666932))) (node (node (node (lf 1630343) (lf 1035953267681312868) (lf 1630343) (lf 1630343)) (node (lf 7583703085) (lf 1044959918186889238) (lf 7583703085) (lf 7583703085)) (lf 9224371956382669815962) (lf 14093884496544902529118)) (node (node (lf 1319057) (lf 1135039055815114796) (lf 1319057) (lf 1319057)) (node (lf 94905178124557991190806554) (lf 999903577525436478) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 17248821409) (lf 3260709)) (node (node (lf 12550627467) (lf 9371972912422530613306) (lf 12550627467) (lf 12550627467)) (node (lf 7896134315035445444742) (lf 8560117993903508357140) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1859787) (lf 3473779)) (node (node (lf 1026913085091496068) (lf 9298194966416557129828) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1080987069697294480) (lf 1153043563685855302) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 1859763) (lf 837769595309211702))) (node (node (node (lf 1646725) (lf 1026919677798285356) (lf 1646725) (lf 1646725)) (node (lf 12282388627) (lf 1022438072430329888) (lf 12282388627) (lf 12282388627)) (lf 53332690034767) (lf 17248952545)) (node (node (lf 10182981044251920580612) (lf 9371954894725486215220) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564735) (lf 1022438076188426328) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 3260741)) (node (node (lf 87971266199692) (lf 9371927887421373104206) (lf 87971266199692) (lf 87971266199692)) (node (lf 14564270277) (lf 8191210140623480274976) (lf 14564270277) (lf 14564270277)) (lf 16980484325) (lf 3506559)) (node (node (lf 3825541159) (lf 1022421578413490188) (lf 3825541159) (lf 3825541159)) (lf 102762974726248130400632900) (lf 8523800679) (lf 1080966174210916410)))) (node (node (node (node (lf 286739) (lf 138547391594580) (lf 286739) (lf 286739)) (node (lf 1532075) (lf 1044959917650018318) (lf 1532075) (lf 1532075)) (lf 8191327264458147414166) (lf 16443449529)) (node (node (lf 9887652990688889487364) (lf 1035930175722176556) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93696104730989123407855654) (lf 1022425978204897318) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 14967070935) (lf 3326221)) (node (node (lf 5972893719) (lf 9298140897932261146678) (lf 5972893719) (lf 5972893719)) (node (lf 466993) (lf 8117459182130410602508) (lf 466993) (lf 466993)) (lf 13282160193960214593576) (lf 3342681)) (node (node (lf 14966841499) (lf 1144040757645852756) (lf 14966841499) (lf 14966841499)) (node (lf 1810573) (lf 1153030368069730352) (lf 1810573) (lf 1810573)) (lf 1974385) (lf 125353251864620))) (node (node (node (lf 1155205) (lf 1135026961791287386) (lf 1155205) (lf 1155205)) (node (lf 11476983951) (lf 140754333892628) (lf 11476983951) (lf 11476983951)) (lf 1008925627905540248) (lf 2072827)) (node (node (lf 1187857) (lf 1135026961187029036) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 140749300523056) (lf 1515577) (lf 1515577)) (lf 15101321437) (lf 3326231)) (node (node (lf 14564139161) (lf 8043744288718243676218) (lf 14564139161) (lf 14564139161)) (node (lf 1630279) (lf 1153042460416114702) (lf 1630279) (lf 1630279)) (lf 909355) (lf 3260777)) (node (node (lf 2617548835) (lf 9298167939321234718810) (lf 2617548835) (lf 2617548835)) (node (lf 1843407) (lf 1153042463234687032) (lf 1843407) (lf 1843407)) (lf 2023669) (lf 1008905281503756340))) (node (node (node (lf 204817) (lf 1144039658738401380) (lf 204817) (lf 204817)) (node (lf 16174686353) (lf 1022413882771505178) (lf 16174686353) (lf 16174686353)) (lf 68725718605909) (lf 115457101795695841518534718)) (node (node (lf 1812111379) (lf 9297978767246163886132) (lf 1812111379) (lf 1812111379)) (node (lf 1126002723126591642) (lf 1022435875822960708) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1876195) (lf 3227943)) (node (node (lf 12550627467) (lf 9298239979323086733370) (lf 12550627467) (lf 12550627467)) (node (lf 1646665) (lf 1153030366190682132) (lf 1646665) (lf 1646665)) (lf 1663147) (lf 3219847)) (node (node (lf 10846928731713944436742) (lf 9372081021903331885156) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 6107619411) (lf 8560289170271767347292) (lf 6107619411) (lf 6107619411)) (lf 8389566549) (lf 1035927978913873974))) (node (node (node (lf 1384601) (lf 927841584031383596) (lf 1384601) (lf 1384601)) (node (lf 3825639461) (lf 140754333990944) (lf 3825639461) (lf 3825639461)) (lf 69825498701903) (lf 3293443)) (node (node (lf 12147957909) (lf 8855473082258443518004) (lf 12147957909) (lf 12147957909)) (node (lf 69823216705591) (lf 140754334449752) (lf 69823216705591) (lf 69823216705591)) (lf 108203214782563847118798886) (lf 3211591)) (node (node (lf 120957017686156) (lf 9371972923417646891086) (lf 120957017686156) (lf 120957017686156)) (node (lf 15638143177) (lf 7231916400593078714404) (lf 15638143177) (lf 15638143177)) (lf 7584211047) (lf 126452897726469)) (node (node (lf 7046766629) (lf 1022439170599796748) (lf 7046766629) (lf 7046766629)) (lf 48934106488855) (lf 7986798647) (lf 1144016568994218042)))) (node (node (node (node (lf 1138823) (lf 981902375571374166) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 1022405086275698708) (lf 26941055131685) (lf 26941055131685)) (lf 9076798001593970114710) (lf 15638143161)) (node (node (lf 9731940491) (lf 1026933971449659436) (lf 9731940491) (lf 9731940491)) (node (lf 105015777091735) (lf 140752723427366) (lf 105015777091735) (lf 105015777091735)) (lf 14967038159) (lf 3260687)) (node (node (lf 3825475609) (lf 9298239977124063477814) (lf 3825475609) (lf 3825475609)) (node (lf 1597507) (lf 1153006176531857422) (lf 1597507) (lf 1597507)) (lf 15638257833) (lf 3490139)) (node (node (lf 14966841487) (lf 8265123247394833252438) (lf 14966841487) (lf 14966841487)) (node (lf 43435743043599) (lf 1153043562209460272) (lf 43435743043599) (lf 43435743043599)) (lf 1657386792662138928) (lf 138547391594540))) (node (node (node (lf 1105927) (lf 1026943869269082208) (lf 1105927) (lf 1105927)) (node (lf 16040583311) (lf 1022408384944848918) (lf 16040583311) (lf 16040583311)) (lf 104576584825608357357961242) (lf 2072701)) (node (node (lf 2214731789) (lf 1144037459110920236) (lf 2214731789) (lf 2214731789)) (node (lf 12416639157) (lf 1022425979412856888) (lf 12416639157) (lf 12416639157)) (lf 15101321377) (lf 3277083)) (node (node (lf 1270064574753816586) (lf 9298122885732774887482) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 98531217785703672605851654) (lf 6493992585651732906004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1958125) (lf 3285391)) (node (node (lf 55528894341157) (lf 9298194960918998990938) (lf 55528894341157) (lf 55528894341157)) (node (lf 15101190289) (lf 8191327250706466537534) (lf 15101190289) (lf 15101190289)) (lf 2007219) (lf 1026919680147488820))) (node (node (node (lf 79791760605869320014184452) (lf 1135039056553410672) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959857203) (lf 1022407286104293408) (lf 3959857203) (lf 3959857203)) (lf 16980353243) (lf 9445881521099733975230)) (node (node (lf 12013707411) (lf 9371783757939645825076) (lf 12013707411) (lf 12013707411)) (node (lf 1024059) (lf 140752723673156) (lf 1024059) (lf 1024059)) (lf 1876069) (lf 3424567)) (node (node (lf 14832378011) (lf 1135020364117213262) (lf 14832378011) (lf 14832378011)) (node (lf 5973286981) (lf 8191345243114743496726) (lf 5973286981) (lf 5973286981)) (lf 8389533805) (lf 3441021)) (node (node (lf 15503532199) (lf 1022398488668962828) (lf 15503532199) (lf 15503532199)) (lf 14698569923) (lf 7852433461) (lf 102263507550266))) (node (node (node (lf 1138699) (lf 1008906378532012076) (lf 1138699) (lf 1138699)) (node (lf 101716973740181) (lf 1022421580024102948) (lf 101716973740181) (lf 101716973740181)) (lf 69825364418639) (lf 3383707)) (node (node (lf 10256777027746147745798) (lf 8412553067204515938358) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 17114325179) (lf 140754334498910) (lf 17114325179) (lf 17114325179)) (lf 135805189808295) (lf 3440975)) (node (node (lf 14966595739) (lf 981902372551442516) (lf 14966595739) (lf 14966595739)) (node (lf 1663171) (lf 7969876235535350530084) (lf 1663171) (lf 1663171)) (lf 7449927759) (lf 100064484048940)) (node (node (lf 11879653543) (lf 1022399588314824718) (lf 11879653543) (lf 11879653543)) (lf 103367511432038389123694614) (lf 2023639) (lf 1008919575289135182)))) (node (node (node (node (lf 1335443) (lf 1135024762902249558) (lf 1335443) (lf 1335443)) (node (lf 3020201997) (lf 1022418280415428628) (lf 3020201997) (lf 3020201997)) (lf 103971162662587912732344344) (lf 1108019664322756792)) (node (node (lf 1215980696489771014) (lf 123151745450028) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 135802505322647) (lf 1022424879364341808) (lf 135802505322647) (lf 135802505322647)) (lf 1843297) (lf 3277077)) (node (node (lf 10805780631) (lf 8486430117691059191866) (lf 10805780631) (lf 10805780631)) (node (lf 14161600707) (lf 1153018271159943182) (lf 14161600707) (lf 14161600707)) (lf 16175145161) (lf 3408225)) (node (node (lf 999903581619568782) (lf 8486529212276024311894) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 12322920488879339913230) (lf 8560145035292481929272) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16175145137) (lf 139647037456428))) (node (node (node (lf 581639) (lf 1135030260460388448) (lf 581639) (lf 581639)) (node (lf 1071961176731369614) (lf 1022425977131155478) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 9224371956933029675210) (lf 1153060609606975708)) (node (node (lf 1187983) (lf 1144039658134208556) (lf 1187983) (lf 1187983)) (node (lf 12416622745) (lf 140754334187576) (lf 12416622745) (lf 12416622745)) (lf 15101304993) (lf 3277089)) (node (node (lf 1269899) (lf 8486511182484352008250) (lf 1269899) (lf 1269899)) (node (lf 118211393151171) (lf 7010591491709087449108) (lf 118211393151171) (lf 118211393151171)) (lf 1958115) (lf 3482023)) (node (node (lf 88255274414894044227608580) (lf 9298194964217533874272) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1843345) (lf 1153049060707205182) (lf 1843345) (lf 1843345)) (lf 2023603) (lf 1135006071070359604))) (node (node (node (lf 1646727) (lf 1144052852877934716) (lf 1646727) (lf 1646727)) (node (lf 12148170915) (lf 1022421579755667488) (lf 12148170915) (lf 12148170915)) (lf 16980386013) (lf 17249067249)) (node (node (lf 14161207443) (lf 1144013269855010868) (lf 14161207443) (lf 14161207443)) (node (lf 434221) (lf 1022439174492110918) (lf 434221) (lf 434221)) (lf 9003074085041039229124) (lf 3522875)) (node (node (lf 10805747853) (lf 8855401038958056620110) (lf 10805747853) (lf 10805747853)) (node (lf 1646791) (lf 8191210137324945391642) (lf 1646791) (lf 1646791)) (lf 8389500973) (lf 3383707)) (node (node (lf 8486322021408760414342) (lf 1022407284762116108) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 51133264076869) (lf 16980549861) (lf 1008908580172857402))) (node (node (node (lf 5033271307) (lf 1135007169977434156) (lf 5033271307) (lf 5033271307)) (node (lf 1098979476296319124) (lf 1022438072698765348) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 123710025162959) (lf 3260681)) (node (node (lf 12282159251) (lf 8855364996966898057270) (lf 12282159251) (lf 12282159251)) (node (lf 17114325175) (lf 1152999579327774732) (lf 17114325175) (lf 17114325175)) (lf 9076843046387410583718) (lf 3424597)) (node (node (lf 12819112079) (lf 1026940568519524436) (lf 12819112079) (lf 12819112079)) (node (lf 14698537163) (lf 1153018272770555942) (lf 14698537163) (lf 14698537163)) (lf 16175194319) (lf 113258623778860)) (node (node (lf 12416524453) (lf 1022408384407977998) (lf 12416524453) (lf 12416524453)) (lf 119311441649815) (lf 17114783927) (lf 1144027564110495822))))) (node (node (node (node (node (lf 155659) (lf 125353386082388) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 1022435872199081998) (lf 1400875) (lf 1400875)) (lf 135804653068439) (lf 17248985273)) (node (node (lf 11476885643) (lf 981886979388424236) (lf 11476885643) (lf 11476885643)) (node (lf 34638441930775) (lf 1022418281623388198) (lf 34638441930775) (lf 34638441930775)) (lf 17114603743) (lf 3244301)) (node (node (lf 1677910037) (lf 8855401025763917086774) (lf 1677910037) (lf 1677910037)) (node (lf 4228325425) (lf 1153018271025725452) (lf 4228325425) (lf 4228325425)) (lf 62129454243881) (lf 3211609)) (node (node (lf 14966546583) (lf 1035951066443415636) (lf 14966546583) (lf 14966546583)) (node (lf 1810629) (lf 1153022671488221232) (lf 1810629) (lf 1810629)) (lf 17114718415) (lf 119855827861548))) (node (node (node (lf 172037) (lf 1026940570868416602) (lf 172037) (lf 172037)) (node (lf 11879637135) (lf 1022439171136667668) (lf 11879637135) (lf 11879637135)) (lf 14564384921) (lf 1040507)) (node (node (lf 1171595) (lf 1144031961552699436) (lf 1171595) (lf 1171595)) (node (lf 9076626847213796245654) (lf 1044959919931719728) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12986944728738600517664) (lf 3227927)) (node (node (lf 14563877013) (lf 1008908577555513402) (lf 14563877013) (lf 14563877013)) (node (lf 15369543875) (lf 1153030365788028942) (lf 15369543875) (lf 15369543875)) (lf 892971) (lf 3408231)) (node (node (lf 1319065) (lf 9298239994716249522262) (lf 1319065) (lf 1319065)) (node (lf 14966972559) (lf 8117540271112959230008) (lf 14966972559) (lf 14966972559)) (lf 974931) (lf 98961684070407))) (node (node (node (lf 139271) (lf 1135032459349426276) (lf 139271) (lf 139271)) (node (lf 7583703081) (lf 140754333909014) (lf 7583703081) (lf 7583703081)) (lf 1810525) (lf 14093884496544902529086)) (node (node (lf 1450129) (lf 1144046255204073516) (lf 1450129) (lf 1450129)) (node (lf 1126004372998078634) (lf 1044959920871243838) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 9445746397716005191840) (lf 3309861)) (node (node (lf 14698373275) (lf 8855473085556978401338) (lf 14698373275) (lf 14698373275)) (node (lf 8486430125394151096454) (lf 8117423157731438084116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1859755) (lf 3252619)) (node (node (lf 8412526037914533249156) (lf 9371981942711529554020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728595) (lf 8191345279398627213400) (lf 1728595) (lf 1728595)) (lf 1728691) (lf 100064618512438))) (node (node (node (lf 1253521) (lf 1135006070465789996) (lf 1253521) (lf 1253521)) (node (lf 12550824099) (lf 1022439171941974048) (lf 12550824099) (lf 12550824099)) (lf 69825498701915) (lf 1157564759124345056)) (node (node (lf 83418980840614172431630340) (lf 8486529193584326639668) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228341815) (lf 1022439175700070488) (lf 4228341815) (lf 4228341815)) (lf 57731273252903) (lf 3293509)) (node (node (lf 990879889287708812) (lf 9298167932724164952142) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 15638012101) (lf 1153025968949411872) (lf 15638012101) (lf 15638012101)) (lf 1941733) (lf 3539327)) (node (node (lf 7046766631) (lf 1022424876948422668) (lf 7046766631) (lf 7046766631)) (lf 1761367) (lf 8523800663) (lf 1135009369605242938)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138547525812308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400971) (lf 140752723230734) (lf 1400971) (lf 1400971)) (lf 9076798002144061571222) (lf 17248887001)) (node (node (lf 1206973497100812292) (lf 1080966172666970156) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 93696104730989123407855638) (lf 1022435873809694758) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14967070927) (lf 3162383)) (node (node (lf 2214797333) (lf 9298167919530025418806) (lf 2214797333) (lf 2214797333)) (node (lf 466977) (lf 8560280119092047478796) (lf 466977) (lf 466977)) (lf 15638257893) (lf 3359067)) (node (node (lf 12819030159) (lf 1135039055815114836) (lf 12819030159) (lf 12819030159)) (node (lf 1941645) (lf 1153040263674527792) (lf 1941645) (lf 1941645)) (lf 1657386792662171752) (lf 126452763508780))) (node (node (node (lf 1220741) (lf 1135026961925505114) (lf 1220741) (lf 1220741)) (node (lf 12819193999) (lf 1022401787874983958) (lf 12819193999) (lf 12819193999)) (lf 1794139) (lf 2089211)) (node (node (lf 1140973581) (lf 1144034160575987756) (lf 1140973581) (lf 1140973581)) (node (lf 3825655861) (lf 140754334122032) (lf 3825655861) (lf 3825655861)) (lf 15101321433) (lf 3162395)) (node (node (lf 1269787) (lf 8265105217603160948794) (lf 1269787) (lf 1269787)) (node (lf 47834058006599) (lf 1153043559927758862) (lf 47834058006599) (lf 47834058006599)) (lf 811083) (lf 3309929)) (node (node (lf 11208532131) (lf 9371954915616207143002) (lf 11208532131) (lf 11208532131)) (node (lf 1974479) (lf 1153029269497610302) (lf 1974479) (lf 1974479)) (lf 2056437) (lf 1008905281637974068))) (node (node (node (lf 335889) (lf 1135033558861054054) (lf 335889) (lf 335889)) (node (lf 131953274978448) (lf 1022424877887946778) (lf 131953274978448) (lf 131953274978448)) (lf 68725987057749) (lf 141304358756543)) (node (node (lf 1812127763) (lf 8264979113515059462196) (lf 1812127763) (lf 1812127763)) (node (lf 9224227823600260169882) (lf 1022438074846249028) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1892579) (lf 3309863)) (node (node (lf 14698111115) (lf 9372026955618059157562) (lf 14698111115) (lf 14698111115)) (node (lf 4899528773) (lf 1153018271696814102) (lf 4899528773) (lf 4899528773)) (lf 9224444023323630321834) (lf 3375485)) (node (node (lf 10847144904496058220550) (lf 9298240003512342544486) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14698602707) (lf 1153043565162250332) (lf 14698602707) (lf 14698602707)) (lf 8389566517) (lf 1135007170581987382))) (node (node (node (lf 1646745) (lf 100061195714604) (lf 1646745) (lf 1646745)) (node (lf 3825639445) (lf 1022408385884373028) (lf 3825639445) (lf 3825639445)) (lf 52232909938767) (lf 3326211)) (node (node (lf 810731505810817156) (lf 9298239976024551850036) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819325111) (lf 1044959922884509788) (lf 12819325111) (lf 12819325111)) (lf 108203214782563297027211302) (lf 3260743)) (node (node (lf 10805797015) (lf 9298194954321929224270) (lf 10805797015) (lf 10805797015)) (node (lf 1663051) (lf 8117360116132747804708) (lf 1663051) (lf 1663051)) (lf 8523751535) (lf 139647037456389)) (node (node (lf 3825606697) (lf 1044959917515800588) (lf 3825606697) (lf 3825606697)) (lf 52232641372183) (lf 7986667575) (lf 113258758045774)))) (node (node (node (node (lf 1204359) (lf 1008923973335646294) (lf 1204359) (lf 1204359)) (node (lf 3288703013) (lf 1022407285298987028) (lf 3288703013) (lf 3288703013)) (lf 1777753) (lf 1153056760913527000)) (node (node (lf 1155211) (lf 1135020364117164076) (lf 1155211) (lf 1155211)) (node (lf 101717107859607) (lf 140754334040102) (lf 101717107859607) (lf 101717107859607)) (lf 17114587351) (lf 3178773)) (node (node (lf 5972959257) (lf 9372080996614564446262) (lf 5972959257) (lf 5972959257)) (node (lf 4765294659) (lf 1153009475066789902) (lf 4765294659) (lf 4765294659)) (lf 16175145189) (lf 3318163)) (node (node (lf 855771900466610318) (lf 9298140915524447191126) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 52232104501263) (lf 1153049059767681072) (lf 52232104501263) (lf 52232104501263)) (lf 1657386792527921200) (lf 138546786959367))) (node (node (node (lf 122887) (lf 1026943869403299936) (lf 122887) (lf 122887)) (node (lf 855780697633505422) (lf 1022413882503069718) (lf 855780697633505422) (lf 855780697633505422)) (lf 104576584825608357357895706) (lf 14020088513050675347548)) (node (node (lf 3288473613) (lf 1035953265466703916) (lf 3288473613) (lf 3288473613)) (node (lf 12416639145) (lf 1022438074040942648) (lf 12416639145) (lf 12416639145)) (lf 15101305049) (lf 3178785)) (node (node (lf 1270064576834265106) (lf 8265123232001670463546) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 98531217821732469624815622) (lf 7969732111551181389844) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941731) (lf 3375473)) (node (node (lf 88253503491431971867082756) (lf 9371981937213971415130) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16174932113) (lf 8191345265104976052286) (lf 16174932113) (lf 16174932113)) (lf 2056439) (lf 1035926879268028468))) (node (node (node (lf 1187975) (lf 1144046255673950320) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 1022408385615937568) (lf 3959873587) (lf 3959873587)) (lf 1810651) (lf 9445881521099197104318)) (node (node (lf 14161191059) (lf 8855364995867386429492) (lf 14161191059) (lf 14161191059)) (node (lf 3959857197) (lf 140754334285892) (lf 3959857197) (lf 3959857197)) (lf 57731139018789) (lf 3178809)) (node (node (lf 10403094669) (lf 8043744299713359953998) (lf 10403094669) (lf 10403094669)) (node (lf 7047028805) (lf 1153042460952985622) (lf 7047028805) (lf 7047028805)) (lf 7584194605) (lf 3473789)) (node (node (lf 12282290339) (lf 1022399588180606988) (lf 12282290339) (lf 12282290339)) (lf 14698569875) (lf 2072821) (lf 102263641767994))) (node (node (node (lf 1006739467) (lf 1026920777309929516) (lf 1006739467) (lf 1006739467)) (node (lf 101716973625493) (lf 1022424878559035428) (lf 101716973625493) (lf 101716973625493)) (lf 12913153249393756520526) (lf 3178761)) (node (node (lf 84023517546404981246148614) (lf 8486340043499488362550) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 17114325179) (lf 140753059471464) (lf 17114325179) (lf 17114325179)) (lf 9076870068535266394310) (lf 3457359)) (node (node (lf 10805764239) (lf 1026938369496236116) (lf 10805764239) (lf 10805764239)) (node (lf 1794251) (lf 8117540260117842952228) (lf 1794251) (lf 1794251)) (lf 8523735119) (lf 100064618266668)) (node (node (lf 12416524455) (lf 1022401787338113038) (lf 12416524455) (lf 12416524455)) (lf 119311441748119) (lf 2023607) (lf 1026933973798649934)))) (node (node (node (node (lf 1597587) (lf 1144031962022789206) (lf 1597587) (lf 1597587)) (node (lf 11879669927) (lf 1022424877485293588) (lf 11879669927) (lf 11879669927)) (lf 12691760790363645214744) (lf 1153056760108089528)) (node (node (lf 9961593089371192508422) (lf 125351037141036) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 135801968320663) (lf 1022425978875985968) (lf 135801968320663) (lf 135801968320663)) (lf 53332690051105) (lf 3293461)) (node (node (lf 12416393367) (lf 8855364999165921312826) (lf 12416393367) (lf 12416393367)) (node (lf 1613893) (lf 1153022669206519822) (lf 1613893) (lf 1613893)) (lf 16175145129) (lf 3490145)) (node (node (lf 999903581619536014) (lf 9298185951520720978006) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 100949364644899552838074382) (lf 1153025970560024632) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 17248952497) (lf 819754097153851444))) (node (node (node (lf 1171591) (lf 1144037459580928096) (lf 1171591) (lf 1171591)) (node (lf 1071961176731336846) (lf 1022435872735952918) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 9224371956933029675162) (lf 1153060609606910172)) (node (node (lf 11879456909) (lf 1080990361923141676) (lf 11879456909) (lf 11879456909)) (node (lf 833265998702641304) (lf 1022424880303865918) (lf 833265998702641304) (lf 833265998702641304)) (lf 17248821465) (lf 3178789)) (node (node (lf 1532059) (lf 9298167921729048674362) (lf 1532059) (lf 1532059)) (node (lf 127007486173379) (lf 7231952420594004721684) (lf 127007486173379) (lf 127007486173379)) (lf 2056431) (lf 3359091)) (node (node (lf 125906229436579) (lf 9371981940512506298464) (lf 125906229436579) (lf 125906229436579)) (node (lf 1974417) (lf 1153040265150922822) (lf 1974417) (lf 1974417)) (lf 2056419) (lf 1135006071204577332))) (node (node (node (lf 1187973) (lf 837768490630152236) (lf 1187973) (lf 1187973)) (node (lf 12148170899) (lf 1022424878290599968) (lf 12148170899) (lf 12148170899)) (lf 2072797) (lf 17249067233)) (node (node (lf 7748434236364146507923) (lf 8855401024664405458996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1024053) (lf 1044959921408114758) (lf 1024053) (lf 1024053)) (lf 9003074085041039229092) (lf 3350935)) (node (node (lf 14832378005) (lf 9371909873022863589454) (lf 14832378005) (lf 14832378005)) (node (lf 14564270279) (lf 1153018272367902752) (lf 14564270279) (lf 14564270279)) (lf 16175177957) (lf 3408255)) (node (node (lf 1384489) (lf 1022408384273760268) (lf 1384489) (lf 1384489)) (lf 51133264076821) (lf 16980549813) (lf 1026922978682372154))) (node (node (node (lf 1812062219) (lf 1144014369366392876) (lf 1812062219) (lf 1812062219)) (node (lf 9002839869819446395028) (lf 1044959919126413348) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 140202833862871) (lf 3293449)) (node (node (lf 14429642899) (lf 9298086854736732602422) (lf 14429642899) (lf 14429642899)) (node (lf 2089151) (lf 6051252709085342334988) (lf 2089151) (lf 2089151)) (lf 9076870067985174806694) (lf 3424599)) (node (node (lf 14966595727) (lf 1035947767908483156) (lf 14966595727) (lf 14966595727)) (node (lf 13893197963) (lf 1153022670817132582) (lf 13893197963) (lf 13893197963)) (lf 1974511) (lf 8926167084)) (node (node (lf 15637749925) (lf 1022413881966198798) (lf 15637749925) (lf 15637749925)) (lf 135804250415255) (lf 16577781975) (lf 117656804573268))))) (node (node (node (node (node (lf 286731) (lf 126452897726548) (lf 286731) (lf 286731)) (node (lf 3959791659) (lf 1022438071222370318) (lf 3959791659) (lf 3959791659)) (lf 135804116066455) (lf 16443580633)) (node (node (lf 7453250302387237781643) (lf 1008908577555300396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772698647) (lf 1022421580158320678) (lf 31339772698647) (lf 31339772698647)) (lf 122610245099727) (lf 3260685)) (node (node (lf 2214797335) (lf 9298122883533751631926) (lf 2214797335) (lf 2214797335)) (node (lf 4228325409) (lf 8117423153333391573004) (lf 4228325409) (lf 4228325409)) (lf 108807456308923179341512744) (lf 3227993)) (node (node (lf 12819062927) (lf 1144039658134208596) (lf 12819062927) (lf 12819062927)) (node (lf 1613965) (lf 1153025970023153712) (lf 1613965) (lf 1613965)) (lf 2089199) (lf 123154228576300))) (node (node (node (lf 303109) (lf 1035947770123173978) (lf 303109) (lf 303109)) (node (lf 12819243151) (lf 1044959918052671508) (lf 12819243151) (lf 12819243151)) (lf 15101272265) (lf 1007707)) (node (node (lf 13892706443) (lf 1008926169741606956) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 140749300326448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1585320401457348640) (lf 3277079)) (node (node (lf 12416458905) (lf 1035930175722389562) (lf 12416458905) (lf 12416458905)) (node (lf 15369576645) (lf 1153040261392826382) (lf 15369576645) (lf 15369576645)) (lf 909411) (lf 3424615)) (node (node (lf 1319057) (lf 8412724223781565628506) (lf 1319057) (lf 1319057)) (node (lf 122609439662223) (lf 8191345261806441168952) (lf 122609439662223) (lf 122609439662223)) (lf 811091) (lf 98965106884660))) (node (node (node (lf 204807) (lf 1135032459483644004) (lf 204807) (lf 204807)) (node (lf 7583703057) (lf 1022405086678351898) (lf 7583703057) (lf 7583703057)) (lf 53332555817045) (lf 14093884496544902398014)) (node (node (lf 1204243) (lf 1144052852273938476) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078618) (lf 140754334236734) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 827491) (lf 3162407)) (node (node (lf 12550627475) (lf 9298194943326812946490) (lf 12550627475) (lf 12550627475)) (node (lf 8486466154191170060422) (lf 8191237155624174780436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056395) (lf 3449251)) (node (node (lf 1026919682161262724) (lf 9298240002412830916708) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5839167571) (lf 1153042465382170712) (lf 5839167571) (lf 5839167571)) (lf 9224480056518695862450) (lf 1026920779524898870))) (node (node (node (lf 1384593) (lf 1144013269854748716) (lf 1384593) (lf 1384593)) (node (lf 12550824083) (lf 1044959918857977888) (lf 12550824083) (lf 12550824083)) (lf 53332690001999) (lf 3195139)) (node (node (lf 10182981059645284720644) (lf 9298185932829023305780) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8523341883) (lf 1044959922616074328) (lf 8523341883) (lf 8523341883)) (lf 61029808136231) (lf 3342661)) (node (node (lf 120957017735316) (lf 9371954909019137376334) (lf 120957017735316) (lf 120957017735316)) (node (lf 1777865) (lf 8191345248612301635616) (lf 1777865) (lf 1777865)) (lf 2072813) (lf 8926167047)) (node (node (lf 3288670245) (lf 1022425976460066828) (lf 3288670245) (lf 3288670245)) (lf 52232775721031) (lf 8523800631) (lf 1135009369739460666)))) (node (node (node (node (lf 1138821) (lf 139646903238740) (lf 1138821) (lf 1138821)) (node (lf 12550758563) (lf 140754333843470) (lf 12550758563) (lf 12550758563)) (lf 9076770979996205891734) (lf 17248886969)) (node (node (lf 1206988890263601156) (lf 1135009369000722476) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 101717107957927) (lf 1022439172344627238) (lf 101717107957927) (lf 101717107957927)) (lf 17114587355) (lf 3211535)) (node (node (lf 3825410069) (lf 8486529194683838267446) (lf 3825410069) (lf 3825410069)) (node (lf 401441) (lf 1153002877996924942) (lf 401441) (lf 401441)) (lf 16175145191) (lf 3391835)) (node (node (lf 14966513807) (lf 1144046255204073556) (lf 14966513807) (lf 14966513807)) (node (lf 1062970471896088716) (lf 8191345257408394657840) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 13577312605488510992432) (lf 131950321729580))) (node (node (node (lf 1351813) (lf 1144034161046044762) (lf 1351813) (lf 1351813)) (node (lf 12819161231) (lf 1022405086409916438) (lf 12819161231) (lf 12819161231)) (lf 52233044189211) (lf 2056411)) (node (node (lf 2214731791) (lf 1026943867054456876) (lf 2214731791) (lf 2214731791)) (node (lf 11511025036863824265240) (lf 1022421581366280248) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 141302345490649) (lf 3195163)) (node (node (lf 50031738707979) (lf 8486466146488078221370) (lf 50031738707979) (lf 50031738707979)) (node (lf 56630687948871) (lf 1153049057485979662) (lf 56630687948871) (lf 56630687948871)) (lf 614443) (lf 3391851)) (node (node (lf 12013838499) (lf 8486529214475047567450) (lf 12013838499) (lf 12013838499)) (node (lf 15101190345) (lf 8117459209618201296958) (lf 15101190345) (lf 15101190345)) (lf 2007267) (lf 1026919680013271092))) (node (node (node (lf 598033) (lf 1135033558995271782) (lf 598033) (lf 598033)) (node (lf 1466419) (lf 1022438072027676698) (lf 1466419) (lf 1466419)) (lf 15101305051) (lf 9445881521099734106334)) (node (node (lf 10134659219) (lf 8412553066105004310580) (lf 10134659219) (lf 10134659219)) (node (lf 483381) (lf 1022439174357893188) (lf 483381) (lf 483381)) (lf 1859779) (lf 3309873)) (node (node (lf 10805797013) (lf 9372080998813587701818) (lf 10805797013) (lf 10805797013)) (node (lf 5973286983) (lf 8117423158830949711894) (lf 5973286983) (lf 5973286983)) (lf 1941613) (lf 3391869)) (node (node (lf 88859811120682653817520134) (lf 9372081028500401651824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430134467) (lf 1153049062720471132) (lf 14430134467) (lf 14430134467)) (lf 7852564565) (lf 1135007170716205110))) (node (node (node (lf 1646761) (lf 963870381587218476) (lf 1646761) (lf 1646761)) (node (lf 31339638464533) (lf 1022413883442593828) (lf 31339638464533) (lf 31339638464533)) (lf 69825364451415) (lf 3416479)) (node (node (lf 1237015) (lf 9372026952319524274228) (lf 1237015) (lf 1237015)) (node (lf 12819325111) (lf 140752723869788) (lf 12819325111) (lf 12819325111)) (lf 128108608413863) (lf 3342663)) (node (node (lf 10805797007) (lf 9371981930616901648462) (lf 10805797007) (lf 10805797007)) (node (lf 6107553867) (lf 1153018272636338212) (lf 6107553867) (lf 6107553867)) (lf 7584211023) (lf 98964972404780)) (node (node (lf 7046897705) (lf 140754333827084) (lf 7046897705) (lf 7046897705)) (lf 103367511432038939215151174) (lf 2089207) (lf 963883579015348302)))) (node (node (node (node (lf 1335431) (lf 1026938371845161046) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 1022408384810631188) (lf 26941055082509) (lf 26941055082509)) (lf 53332287348821) (lf 1153056760913526968)) (node (node (lf 1187981) (lf 1144027563506122796) (lf 1187981) (lf 1187981)) (node (lf 100617327796375) (lf 1022418282294476848) (lf 100617327796375) (lf 100617327796375)) (lf 17114587343) (lf 3195157)) (node (node (lf 5973155865) (lf 8043708259921224646714) (lf 5973155865) (lf 5973155865)) (node (lf 13356277955) (lf 1153011674090078222) (lf 13356277955) (lf 13356277955)) (lf 15638241481) (lf 3342687)) (node (node (lf 999887088542466190) (lf 9371927891819419615318) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12322920488879339946054) (lf 7969849224932702535736) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 17248952553) (lf 138547525812268))) (node (node (node (lf 188423) (lf 1035951068658057312) (lf 188423) (lf 188423)) (node (lf 1071961176731369638) (lf 1022418280549646358) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 104576584816600607743361050) (lf 9445872513900345131228)) (node (node (lf 3288604689) (lf 1080989262411497516) (lf 3288604689) (lf 3288604689)) (node (lf 12416639129) (lf 1044959920468590648) (lf 12416639129) (lf 12416639129)) (lf 141302345474265) (lf 3211553)) (node (node (lf 1270064576834265098) (lf 8486484160886587736122) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 98531217821735768226848774) (lf 6789149498030877360148) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1941707) (lf 3408241)) (node (node (lf 88255274414891845003001860) (lf 9298239996915272777818) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1843401) (lf 1153042463637340222) (lf 1843401) (lf 1843401)) (lf 2023651) (lf 1035926879402246196))) (node (node (node (lf 1253511) (lf 1144046255808168048) (lf 1253511) (lf 1253511)) (node (lf 12282405043) (lf 1022413883174158368) (lf 12282405043) (lf 12282405043)) (lf 16980353243) (lf 9408965512754617893054)) (node (node (lf 10403111059) (lf 981883680853753908) (lf 10403111059) (lf 10403111059)) (node (lf 8389091381) (lf 1022435875957178438) (lf 8389091381) (lf 8389091381)) (lf 107598678076773038304280612) (lf 3391803)) (node (node (lf 14832328853) (lf 8265105228598277226574) (lf 14832328853) (lf 14832328853)) (node (lf 7047159881) (lf 1153043560464629782) (lf 7047159881) (lf 7047159881)) (lf 8389501029) (lf 3506557)) (node (node (lf 15503515811) (lf 1022401787203895308) (lf 15503515811) (lf 15503515811)) (lf 51132995625029) (lf 2007269) (lf 963872583899070522))) (node (node (node (lf 1812045835) (lf 1035927976698888236) (lf 1812045835) (lf 1812045835)) (node (lf 134702591025301) (lf 1022425978070679588) (lf 134702591025301) (lf 134702591025301)) (lf 123710025195735) (lf 3211529)) (node (node (lf 10256777044238889312262) (lf 8855274924974350483510) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1564855) (lf 140754334580840) (lf 1564855) (lf 1564855)) (lf 9076870068535266394278) (lf 3490127)) (node (node (lf 12819112087) (lf 1080981565829988436) (lf 12819112087) (lf 12819112087)) (node (lf 1663115) (lf 8191345250811324891172) (lf 1663115) (lf 1663115)) (lf 16175194343) (lf 102263507337260)) (node (node (lf 15637749927) (lf 1022405085873045518) (lf 15637749927) (lf 15637749927)) (lf 122610110881991) (lf 17114783975) (lf 1135020364721520718)))) (node (node (node (node (lf 1597603) (lf 1144031962157006934) (lf 1597603) (lf 1597603)) (node (lf 12819243179) (lf 1022425976996937748) (lf 12819243179) (lf 12819243179)) (lf 12691792317210438467608) (lf 1153055660596461752)) (node (node (lf 1216014781417381894) (lf 138546787287084) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 7010591510958326464662) (lf 1022435874480783408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53332690018337) (lf 3326229)) (node (node (lf 14563877015) (lf 9298086856935755857978) (lf 14563877015) (lf 14563877015)) (node (lf 11953868501719538221060) (lf 8117423154432903200782) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8855486620552901755048) (lf 3514795)) (node (node (lf 999903581216882830) (lf 9371972927815693402198) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 14966972619) (lf 7969876246530466807864) (lf 14966972619) (lf 14966972619)) (lf 9445818464107210014896) (lf 819754097288069172))) (node (node (node (lf 1237127) (lf 1144037459715145824) (lf 1237127) (lf 1237127)) (node (lf 1071961176328683662) (lf 1022438071759241238) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 9224371956933029609626) (lf 1139548161054703836)) (node (node (lf 1187981) (lf 1135033558256893996) (lf 1187981) (lf 1187981)) (node (lf 1531963) (lf 1022425979815510078) (lf 1531963) (lf 1531963)) (lf 15101272225) (lf 3195173)) (node (node (lf 1794203) (lf 8486529196882861523002) (lf 1794203) (lf 1794203)) (node (lf 127008023044291) (lf 7969822183543728963604) (lf 127008023044291) (lf 127008023044291)) (lf 1958091) (lf 3391859)) (node (node (lf 125906229469349) (lf 9298240000213807661152) (lf 125906229469349) (lf 125906229469349)) (node (lf 16175079625) (lf 8191345269503022563398) (lf 16175079625) (lf 16175079625)) (lf 2056403) (lf 1144013270325116980))) (node (node (node (lf 1253509) (lf 98961684070444) (lf 1253509) (lf 1253509)) (node (lf 12550856883) (lf 1022425977802244128) (lf 12550856883) (lf 12550856883)) (lf 1826911) (lf 17249050865)) (node (node (lf 1220629) (lf 9371909858729212428340) (lf 1220629) (lf 1220629)) (node (lf 1024045) (lf 140752723689542) (lf 1024045) (lf 1024045)) (lf 8707908163813707907236) (lf 3547567)) (node (node (lf 14832377997) (lf 8265123242996786741326) (lf 14832377997) (lf 14832377997)) (node (lf 15638012103) (lf 1153022670414479392) (lf 15638012103) (lf 15638012103)) (lf 16980517101) (lf 3441023)) (node (node (lf 2751782949) (lf 1022413881831981068) (lf 2751782949) (lf 2751782949)) (lf 48933972254741) (lf 16443547829) (lf 1035930177802911802))) (node (node (node (lf 9597722763) (lf 927843783054671916) (lf 9597722763) (lf 9597722763)) (node (lf 1098977826827436180) (lf 140752723410980) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15101321431) (lf 3326217)) (node (node (lf 14429905047) (lf 1035927976699134006) (lf 14429905047) (lf 14429905047)) (node (lf 516153) (lf 1153009474932572172) (lf 516153) (lf 516153)) (lf 1908841) (lf 3473751)) (node (node (lf 14966841505) (lf 1080983764853276756) (lf 14966841505) (lf 14966841505)) (node (lf 14698504387) (lf 1153030367398641702) (lf 14698504387) (lf 14698504387)) (lf 17114718439) (lf 9060384812)) (node (node (lf 12416589993) (lf 1022418280012775438) (lf 12416589993) (lf 12416589993)) (lf 122609976631447) (lf 16577781943) (lf 119855827861588))))))
set_option maxRecDepth 524288 in
private def p21266 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32405b803715e6076c0d6801f15020ca40f38ad506a60f7c33d805295e700dc55680b70a9214f411c823703262bcc1f4849f12ba320e0d18c830d492aee21080e313331c1434bc74b0d2d10861a98420932f2b8433b49678b36184c4cb80c31576259c55649978c26166c28e8abb155a258c038812912cf0c4453549638a7a00f42a48c8a92bb0324079495792ae1184231846512b9255e4ab896708da26624abc46f08e2255a4afc95f08e6264a4aac99708ce258a341c46908d6255209bc1370d05323e1e08070991b00f4645c0410471245605d823a85cb0b9448a46d38e8e1b4a3a0c7470e8216a2383c7450e0d322635a868d8e921a32643c70719071d1435c4af785ce0ba447c4ae18e961a0a54ac129128303040384825876a26c42de85b50a7a16b42cf8617104a07fc0628a9515c201c460c804309ee25044274a95952a2b86017803115ee2a0426a8ad4952b03142d685b50c2e07fc4128071183214f42de85b509ee010c318894105a61f824a0caf7152a139457043b5936216f42da853d0b5a25041da85150b3e136c30b81ff018a00c40388c830c62321616f82d30ef1320e3188c818fce31fe1688796936316d42d6851b133b0d9c30a4969818601c21dac631076a0b7c4acc2d3111125062da86310b5a20944a08619157604a41868a6a9283145415d895912820b3c473495985761454467c2dd05a6233a412c5b50b5a185409586168feb0cbc3fa4823904a208c038484788de11c44ac4833906620d4038472f8d7e19da33dc67b01c61ccc34d4729807a08fa360c7450d8116fe424884b00e1109605d8070876b188431689cb0c5e26c4318894105ce16d42d683b50c32185c27f851d0a36143c4e18c830bc615c42648847108a11c432587610e761ca4397899d084a0ef403843b598fe18b44e5863112820b9c42388450c5e26c429e8c810b3e13fc101851b0a1e184c4e18c8500e20ed44b484710b7e06445794c858a7a32042cf850f1386184c27f862d139618c44a082e7023a16fc641c3ad12d116fe31689cb0bc615c4264862f136218842df85b508e20dbc32587610e761bd439483970e5e0cac207899c9903211c42285b50b5a07fc2cd80c50c2a0d9c63e4c7f8c5a272c318894105ce2b1a63ec12b00e131ee5ef85cb0a4618d21b9c26704ca0dca63cc62905d61c7237ec7470df931de20b8bc68dbf04ac0ff80c500e11b6e36f86da98eb1cec3944531840e14c2639c34109e931c61e58461086131363a8871a986713246194bd98bc615c43214bd78a861704220472f865e13a22d3c70f0e5e169a165c63117ae0b2c5ec826504ce3132637c6b50d5b1d243564c27984e014a5ebc6310a96083c1088bd698db0f2c1f846738ada19ca635c56d0c8531a6398853098cf15e43274c658bf2193a337c66f0e9d312e105854c8ce7189c2d186731895318e09e8c5a8ce71c3432186730b421d3431a4c618eb61c32625c627086a10cc2948c4a98bf18943244c5d86822f525f9c5750c911d663188bf28e3b179c32345a38c461d643ae86730cde1d3438785a28ce319c438e45a3886a10cc29185a30c69316e318825f05de0b1a62cc63105e20b32208c60101fe0aa2205c4110b72102a1bcc37d06f2008262bc6250c6a30ac322c6250bc615c432244ed899213b262ac4cd0b020d042fe84fc8b4f10c42d385308e2719c43894c538c6218fa628c4710c4a314431a874d0ce61c343ac8bee98a311c41b785750c4a16842d1864317fe10c2627c7510e1d31361c0837f00410dce1bb837300412ffe5ff870e8b1f090c2c74c35986a1d7a625c5a50c85312626784d10041311e1e6848b088531162f284730c85310e2c7874f0ea21cda620c56d187f18943224c3d8486164261dc0a904160bc411d4c398c0203fc1514c2b98561d6261bc5c5082530d63a3872698670cbc2764c31878e0fba321c6250c8530be12f813d059930b63868c2b8eb61d32614c0cf01d9309e399867a835b00bc0f881ad0389309614982bc98471a5c09bc74b0d6d04d61e6843c81ab04dc002813481a7035406985c6984309641624c1f84ae0a8a5eac5ff17a93076016812300e1305e277835f182d306e2ec827a8633010c18c83710685305e0208c16983301040fa8070982f076c00f8346982b0d6c1d083c298270af4608c5d904fd303e0ad827e8d7f1d2c35f4c0d83e201040d681da8dd31d2437443b7876e01c2605c62b0ac6176c31c4c0986d201c2603c065085530161e3841707dd300e2c483a8980305240a6802097c7189412a85e705862f8c3224be997d2128a5ffc66f0eb92ff607f819e97f70cec0104bf981fe10325fbc25904fd2fc6315845d0c7d273620b84a2917b2fc445e48eb939a11744754bf58996136a5f9c2c7059216cc29c863e97e32fb416f89cc97df18942ba836f0c8616942184bed88ba18ac2b385d50c7d2fae1b1861497d32f6c38c48eb91d622f25f3c3250041121e31783cd090e0dec21d4be58c5e0f34243837b08852f8e3ae86d78ea21b5a5f0c6250e1a1c3c339866f0e9a1d7431a85210c852f7e31383c9089610c25eec31706b2175c1944bdb8eb61d62475c2d105b60b7c4a288eb139a18c412c85dd0c7e14e409e82ca97b311042e282ca97af11041e983d500412f56266858303b213f25e9c5fb0cad2f46032806b0499) (ReplayFast.packedGroup 6 0x190a632c7130865313618b8342988f116c31b4c458dd61b1c1904c3b989e10c2617c6150bb20af2029c31f0dce014a614c5630bb618da26dc51709b50c9e2b2832717e93096105823e9843080c28f4c1783fe0af25fcc67717ef1b340e54745989e19bc3a24bf38d4219b25f7c45b0c552fae2c3864f8bde193a5ddc58717752f8e2b384530c6d2f762c28bba939b11744aec5670c79209622689cc89031614240864e88a3114421d475b8402147a3a8c3c90e970dbc2184749879a10ea3a3c5ef0b0a193a379c6f307df1bf41f745478046151a3a2c62318f5136e26584da8e8711c45f7473d85d62f8a39dc6011049088631882208e7300dc4ae43b58c5a0ed233dc1ff0cf51bde31286f68e67189c638472d823a309238ec6250e391cae05e824c81c3009407044e9899213a20dcc027037106de01381b6836b009c0da432180520c8218fc029063d0c8e0148322811f008c047408b8046022a046c02301190246011809081eb00dc07a40f3806e03ca07bc03701ed03c601b80f081cb0094072409b806a026a04ec0350139028601a80a0839b00e40e641cf8072073a0e5c0390395039e01280e68377009c0dd40e3804a038a199c03b06650cd601d8334866300ec198433780760cda323c6250c8d1c863a887208cfb1d6c33e46698e6619a2371c7330dc51b0e39986c28d0f1ccc343471f8e661caa349c7330d251bb639986ec8d971d1436546a58e8a1a9234cc7450d311c0638f87008e2f1cec63447158e761ce237dc7470df51b7636e87168dcf1b74373470b8dba1c2a377c6dd0ddd1b8638a872c8d9f1c5436746cd8e2a1b32362c7150d89199e3a586668d8f1d2c37046af8e961aba33fc7490d8d16a63a185a88cfb1cf42d440538cfe014a33bc67d00a519d633b80528cdb19d4029400d8cda0032334c669001919ae335800c8ccf199c006470f8eba1d44387843897af18945f942c38c520b0a31ac6230c69192e312864a886b189c21a44398c4e10e2218c627086110ce3138432886f189c21b44d7898e135a392c62d0e4914f6316853c97a718b46334bbb8c5a31925d6c02d18512dc62c48c3a960315d46224af38c5e311a09ac62f02692bae3188c2095ab07dc60b41db8082076a1a3c043068d0d1602183448687010c1a1434980860d22329c62d0ca5194631686508cab18b432a464f8c5a193a32bc62d0cad18ee3168bd2838700bc0e1443f8c5e10fa21ec62f08790b3631882cc888718bc221443b8c5e10ea220c62f088118ae315863a89fb133427e4101807e0402076c02d01d9137626584dc89f7133427d44f9899a13e227bc4cd09ed13d626684f4838300bc0e041c5805e07120e3c02f038d0ca60188328858b18c416242c78c620b1a164c6310591137e26584de89c3132c270463f8c5618fa31ec62b0c7918e631586388c6f18ac31b477b805e1dea1dec55d07792aee3178bd6950300c45ee4a6b843208545804a45868e133c18d85c69457171c06e89b093df0f3c1e88020936315144d84649822200a432449b18a86021c62449978b5e16dc30a4531899a076429849658bae145430a484d8be615ec266850f18e520ae41588458086102a41cc5e30bca2682412c47f17f11f3615b87cc89b7175c5f584da8c3f209430f482b8be6102c206831b06892096235846512c1187e4b284711355187630e85ab0c3d202e1be80a7010d10a621384288fef185430b812b05791f3615a80708ef7016400b81c48e9f00fc02082a88e6331343a74727899a14c2392c5ef0a79087610e872505be0b4c3bb4725843a1c9416e821c8e4b0b7c3b7870d805a00bc2ec8bf68a63143c2f885308def0f2c23784328deb1cec37a46f188de190a324c3df157517862ec85e08c430944156828a8bc300b40178257056609f22d3c1df152115264cb80528443088411382cc8a8f014c4cb80908a7b15e432845318aee13da1dac49518cd08761da821d10b217bc2bc82fd0ca113ae386875b0e32128a10ec21d077220e21dec4cb0a610db639387470de508761d687f708d615d4018821d06da152c29f8543077a21345ec87610e761bd43988399013213ac42285318bae145426d44eb876a131c31284eb05e21f943c985590a6113ae01780310476166c2758bbb175a13545b844eb85c60b9c17487e5185e1f321dec5750c4a143c2f884f509ee0cac1cb86f70e3e1d8c32482e903b21f3210ec46b0aea18940158031076a0e3c1de8bd90c8621342f084cd0a1e15dc27b859f043a15321dec4450eba1d443878455101620ac1e4836f08610ed6318853d0a8e1524310862d0c5e0ed441284ff0a1e0ef4018802b0b4e166c1dc83ad071e111427545a7876a155c1de802b005e00c4412862f0a8e166c1d6838f088a1bc44d885a68de300ac017862d13621e622d3c77b18a21e0a275c4c7105621643f2884d0f2620e43fb82070bc615c42ac846506de169c3a886f10e4a0e642758099039208e24d8caad1502085c4f7409f806a027a33cc7450cf2014a397c0530e5e06d2391c7230e8e1d4a4b3c11d00e1258e1fb83fb03392506643841e8e071c0c350c7490d4110a621480708e7f31d4388467b824e25022dac7510e7e16a21dec3b5104a26c41de85b50b5a259c30c859b0a1e14742698aad15d6258c0388c1d02060aec093811d056e28ac5358a45004a)) (q (ReplayFast.packedGroup 6 0x34fe2cd8c209a7b287c1f58a108c93032c324470381e61c0c20d4d3b816601dc689c08b026f04dc0d14407899613442034ad589aa297255cc10701e52a0601d80371475290608e899d8b6e170426684cf081e10341d0834492bf0f8446c492d899613440fe81c49257132c26783289007133426783f7068d1ec6570808a8f4b0a1c51740e5805a03923b3c5b70b860bdc15146e794fa289c1378ab68c13132c2668987131e14044c5460782ea0a8a279cab706222a92278ca7109aa2ac20a6c5b70b5e0da44ce4149829a0524624440783f6071214bc64112ae257a132ca6915720c4455441b195b62b941f58a4081cb03440408c4881b30da42cd80c50785012623784651259011e49584691269000601b80011621000e08f83fb0201000606c85d900722c640008295163a036401d8b25058a2c3c0018b271502175c3038b23035a06c45974003858a2c3c01c8b1900020a5458e80d9008e0f7c0018b22808f00e458c87a504de2c5c2eb81ac8007036401d8a811649000606c803b164a00045408b22800313c4587840700762c9413283fb164e100c59683e501b200e458c83df0ece00043d28003052e134c0d68b1709aa09bc59786091639000e01f849f162a046c0618071183207c458e826f162d00061ef80030002011c02482690dce0392278c0d909df1764162440780760d6c59242978006011c024841b06461b8c384426581b200e458c803b164a2b545978297164e101c036806f0202006c067826503b5101e14b8b2700762c9401c8b1915aa2cbc2038d3f0201101e06c803b164a007400d80cf068e0996587803b164a00e458c84f10b56176454085d704ca2c8c58b83df09aa200a14bc03b164a00e458c8ad5165e036408f8101019e1764540860b0bae2c3c5918b1d035a06c658b826f09aa1ec206cc039163200ec5928a0f141a036408f83fb06ba06c4080801d1a2613cc1a341b1807e0a7414b82950c2e13bc52240d9880e2c5401c8b1900762c9469d8bad00722c6401d8b25141e28340d8801d003603640ed840100de0d1a0d8c11b00722c6401d8b25141e2834080840102ee06c459081db03e607d458d8305163934ee01c8b1900762c9401f8a0f141a0a7414b84011a760d6c5224d3b8072076458c440780762c945078a0d1a7a100469d803b164a00e45d68b188803100420385c69a7b00e458c8d3d00762c9414b81b1175a076a69ec1f303ea2c6c1888b1c9a7700e458c803b164a34f456a8d3b1a7f047430e4d3d853a0a5430c4d3b82022b5400d861d1a7307d40ed4bad89de13cc30a42c582322eb2132c1c5035a07f427b420f84ca083c1624d3789c207f45fa42cb828a1154165444f86ea113c21f4d358bce30fa699c375087534c621c87130ec62c02697c3cb089230b631a8c2d0e9513ae275874a9a5b090c5544d2b8baa19645f146f18bca1bc2694c44b18a1163e5ed8bd888ef14042b5858e88a311dc2284d27892603fc2054d2584be0b122c7c5550b1d16a638b85a89a470cbc58084730ec21bd41cb4d2184ae171a390c7210e6d347e1b483c29a3b0974074827a9a3717d41598c1e979f13945e74d19824a10aa68bc44d0b9618d2453c8a71a2e2264224889e9a2f111c22688aa9a2b147410e8070914f226c453844b1161344e06d80d90b8d34462c182369a1f0d3418a80e30dcf1b9c18f4d0d89ca0732685c6a101e1342613a80ec8d9f1bbc35542498cee1b3c1244c2f86d20d9c037806d185d341e05f83c29a0b01bc035842a9a0703c400581ca8dcf1b9c34f4d0180de019c1e14c438aa6310a67fc3510cf1335e12b8cd6986f180407f8c37082133f62ff858303b213da67dc5dd0c7d0a9e1c1838d0a990a7e15385bb053d33e621583ab068506be0d781c499ef175c26e46898d8a1a2267ac4d9065133ce06580e299cb33940454cf18d4633be34b80e299db10bc6704ceb800a0232674c0c919cf038c34a86a10e711a76362869c99c701d46714ce595c21a3a662c0e1198a03ca671c09d19be1a3a670c0cd026603cc35286b099bf2b840464cdd8b8616dc1524bfb93de332c20480fd17f5336e0fc81c49887310c31a4cd983f6070a66bc5f5054126a634886a501e5234646882d110c9261616d82cf111d25f64d48985089225f24d4c44d089626a266ac3cb078e2602669c2df1105334606680f0999f01f404e4ccd87ba038a285c6770dc2142a36ec6dd0d55332e4f7840c836b06ac0da4cc9944e09c453e4c578b92315a42ec2df05a60b7442e4cc781c2331634b86a295d7082c5754caf8bea32ba661c5e50c8d33060ec82a8997f16942948430997b0ab4128828c9977317c32385211973168431a4caf8bb232ba65bc5810bfa0d0427a4cb58366174426b4cb384a21d02658c52f058532be1598618995b0f242194cab84b23242654c6351856191a653c565194b177c5fa4ca38a5a10c2650c07f0041327e2ad8634993b17c427e45eb899217ac3a04c9b84b20b1a108c211059119f633e874c993319e43484c9784b209ea64ac5230c69324e1ba8455088132461058c5899171c4c3b18646990f1d74337863498f7155c2e4863497c30f245f0445186ea1142252c5cb0bca105c63984a498cf174c3a04be18b96112c3a28be108621d746334c738e361c643378bdb18e318d4290864298d32f6c2188c678a52) (q (ReplayFast.packedGroup 6 0x820a0c5b704be0bbc61d814b0e9e050244bc5430b8d113e2278b9f0cba225c16e88ee912f113c32e8b9f1a220b4c4a6444f973e0b4c227447b84b6171a190c4d5064110de2258436889f19742278df5173d113e2278479089e117c5cf85530cba172c31188ad08960f2431a8c630eaa1d4c3a68c610ea232b45ef812d0a5a082c44b847b1bd20b7c43e88a510ce17b46594de984b2316244bc5531bd2225a6fcc5b1088137de16e8df385be219a6f4c7151bd137c61a98d988adf082c164c2f10591113e5cf85cb0aa6113c31a87550e2a19746f98df10ade16426fac2df112137c65cf865d05ba0b7c6f848c1917614044604df384862e7c32e82dd1be637c609e8df09be7090c4484df1992209644334def85e23742227cb9f0cba112c22788ad85be22b26f6c46d0ea137ae020804309f937a612185290b21379e2c38656991332240d1408d80ee02cc0464de5998e03c26f0c0cb01c1308e61181a2973f19743308b9f1bc20b444634de3841a08240104de18cc2253a5d0c2f7174136be23c819698eb0f342e3401f803e0c9463a4b4184c6008227dc5ff09f524862b38dae8d8b11e4227c13f089d15be2b783ab124119ae362866a967f03440764b3d967e2cf45a04dd98b0e0be617c863a97cf0b444554b9f8cba376259fcb4107ba0f845cf4b3d967a0f6c59f45df8bbe2f9a5a1c3e1168537663308dd89bbf160c27e4ddd8a1a376e2f884f697cf15945fa8be709b9376646382db11e234461788aea996b15bc2c8472180860cfc01044778aa2140423b8721196933060ec8d10974b08041264ba18bfe33025a0cba516820f7c5d04437879210da4dac03f007a06724b7c9b5134611b44b74dd780821ca26eac13d0591374e31383c90b69374624180a903352f9e0de8be69b9f07cc69bc0c5049931d62708d37038113b663a84ec9877097c17782cc97770ba469a44d78de20f2c2378c3b0eb911f623e8bba887b155c2e484d687770eec600843d087e0f541c0802087770f4c1bf843a876f0eec1db4c8f86be0d0a228c3cd08a10efe1df8c8e9a2b146c68a4bfb89262fea12ec55304b91c16088870480a70d340294d0b8212342a047c1df011d19de0f2867684ef048c13b4cf986b633e2522c0431489320e0668c82801302cc0044dbd893a35c2024c1070345011e02480469a4715d46914d358ada34d26dcc11f1b7125a601f89689af7043c6bd433386aa0cca344c10b0d11355e0ef8d5699c702b46714d0d83ca34323a2c44b0e8902f605e8dbc9b77047c6dd41c583fa07120dac1df036934260918d0899af0acc66b4dcd83f2070a39cc1050e710ed62fc83b49b9707fc3954bef8cc22fba000c035000131361b1892a86b30d646264c878b1202a411f425d990e34d212dc25d04b5106e088841a97a717bc5e94dc9834e06940384dc786ea115421f4dc588e210d26e1cbff0c9537062ff84fc98fb07fc63e4dbf8b0613e26dec1f9049936ee1fe81008da316d4368828a9b730a541fa81009b47368c1944db786b60e841a44db58bfa13ea652c1c1194a070a27ac5f109e936ce211840a838b13640e24ccd8196044466645418a82152c1d44db18be6104a604c2011811096e12d80208af715ec1b885610a9925a608d896897a7196c5e946518b0e0bf43284daf88ba33ea0a1c143028305046244bef8baa2fba204c4cf099a17042db84091b5b0d6c1a2423d8d1a1a8404e800501e108d611e8541046936ae1e68489087536a62d982a28e93122c3a44da782e205fc21f4da595c2362a4bac4d512e9342e1578d0b0da9364603a8d9097ef2fdc3544da38aca13726d0c1ab0395004600a8011024a367e1b380709b3b0d740384cdf99be19d2069c6030c16034a046c1370119366e1ad83a3068536666138709083d365e03a808c8d77309c35d81a29b2b1b3c19a4705883a33bc3824d9380ea026a6c8c0ad0119363e1b1842a9b1b1ab40994d8b80ee02326b8c10d1ae1320e0838c8301e5362610180709b0f0a540fa82bc9b0b01d4056809c9b0714542ae859e8e4b196c3924d8186ba0d0a6b8c0c91ae1002657086c7001135fe2fd86528cab161432a4009863e00240464cff807633fa009c011002a01c2007c00f002601c2029c03b062a014a13bc0ed04e609dc2e34cf3821a33ca67ac36519e90cce18a84e506652f762c28656892312445ee4d7d81960f84687468987d603ca047c08f0d1206d26bdc0cb04de038233bc03906a2139433b86cd039d266608380cd190603c220dc0e31332106a603c069180d35e60ef81ab036d33a60828ce89aef0d9c1d1800307f633f41a44d75878635ce2b0838e9ae3068c61180e2874f0d641d38c4c981303146044d6f80fa026a6b6ca1709ca287a6b5c30d061e2a5a6b4c30d06062aba6b3c0831891359615984069a9700fc0208cdc89d70f242754a718276312250dcd4b14e209c450d4d63942604445304d6184da043c0704d5f820a03240784d5d8b6e170c154874f01f626c26adc5b70b8605ec0ba82a89ab3089c5004d498e2a1c422d3cd490b4e29f26abc2710369355608a810d1441354e0598d5180ee022a66dc4cb09a2336a6a7c17d047d353613888d89a9709b41358a149a9307ac0f28a6c9a8f00a40138a748e5f06ac3974d45804a00a450e4d4384ea101a6a0c039006a27ea401c35d1005) (ReplayFast.packedGroup 6 0x245e2358916985b31846344bff987623d65ff88f497d733f44834be585d21c725f1c1a91ba10f8e1e383e2929304fc64949478192041466343e3882e0f8a276c4ed07e5149e2f38526928b1794705493f8ada317a49dc3c9089630b2398cd170e62209249bc5011c6d24be1e4844708c630b2493c5531a2d10de22584369237158462548f58aea11c432146f788de370c37b44d786de135a1e8c48507a1136e2eb85790bde136a3f0c5d5188d1b7e1ae834689b7157428a8d8312ca136c36f86168fbf0304126433986d2362212ec33904ba2fbc49d44d78aea135a3a3c48f17a5129e24b874684bb129c63087e1128a09744978bdb1116252419c856704ba24bc2ea86591a5618dc5f58937088a249c24b87de911711a42f28c6a8fc3129c5ed8c610672159c12e892f124e175432f863717c6111449b8ded0e66246c29486f11292125c5e947df9bda246a253c7350672159c49384a7088a111c49b813f1bfa324c1bd89490b62246c44586370aea197c7068944894f09744978927082e1c64253893708c2128a253c25d125e37f44a4846909450ce612e892f128e0ce449d84a7129211a42f287df124e172c20b8c7309451f7e19c893b089a249a253c9470fbe25145e984a70ab6222a3efc553094e1c4617e85ef1bcd129e19c893b04ba24bc22f8497091e246c49b84490796384c61643398672394419c8d4f12910f4617d8d7e8673097449785e5124e1b14705893684bb0ce449f83d1127617cc21184a704ba198c4b24339924e129c1e8893b128e39542ab8bdf12920ce46288e52894f175425383d11276311c2a7855f1cb5129e1e8866112750f465f2894707a21d2449b43d187a21054493833917be252461d844718c21c6471143d1924e0ce42f98bdf129211ac72487df0fc21c442e283cf079a0f4449b8c3b088e1c4c63087630e322f5c32182e30bce23d407f82a903aa0084052813b032a06842534711924e0ce42f98bdf129211ac7248c3d126e0dbc61d87110e261bd43b186430bce23d407f8e1f081d30f65f28749128d2f9619c8bdf129230f45f2874d18c22f6c3a18937192b0f342458c9497cb2f944934c3d9c9e11247254be5889a172c64f888a8673246c19c8be5126d16d62328be08a4709442e985b48673249c19c891b1c92395c726893b088e0f2447a85e705d2119461f87610eba1c5462784310a460eb44458c3d12892f9609f8be486730ce448d467b88ca0cee62f87450eb909764a2825d128d0ce63f087df010b03fc30084930b1202a417b88e1033a030c19d81d503a2367c6658d27081a021419c85c5047619ec1514d9f8252367a19dc2f7092630dc2088c87067608345a0425d8aa6097272dc25d08b617cc33085d5084630a430a86191cb30da4610425d928e097472a892684bb108c12e8e138b96249a12ecbdf1292251470988f51c920ba412e4e139c2624dc6288e578756246a72ac44b1ca7114449b4e51889e249a727c445089204d449b4e499c9225142b68e4d97be2522725c13f126d39265ef89490aea0eb448d4e478bde195a397c1df0e5d340e35286cb1a05391630583f50b8d390e5c68b3907be2e22720c309173938fe33486b302610b26105813d05910dce2b08c910b860dcc6254723879611b43a5443d887a1c8c63d4db982f608e2625c63118950c861aa8320803f159400f43d98bca0f62329c5f90ca505062a2814081b7036c6dc4e3d8ac2167a71dc45b0bb938e62b184e0980702a46014e378ad6163271ac07d19c138ce0828cc49c6304fc0cb4cc5819233126a7c48517d51b5e4df8465136d18ae36b8c4f0c5532c60bf8d4e8e07042c381466b804e19ac6bc462b996210e22eec5dd0c55149e12a8629088e11941e485269c5f11ac5eb45a9969211c42d44e2d807e00f40cb4e278b12389a715c3570cf138a636d87650db21c4c1e5846f0c9614a421c4e27815208e2712c1390041388e23584a2969315d4238864a87b315d4239864a87af0f641eb8b4889f315dc27c4e21858a065a70fc32b072d387609d80a50335046608c8100994700546514e1b8aa618d2651c05701d92fc62b38bf08cfb131c33e8c7a8dff00fc01e819489db13b437f4c79823a0402293cc7919461d7c29387408e930dd422987489c332ffc3784e178ada1bc2651c6270c861d7c651875c9bc715f431785611bc50fbe1f7875e9c2b121c0a98be4992b11546994437989e19bc64a84369c2718041e680ff09161032708c0b11add2d061308b408dbb04fc09a4475815e068a21fc6dd08e90dee1bd848d087d04d624581349c1f00c40168b3c97fb00bc016827e91c30bdc5fe48cd91c2233416e893c99471d046278ca29c1b155461e4e0b88de2f82704c46f19161bda60fc2f7183d16a65ff874a8ab315642d448e185a60b3c470486190c2238416d88b090c30b7416f88609c0f1a3404f4c4b8afa312a48cc471123138162d884129c070b444584e01828a326a6d5c37508aa36aa329c4950ca537fe22e863c8a7b17ec17d853c9bfb123c6e3c13f1b8d378e1ba845519262aec1e983d51bc6153231dc2fb092a18ea6f2c0c9020a37926fdcbdf10dd2fce5f980f299670bf45eec49717b90fc607783f09877111c61d44e1806200bc2704cad85ea2baa61dc4630ea12f7e2fc8495173f161c17e8656889f198c22748ad80aa)))) (q (q (ReplayFast.packedGroup 6 0x11de1598df704f510a61b0892a884f132c4258849018a07fc2db85c30b7a13342d7835b0b7e31f45208a448613050c62c427b90b2216c184827b11e10a8e2db85c30546088c66e436b95aa294a13dc2b30b5e170c26584d104f237342e185af04f6263c3038d1d06cb056c0a789b0861321640a082cf129d0ad60bb82a4847729f410b89ec83d3150c29a85a481831344267823a8173132c26680c1017207a461086130c1e0acc1b28ae915a6132c266858f07b6116457741e981820acc05c85b70b5e07a415a8615089e132c266858e856b18443a58af483d30ad42db85c30b7a132c26685af1092212c4e28987089e265c2138423085229144cf8adf065e0ecc4b540b981820acc1b584cb099a231406088c10c1e359429d854509a2133c23b805d00aa030c0f480b905ee08fc14a8195027638920f4c36b061207a405f89bc88ef0dac06088c10c1e0ad412682b70566132c26684d1099e318c45285bf0026003c23b88df00420c242808850914b0dac46080c10c22183c4dc8d650566132c26688a5061207a412189bd14ae12845508161070e163c5d3ca1907be2a6a184caa514ce0c2417b8ac4937b090c537821b13bd22961b588c10cca0304308860f1372268c45249b995ce26e454f49a38a6a16bc0af863e88ef132c26685bf11be37243e0879b08ee214246fc7e905a21e62452c0c11182184415982b506d6018c45282950e5a05b40ba8d5c914b16dc2e084cb099a0d6c207858f082e22944d1899f08ee237a4dcc24303d1230606084cb099a396446048c5937226f4471847711652306060836b15ea0ad40f482431a6e2aa23a5cd6514fe13546268ad283a316dc2e085c30b7a16bc0bb81711455030606084cd099616dc2e181d10a3e07dc17b82a083a30da406040698996133403480670a3d03062db85af0c2e1d2c2db85af0c36198406081d11ad508ee6008aba83a316dc2e182f718720a8460381f3049903062db85c301820bdc6e782a081830dac06081e9048607420f4c4cb099a23020e8c53b0a8a231452b40c19a4e07a453380c10a76151417b823a818316dc2e180c1049a0bdc0e882a083d32adc5d38a7d03d20a042db85c3022613cc1838ac504460a9454881ab039619fc36a82af04d20b143734d2798a2349c303c5b70b8605ec3034d2789e6299a3a5c5b70b5e1d2c30b4c978c2e186c2118664974f132c2688dcd174d31462db85c3044e08941504ba7899613440e185c30b6e07c415082a502ee263e6b5895d94b20c2c52b494d899613446e648ef8a761514462c2f70ece05d411d474b8c3612f4332436b8e96253446288ef12ba31441b585450b8614d42d7898f18b2325c0ab863e86d716dc26584cd0b5e2e9c0fe836a98a3257446288ef0b8616bc13c495d92ba231616d88c4974f16dc2d78616931f1994227898e93172fc4332495d856623ba3eeca7b09aa2b323a5c2d111891d0e06b8d6686d718641b5851e8c13113c3044733889e199238dc367078510961b384248bf3154c62845f7888e2db22c7c8db131622844c78477130d161628d851d00e112262d585b1193d0f1624483c517de1f6a244c3c50fb60eac3e884890b0a1f5c23686c50fb116161e284230fb512261e287db096a12f424487e7179a1b143ec844b0fa90f1624d848900aa010c01e805b078a1fac5e984a907850f1624d805700b610ac1e287e70912163c3ec84530b09163e24483c50fce163c23285f3193e171422e8489008200fc5e68b8116a618445d382a5050e1f0a2c7c4450b0a1f6422387d48b0b0f3469943c58912010c01f83c50fb216141e68db08b0b126c24543c58912010c01e83c508ca118c3f587d1095316141b883a8878b11242448043007a10541e287d106e20ea425185850b021c6425487ea878b1124244841509460dbc021803f0e361c646278bdb0e961ccc3a183c50fae1fac2fc84128ac72f6412e44a98b1e0972245c05b00ae10aa244c4890fa212a402b805b092610aa244c489190a1f9a244c48909521f6c22f805700b6105421587d50ac6128c38d8c4f1876122c3ec45638ac6175c222863e895f1f6c22687d489130e44254805500b60f0c24487e70cbe12243f3839100b6015425483c30ac237fa244c48907220154254805b07861f740208727095e0972244c7dd0aae172425487db08be12243eb8d2f091e1f62244c45f09121f5449d87d8895f155c25487db08be1fac5ec875d0cde345c3ea44a9895211e43ec44a99a4e12bc254895c8aff15fc2fb8dea92bb1f54225895d0fcd349e69384830fa1349e242847f08f21fac3eb84d70fb1332e6198c0289eb143c27a434386ba000c1fd801d0685331e2f382e90c41327e01f804308252d5e1f383eb16ad31de0218d9c8e7f113463b46d18e7e11ea2e9c2510ba60ab4368462b8bca38a2295c46f079638a431582c30eba14ac3254c3386b60d1a23dc5e918650e062ec862f0a860e0423d489782ba09fa221c62f112e110a633c5e30c950df61e48c66814f0df405383a8992703fc5d045a5812a0e3a21ac1fd038510ce21a84330a5216943254c338ae630ca109c2130e2d322e1b78dc4810302040104c75991610d262bc55718ad31ce3178c7498d70dd42298da698d31764017802d04f9312e09e8de892ab255c4aa472f80721cba623c557127530f65c484d516dd) (q (ReplayFast.packedGroup 6 0x7342c28ad109ca0d6c564495d8d1e250e0568d92855f03140ff811d007e01c40bb818d0056297450089e5055e364a495c8f1157a14ec2a28241031a08e2478c2e30a76151411b88e995a61b7e2ce88b28b330bac12e440387ca133426783e907da2b2c36f8ac886cb0a541408d5f14710a0e01c803715120a5451c406980d20a0c089810914ba28e401f80cf02ea0d92141c8e90506100c0f1894d0b311b56003808a8b3300e453a8d4703562fe2141c40303c600e426584d1050e0a0c51c8abd125606340c18a5d140229346e68113055e35bc6a38c988807078c26584cd06962b4c4788a39050e16644788a3900a2013c1a58ad102860d44062859d097a2b241e183910746280404f8d030d210abe0578d5880d31b5452e82ab129a0abc1438a39143a29d40d585af021e35140f180390b6e23a456988f10cda19fc0e6806915a21394564840306ba186a201c4cd099e0d1c2c783e508062b2c567849f1b3123c626584cd069623c42cc8ad091e30d2c0a183510b1e2b2236ac94d12560abe50e810f03c629d40d5826f039619fc36a82ae91df139456848e983c623a453a81ab06162a6c47788f114ba19fc49581ca91e31b54478492b850e0a0c51c8177157923c64778a5d11d229d402581e304d60bfc1578abd050e05dc51c48ef860e02bc6ac8abc91d325341858a9a8b3308042cc851e91c705044508ab111bf0c4454d48db948a2b22469c21b0369231605780b713f90d960168364918314ec2a28dd6914b2adc1418a9080d3166403448a1899a13440f981da8e530c2402087288b3f167c52c47298a76151417887290611225e2ce866490cf32646b74083805a1344267808301a20082034c069174902e626584d10b5e373413c400f801e132c05c8867002a015c3bd87c101da286a433c0b9112e1efc43382d10612234a44bc2db059e1e6418488908fbb116433247a59466290c2728a3a8c1301640e140b98b86151405c84cd0b5e003c13c8c0d0a7625344c7823902f608da2cfc7a514a911de036806f0579109e6b68a268603170c29a85af112e33ea125ca5f14aa1394533400f8852003a0f8c1f115e9050e1aa83571595050626684d11a71024e56484d514ed003e0a085b70b5e003c30a824b1a86024c213865f13220b7c0a140938602092c213865f001e024c2ce81430b3e11dc10c821b14dd167e2a285c30996055462c8161114a13543ee83db14f111de26589db0286135416f89ca8603109c32f859d14ea2a6c10a81428497109c32f800f0126170c26585af049609fc180859f08ee29d450e82711be623c223bc4d508ed167e4e582dd11d111de53c83df14290c064c882dd11b5092e26584d119b1004e4f289e907be274a007c6110256024c2138141017216dc29d8535099a134426785af0b3e18e461781ff018a076c009800f043a008463b885103e32a4c2728ade8127050457a8611028202e40f8809300da0af4031805b0c12170c26584d1038629f46098143043627b40748161047707a462441438286231a0f8c1410a7615140ff81f5154a0c3c1808a671b722b12049c609028202e411d8123057a00b426884cb0386024c038814310b5024e0168055061203a40f8809308ed08ee0a084d10996070c53e8ae715a2109c51383df130e204440788a10366236c15d8071049608ea304c14115ea197c213c4d1099633642d78427118218244c548c18b5e2fc40a08ad1084e15142e1861111822b9c462816102ae316423b48c58b8616bc13f8cc9144e0f7c46d48c195a22b9c57683db13220b7c45048b383fe34da303caf515a6135453f44278c0e133405c84d103fe076c0a084cb15ea2b4c53f8a9309aa2714272842715bd22b61b58a668c0f05042658af515a629fc55484d51392090c45d414385be181c2a285c3028631620a0c4cb099a050472c482b974e2a7a324c64914950c262a285c3061105061dc84cd0172134410181db028220f441f882b115a161415d88e305b622ca456c53b0a8a092c05d82389057050403482031382183c459824d1a59146e26584cd1055050626680b909a2080c0ed81410a3520ae1b48d3e8a3714ec2a28237190e03620a0c60f0c26133405c84d10406076c2db853b0b8215142e185af115a146c2cd82391c4e064c0c6818710560502456c60f099a02e42db84cb185e30820a0c44312aa2bc205cc141017216bc32f85350c71229645d82d1128508ee11d8aa48e97085452b423b8996134403380bf038608ea303c2d31be911de4f68a7d0436231c16988908283050463182b308ed0ade15b860f1a2913ce4ec8a57042e294a0f8c4d1099e017445641438f361e640a14141828223bc279822303e215142e185af04f2349423b44f38b8623bc2db82a102ee0a8a23bc85d056b231c168894e83e302e413281f1028109962db85af0c36165c30c41418172050415a85b70b5e099430b859d09e50ad653382658b36165c1324141817216dc2d784ff08ee186c30b859d0282181c4ae81f1805e0d9c6a585b70b86030c094807103e20ad415046078b6e13fc2d780b90c2e16746b545bf950a13945594141817216dc2d784ff08ee185c2ce88ef017216dc2d784ff08ee185c2ce81410c363134278836b0622169653784d51535163e26684cf07f60d1a13dca6d09aa2a220a0c27b099621240a082d31285) (ReplayFast.packedGroup 6 0x33c624807f140209ac11d8a5d015e037c526806d09362b2c08a81a30d6a1a346678391159e10241ca850a811302241b2c5430a6a0e3a06fcacb0476297408a806d093601a450e808302aa28044f280af01be01d4689426b89622b4a09bc1371b2108ee044826a81830f941f5850a811301b40348a1d02ba29740448115159612dc569408980d228740ae8a5d02c227940ab8a4d01be354c57086b7016601b424d81a280db01a450e802d011201b406080d106ca033c11d815702c2063c4d8423b80d228741b280cf00da0304068823a86cb01b406082f98b6e1704207812186b62672068c5b70b8200fc021840e818301b41f28089099a200c1fc8ac9150228e4060803d00822804544812114ba041c05782f915a20d4427281e50ed619b406886a1149a033407942f98c1a2b4a090c06d01120fe451c812104d701a44748a1c818301a450e806d01120fe451c8121159a03044748a5d0ece200c56484cd04d61a04460836484d701a450e806d01120fe451c812111d22974135876705f210ea474c5430a6a237a11dc02d047509ae3b3806d01120fe451c80c102422b344018ac900d22874092802d0a86132c29a84cd09a2133c2d7863f0d0207a41c78367004202fc06380e900e2071c13588c18282184c4778a888ecf14d4036808907f228e4090828100d22874092802d0a86132c26884cf03d20e3c1b38021017e031c0748071038e1f34135c1dd14ea2ac41358d0a8d0325f44dd8989088e26ca17cc5350b5e184431b412180d228740ab8120818301a450e802d09a2133c0608c010243057452682f914b901b6044806d02f2064452e8303157901b60348a1d099a13442678a3901a22934340806d00d6048c0908125068e2ac43b38a5d15962b240ed82f907d62a2456682870942240a068c08900d2287401680d10276062c4608c488d0301a450e85430a6a1a040ae88df82b60e3a340c12d011215142e18a5d18b21a0446f48e3807a328246fc8e305020be45668107011201a450e84cd1b6e2b2446f81a319061ae41f58acb061a2ac46a181410c26351c2d38cff15a1238e17c8acd1332237e250830d15962b4c3088ab08d0301a450e802d099a02dc0578a9b140236dc01e81931592302455e822515a20b0454484e504b910ee558828711c62a2217cc107019a01a450e816113ca01dc06f8d530d0a1a0435286c10d5a03c40988281059e0c344718ab11512350c0da8a74842f0d9c215410f819e3122044c5430a6a043c1c78acf021e2b340448a4d085e150c2e0843b00d228742a285c30a6a16bc0ad8a5d18b218fc24e893505a626aa044c069143a02240aa89e48113150c087853501120e3a024c49d0091043e0348a1d021e057452e8ad30c220d92087c10f159e01a450e8acb093e085a087c069143a0be4565815702ba05845268a5d13ca04540874083807a020a285cac9080713342678c3285f301a450e85b70b820d9c092842b193e085c0348a1d02c22794092836708560f940ab8a4d005a170c2d780b3190628e406782c51362109415c8ab104f2044c0fc8d3b04322a6a10bc15d14b9043e69d80df8436086454d894d14e9020626884cf00560202034c2171562043c06f85c30b5e100c52680cb00d209a413e80e1129a1a5454d868d05f2384450042f9842e037c2e185af00d209f44a68a9b15620c441828a5d02f62af2034c217156201a452e88df00d2297410b8ab10a160be4500450b860e089c55e42f980d229742018a4d0196085c558810f0a16038434a868d050702bc6b740698806293406582171562043c28580e10d2a1ab429d8543099a133c474806915122284151828318a228040bc80ff05f201f40998acf1996255a474ca9b042e0c2c558408b80ee02d4045450b842e2ac426584d104de071c53a4403880629742a18535055e100c0a88a5c8807085c1b2cab1060e0c4455e8a9b044601a4544421791d2085c52e830f1535085e10b85430a6a0544157c153071d0a0e2618ad2842f0abc5708a4d06ca279410b8a9b0806146c1418ad088070abc5708a4d06ca2794065869708060382141c2af15c229341b289e5042e2a6c14184038096362a10bc0b5042e3542141c92b14ba09a42038a750806049c526836513ca0a0c1578ae1004a07fc15e850b015a28041128d5a8a1707ac6a881b31166162c2854403925629740618a4d06ca27941578ae1009e354410b8a9b03fe100a495ca4d06ca27941578ae11aa6085c4748a9a880709342ce8ad286cb29341b2892a850700e4141814115110d961b28a9b12ba032c15786970805257609380bf00560abc35f8111020a2b2c51c8367183225a454481fb14ea08546ab43658056032c157869703fe0d940708111020a2b2c51c836712d10d9626884cb1b9a0d92495ca4d01960abc34b8a5d021a100e0708269080e0d961388a74842f132c268821719b229d2157c6a3055e0d940a042af855e28e406484030d460d9c1ad892b1595100e1578a390d4603242db85c30b7a13342d7840315962674522892b8d122b22201c2af14721a8c095873907ca100c56788f1895a10aa46dc3e50e7116161a585b70b8616f426685af15960d3c4ce88da855f23c455e892b15360abc4f2895d1ab10abe34788f1157a24ac54d82af00c6031408e803f15121b2426584d11b9a29d40d581df1b96))) (q (ReplayFast.packedGroup 6 0x266c4a6836a80e70034034831d0a8614d41c784bb097229a2009c01313ce01cc40180e58242100a039c01313ce275400689d90b6e170426684cf08060f94206807306ba274c1a2873907221a9c34980a913a203940b889d7014301f405040e580d20c742a18535055e067a009c9d50b6e1704195807313a60324072845f0826004c1f6845f00d20c54195800d13b216dc29d85c10b8616bc0db843b13a205ec0b7865708860a5c007401387da274c034800d13b20c7425f801319d1039600689d913d603940be89d081cb01cc4ea80e50162277c4e9804b198a09a41388cdb13b503964f5800d13b212cc1f283eb13d204a410b4073801a27640ae801180d20c741b2400d809e01a405980af01ca00444e881b1044a27b44ee807f13ce0c54272800d13aa0bac4eb80cd00e60b3419a86cf15710b3603f89e707ca0fb41f589eb13d212b41b38d1880e70044059800d13aa013c05789d101ca08944ee81b113da01fc4f384e500e601a418a803d0156170c26685af13a60b341f589e906ce31f44a689e104fa0a8c4ed826f050e2322175c06900fe279c18a80830312274c4f583ed059b365439c400d8166004407281b113da02bc4e8822513ba01fc4f384e500e600f43a1800c80e701a426584cd005e210426a89da801b0034016810f002202cc05780a513a10036059801113ae039405789d1044a27740d889ed00fe279c272803d00d216dc29d85450b86132c266894d13b613540068841044e31244f182cd04ba063c07d865705d6243a006c0110166039405789d1044a27744ed81ab00d206c44f689d3019601fc4f384e5062a0114027802900e6003433486ef0d66063c1998335026611b44f5408187d203ca008c01101ca06c42db85af04d61b7c30a4011815e00440408a0300d203940d88a0b09a2132c6e689f909aa00ac05584cd06ce0c844f9822113f613944218c7d054627fc143890e86430d9c03480af00220204501831501ca06c450584d1099637344fc84d5005602ac01f811f00e207cc4fd84e5087e1b94190443f809e01343708508844301044508c7d054506de025804f087d020603480e5036202bc0088a0b09a2132c6e689f909aa100c1ad884707420e2c504804300d2132c5038487010201b42c789f5140a10bc1ed897a81030684040819680ff0e8c423401180fe0042097c271198901fe01e802b00fe04e462440c780d20c7404984e504f5004601e802b00fe31240728225036213442658dcd008a16dc2e184cd002202a411382210cce211c063818f036e2e7c5368a7714e6003c2728682818f031c03485430b82170c2668a2d01ba28c45198a3b0f4a05840d583151a1a0974220812f0d91211e26684cf1b5906de034866709aa01fc05480e5007a00ac62482250b6e17042e184cb099a16bc087818f01fa110c5cf8403001e06dc5128a17108e287a0dbc07f0b6e2e7c007806909aa00f40158c49018e089413881b6908f211c27289ae836f012c02684cb01c21a5434d86ad0d8635e40db8a49151e001c42381328ccf039403f8227002200f40158c49018e08940d884d109963734025804d14862a4453e8ac5021e289c57a859d0cce038434a867f1b4222cc452466789a2132c6e68dcb0dcd04be0348029099613340d584d50cce04bc4d741b186d206c221fc43f01e5146e18a83308023039403f803d005631242e085c301de0374113851b018e0394112803d009602ac55c80f107ca100c0088289050e2afc557868903fe048c2128ac08023031c5438a8b050a1a245428a8d03fe004228dc0e5044e00f411284d10996373402686a90d9a231428d8303150d146e26884cb1b9a00ac02680ab05120a1c5398aaf035607fc28d8123039a01c4562835b09ca2afa462c6cd060629cc6d08a8691832fdc078443f8d4e1bb419840e5816e17042e188c5118200f403f802b1892245407780e5154205640b080dc81cb02dc46288c1122a00f4015807f1892031c025806911ae0f8450c80e5149624ac1c883a507462a8c54e849d085e0fb421f80f2925702dc03488d707b62a7c1b383e11432049446088c5007a039448a802b0a76151426684cf068a24ac5518193153208dc0ed8307152d24ae54e84450b82150c2208a4b01de16dc22f849d085e0fb42098993097a2aa246bc0b7118a230448a844501de00f4015807f1892150c2e085c30a6a16bc1818a99030e064c52580dd08822a8c21780e90c7e235c16e8980922b28d4181818d1531240e2cb83c291df0d4461348e983ba132c26881c30b4d1d9e6d2867488531d9c0a08a808523132c26682650a3d076e29d8545099a13440fa81db18320a440628914821f00fc0874069885201a2460c0b70166277a3b5c115020e28f23b3c03b00722a2a06fc0df15b11d6e6448d6e8e070334381468385ce09722c2c2031839142e26884cf007a01fc01084b78b82170c0ba816f01b90bae175800e852f0e4423582968877279c1ca89ea87f304e4538426b8b6e16bc30d423b885e0fb467041b1899613342cd875a82830a540a040df95c60fac51f408182720202060c683052d02260d8808907ce0fa451d408995ae0fb451e406d807e035c040406980d201b425e8ad280d301b424d8acb0476297408a80df149a01a451c8585019a030407986ab0e16107a034c069143a0224036802d007e) (q (ReplayFast.packedGroup 6 0x17c016803100c2318c15e878f0ee614041568ba916862e8a14bc79301c7157c071402b85b600aa072c20b05da3302015c24b005e190402e806105be1eec151824d0f72090c1118bef0ace1ea407287ab088e117402e802b0062018c1c78297171d0a8e16f82250f75024e04987af00961eec16f876e81270b6c049878a852f0e7c1e1424b8efa0b4416d824a84ff1e3c393878c84971e8c38687d28447159c015803106ea114c1c7422184160764643421d843a0e3a017c02f0bde017403182fd19662e7c24287250785085e2e585531275067e2a9819e805f08840258849042e1efc4078223105e1e640d9824b0f32017401780610cc2197c126883d10aa117412185f68497012c42487bf00ba00bc03081b3044a2154126824316dd08962af845d01c5088e11082170f7e00b40158457044604fc0b242238096212422b87990366203c02f802d005e00c403181a9107a1d2440e842b082e2cd45b983e116e9088610b87bf10b20b843cc421d86e20f0a10bc79905a21c343f441f98152150464341c7865e2ef20cfc4670e6104be1978c30824301d40568ce51b2503963df87ab08ca1ea2071c65f0c79024e2b285d709c101ce30085d904ae31ca025c5db1c710116020803d0a9614fc11f4013828e099c648400f801a01a42e085c3099613442d7800f002628bc0af815b02a228fc50880dd07c2031c4f980b1008a28d45218dcd1462303c26a8d4c808b004c05881b11469004e006800f0026056c26884cb00e637345298155148e03342e1854518b214d42d781610c7e298c0228069063a13340d888ad012627dc03e804b14be0c540718a6901ca295412581ab04ba0b5c33540e58b3a228445982a281c7132c26689c3032a088c125404b801a012c201884707420f946768a64812713442658dcd00d20c740ad81b1115a170c0aa854518b214d42d781610c7e133411280c700fe092c074825d11ca0b5c4e14073801e004c0aa800d02b6170c2a28c590b82150c0b084410a6a16bc31f8a6300d2132c2688a57016227dc063807f01d201cc1ed8a61038e14d42d7863f14c6294c3a588a7097a29a2039c07314a61d2c42f889f05ae2202039c5b70b86132c2668d43035a24b4152859f049623fa009c00f00560034034801302a205645098a6307c201cc52b80b113ee00f41fc4073801a284c034831d0b86132c26885af1b9a294c13f80e48027004c007802b001a012c0558069063a17042e184cb09a203740638073142627dc06480b114ae0d9c6e681b10442294c4568a5504e2038434e8d7880e717042e180dd0026003c015804b0156150c26584d10b5e04a40af89a3088201cc05884bf06ce10ac1f280931b9a06c41108c0f01c6288c0978a7a81c701a418e84cd0d0207a46248043084e010c03480c907c2343c3d3827114ed024e0348a4b1542286406683e119cd01ce0af80690252031c4f88a0707c212fc1b3842b07ca33a2009c5c3001e004c071815f0b5e13442658dcd181e01a40d8807315ce288453c8ae309aa09c44af407389a2132c6e6806905f2100c0d880731446285469e8a2707b625d2039c069063a132c1ef807315ba29dc0498d4c80e7032403940e3801a012c0348a6114260f7c06480e30d2a0be420186a10d12297a072c27111b206c44564013801a004c52b8a61142602c406489f700fe297c039c3eb00e5004e00785430b82170c0af81511346110406e80c70026048450283eb01c904861f280b1153e100c1f58a9c8027013c09080e501620be400940e581ca280a090c5c1009e16dc195840f002602c44f880c900e62812063c02b09a2133c4714073809e01a41ef8704802701a418e8a9f143220ac55080c9083625e42248972801f00340258069063a004c05a800f05f2100c0398a9d14ae28d4008815d143220ac0648d0e80e701cc00781b10dbe265a039c1b104d6003e0398013016a02b41b38121001e27f403f81290b6e17040be82cc801f004c05680ab00e60484063807f0362282c1b38043080613342678345100628244f9800f054627fc45089fb050e067c1f2804b0b6e17042e185bd0b5e0fe44fa8a2b00ee33840ae842f140d067e03484cb005e085c3e3400f87ca04a402580ab00d214ec26581ff18fa307401789f11c2a27e466284d504d220cc41182bd08ca18ec00740c786ce07e406381ff033e010445082250442307414089f3005e27c44fc82711bc9067e0d88367055e16740cf821c818f07e40d882a311421e9406382eb043b282c50184e513f5031e45085c3099600bc634821d018e16fc3d782ad0f8d08762e18c69005a00bc54886e7156e0a1c3ce41f983620d9c2e184cb099a087414b82a303f20bac017802d108231a43e487b50dce09ee034831d09aa09ec278828714610bae01e81b106ce16dc2d78a950c2e04a41b385b70b82167468083a5059b104c21541f9854601a426584cd13e6282c4fd89ff050e1f2c48787c909aa2a540fc89f8843b01a426584cd044a0884505802f04390a5e1b382af0b3a0a5a157c53b0a8615141e18cb118050a5e0cf8a0c843b210410bc4d513f1067e09481ff0a6a00f46ad8c7d129a0af4180821c82430d9c0398013016a02b400680ab13ee295c09083a507861674534412180fe00340d882250496299c52f8a2f00d20c742db85c109961334532841307da) (ReplayFast.packedGroup 6 0x174a1bfc2d311722484163c2cf10c5099e1bf838080cb11dc68083c300ca0af20a3c267028e0b1a19ec1d9067915c603b81308ad303246b0455d815a354205ac023016a309a296c0cd026514a6110846518c9001e23282210c8e317c3898cbe800b078468186910136001400388c08a4704946c74081819a020209bc0ad026d0cf62c08dc1067a02a417b823f041a0824274802101f62e82218c5e704421c4c2328625088e0f2421885290a5a192c291875c844311943b1864708ca1d8c1108c5e8a1f17c428685d70c2d08862f285e708ca1d8c49f857b0a1e157445e85f10ad215d46f58221088e25442b88c5d0abf2fb44d242218aea17942f384650ec624fc2bd850f0aba22f42af822111f6256c67e81d901fe0bdc14f860f176d088623287630aba24fc2bd850f117a17c42b48deb0bca179c2b884650ec6157449f857b0a1e22f42ba85e50bce08842d085888af71d8c3ab8465089232ea287c76308ca317c287857b0ec611942ba86470e3a17942c7450f8a1e15ec23287630aba1c74488450f88ca1d8c5eb850f0af611943b1855d0a6225b2287c59f050215ec3b184650b5a143c6618bea8b5b167c2bd84650ec620e4323459f8af611943b1855d109a213c042457b81c6157e2bd855f08ca1d8c112859e8b430b3c2ea459f8aba24fc45e8bd70c8e1c744a885e5120231744bb457b888a11943b1893f0eae15ec2cf85bf17ae191c62f85a10a4218d42c785ad12e116fe23287631985167e23287630e3915ee23287630e3a11943b18cc308ca1d8c62f84450ec61d5c23285210af632e4323457b88ca1d8c2ae89a108ca1d8c2ae8911109e15d42df455f88ca1d8c2ae87570b3e157c5eb86470e3a17942bd858f109e20e448885bf810a25b22c7c50f17d6213429888fc8af708942afc7630eae167c2df8465127e157445e85f117ae191c62f871d0bca15a46f5855f0b1e0b3c2bd85d583b2176c62e85d511a9176e46e85d585ee335a2dfc4650aba24fc45e8bd70c8e1c744b885e50b5b244c62e89a48b3f19ec2908d168b1f08942c4c91d11ee3174498455f8ad237ac2af8c63044a15ee47d8571814e24122afc4cd0c62318c10588fd0af6244a2aec57118cd152e5858b0309ca2c322a4c1fb0579150622d80e28a7f0ba41ec452b8bde19421e8c65d07a1146e32e8d4e8a170334098408b816a07842a4808a88db355c13886c30d3603820edc5e9065e15cc236836f07961bcc1cb402b8056076a1fcc02b07f1043e015810e884b00ac212450980561ca20e8c02b03a10c2601583088a0300ac285438180560e0227ac02b1b9113c60158c7689b700ac26d4085805602121b9c02b06e513a60158b4089c300ac6f144a580561c82243c02b0bbd0ede01583b6877700ac1dd43bf80560efa12dc02b04b50b2e01582ca829300ac0a4448580562fea240c02b13dd11ee0158a2a88cf00ac4d8445780561f32229c02b189111060158c18804300ac0104071805601c221fc47b186a0f62078c10901e110ee2308d2e886f17cc722437d8c4e0df2024c0b30091109e2f2852a8837009c397440f893625521ebc5cf188d0f3e2f286f6874b172c497436b8b920daa069cc4d01a5029e24980a685230da4148439f8b9610da188c4690621038608280e084c3161c130437981963582176c34d0a3501861ae806084430bb411043718bb2347213cc5d904f10db62d685af0b6216ac13b436b8c4619f2029c02900a50d8e18b8cf88623113425240e181920382130c26105f608240ea8311047d0d1e2ea8c52868b175431f434186821124223880c86831ffc226882c86730f8406481051a1d0c8e22388108643249c615888a84fb176413e43119bb217ec0c782a8860b00ac19c430180461d9a175c0af0eb50b8618a834d06450b5e0fa812304e60af2166c023015a19b2069c12506c610ac30586030c26034c13b8d09079e368a157c4e906da0e5a151c02b1812166c5e840fd815216241788c24814f00ac2c485fd068213f460180a703ae0de44f780fd0825023e10d808e852f02cc6c5427f84fe2d941828b5e84ff0c44720425986a60c7a125c0b1016a2be2111c10b01e5039601580c5181231f430b40938aba145467b4063805600fc4b3406187f6000c00e834680bf0a146af405d8bde1974240404b960a086c5b740319282068a017c3e116d900b62bb84f4805700b4015802f04b200c4490802a80630b7c16887e4805f00ac2ec8bfc805b00ac016879305a61c343bb402d805e00ac2f087730bce092c319804b0e1a1e2c3bb84c70b9e095401682970f1e2eec3ae8dd304461e0a016c02b0e1a1ddc2f0877300ba092c025878b0b9e00bc293845b0f0d00ae125802f0c4a024c26385cf005600b4018876f0f26017c3b985e705d2094422b87830792374c2e9875d03922eec322827e80bf00ac3b78c63055d017622b8782806300ac018402d805600b4018c2dd0edd00b6015876f00561e4c03182a300560a5c02e8061049a1e3c072802b0496024c2e784c7005e189402f802d0062018415e87730bce0ba412882ad1882383c3af860d0e820f5c5d540e581ca0aba031c5d5054617c4015829700be0174030806319fa0af43fb861b0cc210ac65b83c2854700ac14b809309a60184031851f0f1a00ac3b7802b05460abe1678776854700ac14b80930496))))) (q (q (q (ReplayFast.packedGroup 6 0x7f42e1827903cd01fe034831d0a8614d43b984b9071e1dcc331866100fe22cc2a2853b099a13440f382b301d234e4063823883cf15142e180dd98b217da03fc5b70b5e01fc30c84b902cd01fe2db853b0a8a132c26685af01ba0aec15c807f02ca12e430a814d0362308464683be81bb1cc4034849b005216dc2658535099a13442d7840700fe0594255845b097218540a681b1040630841d883c1108e018c214800f0112110c01e82b71a72079c6f88ae880ff16dc29d85450b5e1dcc331820101ba100c03f82f90283050411c40dd8ee6198c2db85af0972080430785c10b86133c06e81410b1e14ec2a2818d046d163e3b9860f0b82170c33184b9099e03740a085b70b5e080429d858e899f1bdc214849b00d20c7426884cf03d2008401f804111d21daa3b9c5b7099613342d78615029a0ee4610470f8e1e01a23b5c00f0e561c223a0c5c30c9330442fbc85d0bee23420f3c06903ce2a7c3248a188e571dac395470980d200a435d8c2714c2298c38483db08411cc66aa8d6286ff294c4ec837f14cd06ee261861503761862395ca61021628ba01bc039006e28ca0f3c1e703c229b22c4c58914b204245174589820e044c51b4405880a04620f6c1ed0b111ca66fc86368e1f0d341a98ad6829708440a580208ba707942e94655832209fa2ebcb31166e0a2459d42019b960804395451181760e8c2eb437786ee376a286c50d0b7d0dde28883768bbf179c5ff45d786b60f0a28bc4970b261952097c5e9025d0c9e2eb8517064d144e1e587288a130f2c38743f1995e346c20a83f086e7082439842e595ee0b920e9c1d30a26376a19ec5ff0bbe0cf2022c50905e2246c0228372855f0cbc157436b84aa0daa387c36f0e1d19ce2f682550e81110e0cd872d032d05262e085b70b86052422143a98a76100c1d441ed83c607b45bd454d8a9a1134339476f83f6070230dcd3711660806100861a8a9b15344c6476785a235423adc07700fa2bea043c20d010d1d261ac83191ae50a161878303170d03c614280f08e872f1c5aa83eb17811c5e27f8520853f0f2c1b78d3080f7076414f407980f601e438b46cf8bb23482295c3df0a55156e2ad86ce8e63075c11c472f95de2ba42508a688e5315b470c84388e4f227c16889288dcb0aec37245b18b6216e430a42a58bea0a92390c36f0e1e2d2238ec71304411c660578c89199d1c3623a8e070d691c1648c89348def01a41aa834d15b91bce3008c1e8ddf01a4014800f147e00dc08480cd17e51b9e5e08bcf1705194e17a86528afb15f471e44eb888e13aa372c2b900e11b8661687188dab03fc17b8d1a8d9f155c0324673888e26da2a6c44912fd07c60f888428453154c339421f843e08a42a644eb88c613aa364c6b50d6e1a845708ceb01e51a7657082968d17033455c41d182f607421cbc447072d020608a8080859b00d416645d5820a1752072c36701c90abe2b982ae860302cc18045ad820a16b2341c341100220ec22588208d03030c1e1467d8b56381233dc18b04fd19ae5c38b4d050a2e12183c18304ff09fc183452d80fa14b210ccb1519c62bfa10ac21504322bf22a8c5510aaa0192215c12b085519a605780b315f50bae5ac82eb1635199e3338b9488f716bc2e185c108f5199e5bd84e5171505a604b81a702d1001605880048b2b176c2ca43e197222ce41f08b888caf0a246f2463f99c62c6a31dcc3d172918c6637813286ef144c038408786ee021a108c20f028e08422fec5c30b8217f208cc0cf023118962e4843a86930d741a445f790ba26120d7c1c1035e17da279c8ad09e60192301c06913be2a941bf8a6e8bfb037422945f789a2171a0f9c04103e601c22f8c2971609178602080708b2b2d741868b848b2719942f78bdc8a4316542908592860f2e145ae8307170d177e2c18dea8bb70c3c1858b5e852b047414a81008bab032407a40e7821a308c07345d3807623ba06bc0d7020116fe2eb8bf48b5b00dc012866d0b431a8446d842a8b3f09b4719429b853636ea2c7c545047116265be81e1170916161498c78842308440104397879214a2025ca6b00950cb6196839689b7196c26d44258bb213342ff8d2083771314093c12701860c120dcc03d08490136070869b0d0e1b0c0dd81b9009a1b521afc04306be16122bdc369120514e605d803d02560c1229bc6ef0d1514ce0648ab88a570fac064870488ef04a4215440f8b0637721cfc417111611a45f4439b8a6e14cc01e804307510dfe10d84d500c90b1e29c85331bad0a2e2f3828a8183255c060840f135901961bf888905e22fb445c895918c6019445b839b11720b1c2c4439b80ca089445b42c795d62224112847680cb21d403288b90a5622ec2f382e918821d7416e886305a622247008c9b115204b41cf889c80cb2fbc0328889058e2224169892111710196457852b117621d42f382e918821d743378065124222e4493889c80cb14ac45d88750bce0ba4620875f0da6218c66382ad00ca0724457852b1176179c1748c410ec21bd42b6858b041615ec449846b1a0234dc11a839b0176347c5cd439b839208d411b80990b060e6c27288b480cb21d429588bb0bce0ba4620875f0da6218c66381c900ca15ee1058c8680cb162c032452b8a5619642bd8889117232b42c4c2dd10c515ee295865908ef0b4c45c43818792) (ReplayFast.packedGroup 6 0xd9c09c80ab016602bc1008441160a2c6c0fd8b7b02aa06040c38b6f16722d345c382710cad04e609c8b4d03060a1209cc12b027203b40838b91167208545c9849d1b7a068c1f086b50d4214cc1f283ed06c62e2a10ac18b0509083e2d086b4840302bc0ffc1b9163507f61178b7a83ef2ce40aa8b0483e3127423a41ef84da37920f4c7f905a61f420f3c2c10a15078e3b3857083a72c641438b1083a3116426241c3807e21120d8c1b1059224920ddc20b05e637520d8c2d11135039621181a901c906be1e6826715e505362b68e0c829711242d14149853a10120a1c5e50de211bc1e583ee8217042c064873907ba33c20a0c5b30541049e09e8dee821f0b7c44240e588fe1cec2e2860101fe0bdc70e848103aa0aa2006c00d0d9d037e006821e80e7003403940dd801a10da068c00d04ed031e00684008183003415340bf801a171a05cc47111ea1d42045c3150669020e107814a80ff11bc289406d875a1d22034c0ff0de5018e2c1837280630a3c16b402b8b06074a008c1150061003e2f484ec801b01a418e85430a6a00ac1c7802b0a6a0d1400780410022018c308860d01a2010c37b800d098200fc02d8151157611dc34183e5149e1bbc55a4011801e010c01f800d00d21c3c036802b0022056c0a889a315761a0c5718ad9147e14ac5114011802200ae2d7800d17e215142e1815318b20574015406d80c6130c0064063801a01a418e85450b8614d4036863d06ca056c0a8806280db16bc00685450b8614d40a9815d0c72018e62c802b8b86003c02c84d10996070c324400f801e003429a8069063a150c46f800f005614d41a285c3183602fa015c00d0056030c1b38535001e0d1437280be805714d40078345001a030c034831d0056018c036826b04ca0da42bd821d03d2056c0a885fd02ee164a036c0630dbe003400783f900d20c7429d854506ca07a40ad8501028217f2031c00d0b6e16bc30a81270c3100ae007800d0b6e16bc25981ba801f003c006815d0b86306c184845d0bed003e00680c30a6a16bc00783670c221b9431c80be801f003425d80690a7616bc0a9815d02be00ac0e8800f108e1024723814901822b945128adb14a204441ef80cb1a1d003e2db85bd001d00ae2db85430a8a134440584530bfa121425b81790751003e0be817908f500362e18063005602e4031802b001a01b4306807f0082034402186f700d200a4019803f001e162433a86971946352c0218041007e170c26584cd129a09f450d879f0f661edc13d87a5156e15a4513407f8a6a020c1a2800d00fe01b403180c50b3a1c6c2db8cb3112d020e045802b02ae058406383710106119a068c0d103de079454240d1956e078c548408380c600ac1138082818f117404585450b86055c06e408b8056018c2e18535129a09f40458345017f0c242fb408b88ba00ac0318309129a170c13e85f6810735a452d82ff14b101fe00684bd00db018c2db85af005606c430b402b80c600342db85af0c2204ac30981ff00da350c1b380c5005603942788069063a132c266860703e101b603184cb09a2170c03f8063001a04ac60b8cdb0c22184c63185350b5e18e4034831d099628a453f8607119e09c44734063801a018c308898e80c707f4534403788e611bc3f8400d806e0034135829104ca34040fb81b10a8a389a006c4cb00da350c006815500c606bc4cb406380da048c0068b3f056613342688d39010614ec2a281b1047100360458069063a150c29a838f00da350c034831d0996018c30786df001a294c456874b00c9003626684d1011601b42a285c318b2018c01b860f017e0acc69c80e9018e350c2d382690dbe01a418e80d104f200340f4810e801b01a418e8143001a3504014872b0cea0c3c35f8a6f150616946bc40d180d2132c1878a6f15422a7c55284d507b6260a05fc535068a17da031c08b0a6a01b41a280bf1576048c01b85b70b5e18540a6872f04060c141af806301a2205434180de811701b40b08d430116183c26581ae811701b40b08d430a8a170c62c81230b6e14d42d78615029a18e40d8802b15522a4c04581e701d217da045c03900d200a401f80430e561c3c1878a4713b2085404541af835e1b7c11b41e7860a02ec23341af80d2132c1bf406d8402183c03681e7035e04f429a83450e8109e657684a115cd08060d7872f006e132c2db85af0c2a14d431e84d1086a170c6088860835f080413c85b70b5e06ba100c2790c1e08040f3815900d20c74265806d09e509e65348201840216dc2d781af03ce0804307806d02b2132c11bc30f0c0508062db85af0c2a06c40fec30f1551079e0b3838b02c506be2ce861a82d70bd424c40898b3a093203fcdcd182101b6034831d0a6a13440fd8ca4806f170c03f808904d60a4403581fd006e09e459f4037811216bc2db8619097201fc01b806d02d500de044826b052216bc2db8619097207dc0ee849b001e0be401b84030e1e06ba044c5b70b5e02240d889970cc6186a044c08900fe1514041853b099a13440918b3f056634e411c41af8e621c22044c45902d61dcc30784b10cc21cc403f849b00d200a42db85c10b7a132c26684d10b5e01b400782f9080610a437b808903ce07ec0d78d6504d234e447486751b321a5c51080e11479079e03f813d0e8101fe2db85af00fe186413582910cc2)) (q (ReplayFast.packedGroup 6 0x2e4c3358b5907da033407b86a30d5e00345828387171235f40ad8b38801b2d6403b800c8047000c00e8b5d00162d34084838b160a008c5c582ab00de00241c28b89069a0c5401c8b59019a01840568b1b02fa05ec5c98b8707da03c40db86a307221b1c340831f0142057472140a19a0a19f428e85f30c2d01861a6803b03ba002461386a70d1203cc5c683e51a0900e6001800b169a042415581dd02de05c40b98b1b0cd62e4c05682cd072a08f200ec003055606842ca4003970a080c001806f001200742be8d06803b2e140fd820300060e1c31d8b8900962e54033806f00d611045bd8391003a2e2c18a8c45066500765c2820300060e1c0fd806f00ce002400e8b5d075a0e3426f838b172218ec0258b6f004e01ac2208b7b0072077460a83a317262c6c24e80af0d76371c08689a7167210bc028c15516b1012e5ca8355044d000e5c2801d16ba019c037806b08822dec01c8203172a2c14030800300962e4c0c58b5900a20d5c1aa8351171a2e245c583f7027101460ee830080972e1400e8b5d160a02cc0fd8b6f004e019c037806b08822dec01c8203172a07740508b8d00960d541a88b8917160c5c10181fb00de182c6d1404b83ba2e141018b9500ce01bc035844116f600e40fd8b6f004e00745ae8b05016602845c680610006002433a86bb15c212745c8804b16b2060c0ab8b4d0b5a2ce2025cb050096354a001cb5d00a2041c08a810d169a2e3459c819103060a4c0c680cf17262d6408c800316360f945c586670be20e5429b8336814304541ab849f0d75026e1f48b5903122e4a030cb87003a2d7458280b303f62dbc013806700de01ac2208b7b035600e41018b9503ba00245568061169a041c14481cb0cfe1b3433686a906ae0d546af8b8d1712034c59c406183ba019c037806b0882080c0fd8b6f16f606ac013801d16ba2c145c3809b163606045ac8061022a04345c68b39019e17c434286cb0396073414080030ccd01860ee806700de01ac220820303f62dbc5bd81ab004e00745ae8b8701362c6c0c08b5901662e540308685052d018601c86cb0cf233fc0e581cd06ae2e2c14084e300c22e3204dc0b316f600e45ca807501361a4436581cb039a0a0414484e30cce2d340308b8d022a38aa00ec1fb003a05bc0a88b1b160a012c090401d96b2002c5a681fb16de019c037806b08822dec00e8b3908da09c40258de501c2057c144869517222e1c356817f02f62e4c58d842f0a5900765ac8009003a07ec5b7802700ce01bc035844116f606ac01c805902ba056c5c88b05009601dc4e680a10bee0afc2b88e3f0d660c4c34382110aba05ec58d40a184d206d445386bd085a363204fc23b172500760058b4d019a032410e8b5880372ce41a5836706c20d6c5c68b891c862e2c0888315072a0f9c1988cef0dd500365ac8b93085e04ca005c17702ea2c6c0058b3902362e1c0b6817916b22e4c065807d034e0b0409886b10d661a643498379170a02841ca8b8b06b6110411a400b82ee2e1c0a78b5902ea05e458d8b9302ba056c5c88b05085e02b416080d50d661a4c6b74009801600245c6811503522d72004c00b00122d3455681a916ba044c0868b851672033c006800b03522d740898b8500122d340868b39019e1614142400d87fa0fd4068400b88b200245a6849b155a08b45c6811f03522d740058b59030a2e4c0c08b1b015e11d435a868d0306006c06b809f07220e545c583491b0217fc18d800d015609fa00dc009169a002c5ac818303522d741168b8d030a2e4c24d8181163611d435a868d015e258c5c58395013d004e1138b0480170eac24d81a916ba08b45c6800b0e32004c58d400b872208b45c6800b0027108c0048b4d08b208b45c681a9095a2e4c5c8842f003a06345c380bb06ce047c01f81cf0202006c1dd8d4f002609fc18284410cce36fc484859912dd073e0048b4d045a2e3405d818d06ce00fc22b81a904fd00760c683fb1b0200746bb853904fd002e1c88459172208b45c684ad172610bc09681a916ba00245a6849b1636066c03e8475072a1ad45c586ad0cfe0fec1a483430266138c14082990526002c5bd81ed039d08b60d48b5d093611640048b4d082a13140c2818f05d5089e1c38b88843f0634142400983521164004421d829e2ce2024c151160900265ae8049095a08745c68009171108760248b5d020e2e4424d84ad171a0f6c10e8b1b015e068c35c8707084108760248b5d0403064c142404996ba2e4c262804903322c6c0c382848333041c5c881f10d6e2b840cc8d91160906665c880af02aa2ce46de838707c101265ac80cd16ba2e442568b93085e0664582804900ee18c20ccc4ad01de2ab4085c199032e08b411980c0801300241c38b0480132e442508115001208045ac40099722045425080b303461adc0048b890d6a1a8403b810b169a0334641868907ca2e2c09cc3a106b1042e08a81a30d6a1a340c7809b163500261a983db0011039e5c88b8d0272055459c810b163602bc073410b831206045c98b4d07d2042a073cb8d172204f409c815516720f7425081a11ae2039c5a68269030a13141c6863d119904e65c88b8d0942045458280b303461adc570821d172604e46c88b1a843b2c145c6811517221284100c0b303461adc57081891b2e2c6a09cc181169a0fa436440ab8256) (q (ReplayFast.packedGroup 6 0x440208b19001a2c7413a8b1703be009c134803f1622041c0218b25000205840aa8b2b16260e1c591834d00a600a420d8679088e0b4435880d4802306845078669016e05540018383071a037c37f400d808200fc58881d300220074011800d161d008e018802315f60044020803f03a62c440848043164a053c0ae8b1316561d6c01d80cd165a03d435186af03ce05fc590403182b6008e1868b14803b09a400b805919462c3c137801b83822c5a009cca3161d00460218b25007e2c441f58b2700b6015c1f283ed11e22cb2006c9470ba9002e1ef8613164d002610d82710099000e0058b5d00122c6c0098b4d00062e3400d8b05016600345ac818901ce2e4c24f83e9070a2e241a98010801b002c5ae801b160a1a74006401b80122c6c00d83e500062e340098b4d07d22e4c1f58b8b074e2e2400686c70716366c5c8831307b6096200dc01b0d561c2c0018b8d00162d740098b4d020e0e1c1c58b8917220d4c250841e8037004c5a6800b16ba1ce4345805116710036351801d170e004c5a6800d05122dec00d800916362ab41158231018100360018b8d00162d740098b4d020e002458d800d013603da00ec003171a004c5a680091636002c5ae818703262d640408b928037002c5ae8b0501661adc0018b8d00262d3408380091636068c24f82011725000e0098b4d00122c6c00181b9024a04ac59c8b850036017c6af8b87050e07f200dc013169a2ce40648b850d461a5c6b0401380162d74004821f163500260058b5d00262d640118183169a007405780090062055c0ac8b39160a01d41b3801b08560f942998e330d460b6c3d8403180162d740098b590046060c5a6818b03322e4a011c00b050a2d7200ec01316b2002c5ae801d042a2e4a00ec00b16ba2e3408a849f00262d640738159026e2c12009c12d00162d7404c8aab154e0a0c348868f0d321a94357801d0392008c5a68195020e1a2c00682e30bda004c59c8cf31bc20e0429640138026006e00d8b848027002c5ae82830d221a940118b4d001a0a0434583e5019a041c0968099032e0074346868f0d5e2b8405780350026176413a8b6f004e078c0188613160a2e5402581eb0cd900c65c6868917162eb46db4023803a002c5ae82830d1a1ad45568023007206445c9801b170a00c40308b8d022a0122030c0cf06da036c14d80be8093127c23a403980460074005812d0132066c13f8149019e2ab4018829507fe13bc05f4023803a002c5ae82830d221a6459c810d1bc209a4011827f023a361a011c00b16ba0a0c59c810d0d221a646f08269003a000c14c872d170a35ec5b781ad0a1e303200ec00b16ba0a0c34786af0d221a6403e801d167204340658de1059e04c200ec099046a0bdc5bd800b16ba0a0c34786af0d221b0403e80af00362e14009827304d2176413a8b6f036a00745a680cd05a204c200ec00b16ba2ab408c819107ca031c06e8b9317162e3424f834f0021006e005830d16b9004e0918003057900360838cd08017004c5c9817d02fe08d4020800309ea00340058b4d06ce2e341f5835b171500360058b4d00262e4c0b98b59019a00345c682230d4e1a4c351869702fa2c6c4a18061160900360098b9302fe05f40064013800600745c6812903fe00745c6800b169a000c00983ed1716010c1ae84f4802700745c68367000613d400d800b169a2d64066801d171a00240218b8b072a004c353873900722ce45c280230855004e34986ed1b0a0bb400940238016010c22f867d00362d64004815d172204d421787f110420e6c31b8340801b04a400180c306ce003200ec01d16b2006e0a781a5003500760058b4d07d2033411186a315c21a5c3578061160a01dc024813102f62c6c168855c803705c40b78b1b00162d340018b390192030c00d800d8bc208d2001c01d00162d340068b5900060aac0b8814f0cd607bc59c401d80060aac2ca400d801a000c033806f0012008c00e8b5d00162d34084806b02b605745828b9100ee023418c806d0a4635d428883910c7d02361f283f719c210bc5c9406b80122ce468283e50b3d008e00182ab00462d3400585948047000c5c682ab0b2a033408b806b0d4603cc07883e9004501ae57086970d5e01845828d91163605ec024406182be056c5c88ccd1671008e0118b8680932e1c0058b4d00ee079a01dc077047500e60058b4d021203c40798b8707da008e0bf8b92801b2e2c00182ab004600340058039060e2d6201cc00b16ba000c0898b910556077401c803b093a19545c9403b80162d740468b05044e00a601d8029069a1aea01cc00b16ba02bc58d818d04fd00360118b911716000c5568b4d021200345ae803916b201245c9849d011a042c582404980060aac5c88b4d02122d7401c8b5900922c6c0c9827e80932d340ee80af00921a2c71a8c830d46111c5708053052e004a024cb4d00120f941f58d05171900e65a68003055600e433d8b9280732d74073800302120aac1f680391636061c13f4039972201ac0378009015e07c410786c903ed00360018b4d02122e2c155800d163600e45ac817102e619ac5c983ed072a03dc35386931b0a012201cc00d16362d340118b911716000c066807d007205fc5c380f10d461abc0f34039963601f40018b4d0212027a006c003169a04240118b9117160aac0be817b02de) (ReplayFast.packedGroup 6 0x118420b8bc5004a117442d405d8066371a029c01d0032015402d83c30cbe014c42d4033803a1e6c00c801d0066197c16f885a80670074025845f107e009442d892108ba159c3e083470fd60b543cd4025803a215c2b5855300c20094425805d126d00962a986230ad6132400e876d00860104019803d004a20441c38385089a249c2a587550eae01e438a86710b221634251824b0a06141420c8cde80c3007442b855309fe163402ec7370cde249c408404b80aa010c02d8851009600b41c883c28093010c020859709f1007600c865d0cb6015402d83c3003a1934017401980ba353c00c402f808200f402c8d370469006602e8057002a006402d88110092116c71d8c290f8203b4194884b0ef61e6c0d985410f36015402c8857049a090c5b5802f1665012602e806108be0ee41d587fb08f20122030c85b10220174021803d000200ec418844b075611643fd8bc1072a2f3202ec05500b6018402e844500ce0f0c22a845d070a0ef41da85790c9e117c392857f091605ac29e81e900d601b4410883507ae06c2036c06d00de0f5c2758417102d01be3fe8807100a1f543e283cb0bd20daa036c0430ffe209c40987f1082e071a033c49700390176253805d00aa016c1e180670ff201ae2bf884f0086010401f853d076a1f3c40d832f16fe2d4414482fd1761019e02a805b01c60f0a02ec05500b601ac2bf805d106e015402d8815094e0f0c3f98067082a2f4c0ed806c80cf010c02e88150afe20dc25387f3065e2f0401f8b510bd22ef41f48bc300ce13fc157836f00db123c410406780862ef43168015036217bc30e85b107ba03445a5405d8afe019c036848b0ffa11345e384190bde129c0218bc1178e0d3c0208b831032139427386e709921da4311803d00020154019805b07861fbc06c858b12ca0e4c001881700ba02c40f082490aae10f4109875480db015402d806b89220ed41e140678c660f9424580671bfa0d02033c043007e1d0a030c83f00ce216c036881100c201ac40f4061902201b441f80611062019c42d84490082016402d806f00ee212c63d874d18c230ec3fd8c55075a147a03bc83f00c220c4033885b089201b403784ff1022172c0218bc1007e2d540208b83007a000403b8bc709d6184c02585151756139c42b8109050e00146214077907e0184418806710b61124036806f00aa016c20a81c30a2a124c1e1406f808601046da86e710a101b603b807d0f82019c42d883f10ae0e142a988111a2e1d540368715194e01bc27f8e3710a101f641f80611062019c42d84490b9a01b4037885100ee215c1c28e1b0aa615ac3aa87150b1a13fc012407780da01dc1c2802480ef1454036406f870a0e24286406d907e0184418806710b61124425855718f61d543a6871518c2204461d87fb075a215c49b804a80cf0184418883f0646117400b80590bba30a43cd81c10f82212c0d98b7880c3019c1d6806110ad01ae20b844d09162f1a033c05500b60f0c2b0837508aa20fc64a813f103e1ca4408848b0e7e216a030c05500b209343cd82430005017e4a2882880bb010c63d8bc1102e1fd4421405385be1e6a028c25f0e9d01361698bd902961f6201ac65d0069012e02180410ff621442c08c9c8093215c42d8831042e204201dc03d007e06a47184039808600fc6d94035889e2042018c2b3054900a602180410aee3702012c5650b7d006e02e801a8047176412d80be803b00f402184a880370bf428b4013892e1c42008c48d1b8d00365b08151160d002604a808680030034169800d05be00240088b15000205446558778801b004458a80010012057c2ee8151001a32ac3f3400d85a2004458a80010012057c2ee87968013004458a800102b62c3c0208b19007e2c44004846d162e016400b81c08013004458a800102b62c3c0068b1d002e1dbc58b89cd04e20b7c3de400180222c54000814f16261d6c57d800d163a010458c800904d209d40478b168013328c000cafb001a2c740218b2500822c6401f8b1100ae005c5878013162e0024000877b038a302c59784e50a9213ec3db82dd109d000600c805b06522c3c01f8b1104d2038434d871f00822c640098b17020a004458a8043164a016400084d309b22cbc0f284e506a202d428380030017162c3ef400995f6004458a800904d2002a004c03f1622010458c8013162e00243bd400b80862c94591834d007e2c4408280e10d2a1a7c374870b00162c9c1f583df0839002e0218b25007e2c4408280c9097e343c0218b25069a003458e80411632002c2458b2f07ca13940454013843611b2004c03f1622005c02c84d30012006a008c01700b2004400d801d16460e1c0208b19002200fc5888afb043611b4009401d80822c640ef803f1622041c0218b2500020d3400e8afb0cd2086c2a3401d803a2c3c0088ca2803b00fc588804300462c92008c043164a00fc5888011161e0074012866880470e2c0114025870e0e2c591802386722caa00ec269007e2c440088b0f01c21a6c3718025020e003458e8043164a010458c80190ba62cbc00e8b1719ea2c8c01184d300160b82011c0170c110076134803f1622004458780e10d361b0c012810700862c940208b190002077c4698c2715f60d341c38b22802309a40068b1d00822c6413a8b170022007457d821b11a61b043428090803b)))) (q (q (ReplayFast.packedGroup 6 0x1c443c8013011101c6009886b17da21bc43d80290ab601c42e4843b0e8e21c2045c08b002221aa045c86d17da21ec58087630ce211a4412408990d62fb443d886d033e37ea03bcbed00ed021e5f685f6810b1c7461d401785ee10440ea801702760294470408381021912024c41700921d7a030c3c70b9e018202cc0811775011e023802f00b21c12040c56d00fb1d8438a8e0c80f704ec03cc0a50011006e2538659003501de39382d305be220203ac0e902c501c603282c905a223ca037c42300d5009e0138c9317aa08241068263094901b637c86fb17b61d4c638406b835211fc0e8406789fa323c27b40618c5219ca02fc2bf05c9009e17b802680ab095c02a405d8352049a02dc5ab028101662328916809f1284641804f0e05009e2c181d917aa324c11f833f014a009a02bc5f3192d01562128cfd17aa324c19e831b191d014e1ea8014807b051c01e4045827a0112028c5ab1b51013661d8d491969012e67e860f00f5012637e812e807f04fc01f40438a3206fc67b40238592248c16888988003000401140418002039201fc001035d00f60008082807700041bb403980021b9201bc001014d00d600082a28067000427a402f80020212014c00109b5009e00084e8804b000427040218002121a00ec001076d006600082ca802f0004240401580020082006c00100e1001623286e1094500060028001002a0004002800d002e007440d87fd003200f401f845f096611e40ca848310260b8c3f785750675005e002847f007a00140008043007e102c25f8196801b005c00e800508f200641dc800d1012017c429400d802e007400284790032003458087610e2a15d470687970efe25143c2401d97de001200bc001007a00fc0cb8019001a11cc00284bf0986010c01f8bc916ae2f0a006c0050002003400ac1a91c59003600283ab000a12c400680190fda1fc44a289cd0ff100360028001007a00fc0d48dae800b005c22e800d000a009c16487c2800b005c000800d004a005400e82d1124200643c48771086200141bd8784803b0b443bf4015803a005417887d4802b007400b8921002a0bc43d0401585920ab400e8001002e0034012805900ae248415e801501da00643ed83c508622cf43ec838718d6059200ec001002e0034012805900ae248415e801501da010401f8759005200743d087d5078a0ab45cb85d707ba2e6200ec01712420072014c01700021d6400687c3004f0b443ba402580320b8c17482e70eb21f0a006c2f7002e00340024017802e0004012856f0fcd009663f801785a6009c01280590066006400b82dd0f6e1e843cf8029005e0ba462b87b30382024a017c0550082016c07e83c2804f0154021805b005a00bc0134033804a17d416982dd0f420bbc028402f8b020f0a014c7ad089a1e9a013c04300823272012c02519023214012ccab00032fb4000400580aa016c01740018002001401281450d0500960128005000212bc3f34025803a24840028c7f004a0b643c44025800231fc22482d9027e1e12002cbef000a0004021803f004a009c6d9881a804f009c22580390ff9009e021803f1b6600ec4094025827a001401d8019025a0eac01b8024800b04b400c845f090604fc09e847f004e0014012c02905ce0b4c41680250ff100a63ec829f0fa1009e0c584b1058e1f82012c50907b1007616782d10ee1001600e87d6800300040128479000a04f401987d8800b000401284ab0962120c0c5813d08fe0064002801905ce2eda012c13d027e00040968019004e012c01280490fb1009622f80250fce08a42d1804d0fc62f9412e80290f85009617382d304420094389881b092600d2025c7db05a620ea013c0270002015402d8493005f08941e14027800200640c5813f0c821264006c3ad005d000600081a1029e054c0138171008600f401f800d168a2ed45a78baf163e01d405680c9020a0fb41ca89a90139009e00c813f027a0b8c021804105d20b9c3e187d903f230dc002c7d109ae1f5a000c12d0032010c01f89b5027e04f41718001078a1f6420587d70bca0f2c1e785a90a5215b43e887db07621f8a000c9b5027e04b4000845d05c60064021803f0092012c25a840b004a0072000c9b505c600640008005004e012c0244035991600d2013c0050032010c01f80491b66009a024c2d31059009e315801c800b2fbc36d8765003200144108645104e009c49f8bcd009220a2013c04108d611a43f88c551025001636d87650db21c4c020862b1916001423288150fe631543228836800b1b6c3b286d90e2610ca000c9b505c6006402a8041007a00fc02c80330002012c029802700ba2e045a98b2916ce041c0028089171d017600c847108ca1fcc1cd82cf19f61eb2013c05300321774614877b004e119416787ac804f010c020803d007e01645c08b5316522efc5b38b77020e02bc01381ab000a19dc5c78bcb0b3634da029c0190bce0954161852f18ea11c423287f307360d12025c2e305a620ec1cb880c80670b443c24001893600cc00c803d007e00045b48bcd16aa02bc23881070e1900d616987f880670064021803f097a102c01282d10f0100962f28e08803b0b4c40d4019803200d4012801d107e01741918830804b007402983ad0066006401284891315009600e881100a60eb402e8831009600cc41f881f0916) (q (ReplayFast.packedGroup 6 0x1842138065025a01e4010400d811e0b8c05d82f7000e34d43ae875f0da609542f382410ada18a418581a9051607243628071079201742e78065001e04b422c800c801f179c007873d01420814713400d82ce03ac2b2832702d2003202ec3c91ba617ac263809b081e0192022c2f7000d0026022800880b7162c08340578b16015a028c58b0209013e2c588b2805b00b4004404b87720022012c025001100ee2c580bc806f14c400440318e4a002200fc58b01c9006e2c58bd080330eb4004400f88e21c82004c0290212002463180c70036036c00c80af001e125424980bf0182179c5ff8092801f002400d800f17be0392007c00918c6031c0078653003e02fa00dc0a30166002400d84230cba02fc25c800f003202bc1f2847f18c60bc40638be50bce0ba43af8bb515862ecc3698d11035204f40688b6316b6094465e837d009d005e23f81a905ee005a00fc2e905e22ee2007c019015e002400780c108e2118c05f803701b5006e0378008801f006c05f8019075603d2004c109027a01740638031017e00241e880da801300c405f80091bfa02ba004c05d018e00c405f85fb0ca200c405f801b0182017406382fb0abe11841e5862d0012346c66b805501de072400788ea801301e40048031017e01740638dd9022e02cc00d80c106de0bec2af84610796189c00f818f00960144475401f806202fc2c3805d018e098400d80c105f6065407780f901f6007c47581d90076031411a401f80ba031c2af85e90ae6003c00f81c90c0a016a004c031017e01740638dd905f605e40be804b11d60024028c0690c0a0142034c031017e006c06085730abe17a402e80c704c210b408b80b306de0bec1e586270bf6007c13182a903920404088401f81a2094c04a8207002a007c06185d101f900c62af810d08d201a4320849b01ca00c402e80c7022a02bc24682f71771045602e80c70c82043424d8c5b0abe179423480690c8e1d7c37e80e507960bdc1f88086821b017406382f701b62f8c018c0690abe1794060857508e6192c08a875f0dfa045c059810d0061045e02e8c5b018d01a602e82e700d104560e4855f00ba031c21f81d911d500c602e80c70abe0b3c068825701260f1c1f980ef0061043602e80c70abe0cac1978bd511d503f6263855880bb042402e80bf012a32b416d80d080bb042410582f100ba157c00c80af08de19042f680e505d2191c5dc875f09321b4c07e81c90c42312c068405d8abe0064057846f021217b40d4813d00ba0bc46558c910182034412785bb0aea14fc1b782ad05d21d843af86f50da6331c14681c901de065404c839d06560cbc6ef88ea80330064084c0b301470b4404a400f865e15cc007406d8bca037a034c0c718b602ca00bc25700d203fc3008411002e07d4158819d0826103405184f0807b38840b2402f8592021a006c043001900a616482df05a600bc44386c505a60b7c036888d00ee172c01488910aa60424086844b128a18d4669874d17b62eec08a402f90ba0b7c169806d111a01dc2a9802911220c844938cd30e9a2f6c5dd803d00e600bc0864115805e00f2036c2d305be01dc0368cd30772221c64a82d305be01b46698029112204242da85e30bce0974298803c80db0b4c16f806d0772221a036c02905a60b7c44885e50b961134234831100da0c0c1f18ca9063a0ef42ad4029822a0b7c169888d022e0b7c16980131bfa221c084887f0cb600a41da855b00ca18944414117822a0b7c16983b91119045616982df022a146c443411580ee0b4c2a982df002621fc1d2819f021236ac6694061898e0182089c46508d20352088c6d10e45043e097825c821b22144408d2910fd042e20b84ea82130b4c087405385720aec00e40018c5e014c00040898112221c16f80ca81130b4c044410797da1f7202bcbed00ad04165f6873280bf2fb402f410197da153207bcbed056903d65f686d681e72fb445340f197da3352076cbed107103a65f6861e81cf2fb457b40e597da1992071cbed11f103865f6890a81bf2fb448340dd97da247a06dcbed137d03665f6893281af2fb449c40d597da2652069cbed136503465f688ec819f2fb448640cd97da26ea065cbed127903265f6894e818f2fb448940c397da271a060cbed12e102fe5f689ce81772fb446340b797da1e5205acbed0f2102ce5f6894a81632fb44b040af97da26da056cbed119502ae5f68864814f2fb445540a597da228a050cbed1129027e5f688b0813b2fb4447409b97da22fa04acbed1185024e5f6898c81232fb44bc408f97da227a046cbed1251022e5f6895281132fb4701407197da2f9a01bc65d08f9001e4368bed006e001c439887b08961b14438403d97da21ec01b800710e61144438844b10d900de5f6800710e621ec038803710d60ecc1d782d310d22dc407e8bd103e500de5f6803710f600f443e807110f2001c43985f9160221c4228886e806f1d743378bed10f601c443c80371c3501c600383b910e500f6003851b10e5001e0038bdf00e1001e044886f000e325443840378b9621b2003c86d17da00dc43c887d08ca21ec224808910de1d145f0875d0bc6001c43b82e3005a0cfc01e82d310d100de5f6887d08ca21ec224808910de17e4435886d17c2178c01b887681132fb443e887b0bca0224045887c811321c42da886c80e3) (ReplayFast.packedGroup 5 0x66c077800b18da00f416283dd07b60e1c5a34001801e004c0148011002a00a40078001006a000c121809f0d8a06a403581d1014e029424180a106de0074691802b013500560078001002600a408181a50036000c1238245048602ec04f80b7016a15b4362806b03a2029c052845f0906385c050876106de1bd403f804310ce0e62007c415000200a4013800f057e0b9c0438039158e005c0178bbb002a033a017c001005200bc040809e805f0afc00a401785ce15b4023802900aa011400b802f01da30fc36280290102029a022c0010052027c04180cc805f0b9c2b6801701da30fc3b0875f0e2a1bf4017814d014a11bc097803387560282017c7610e2a053404d400f8ada00a40008013008e00bc04380cb001e1b1400b80d701b211bc37881430ebe0cac1d586fd17aa043c06e40278052004c013802f0191009e0098029006500060098029004e0afc00080f6802302ec12180350005000601380470052000400882e7093603a449f875d189e1d8438a814d0043028461d80a68023000401382e7057e004c24d801f007202a459082d101e604845db838b1611000600880270052013c01382e70ada0afc009849b008e00a42358bd70ec21c547068045088a1b744a48087004216e41e9807b0002160c0eb8066808b0e7c64a80a4804f004c014802f0192126c04e8087029a1cd45ed888b177603640718073004e0112017c00d005d004e02380290376004c6fe804d01ba035c28d80cb02162f7c06c404d8376146c0448029008e004c029804f1bfa2f7c038804d021615540524053805237f40098047048602840538bdf02160292027c2d10141011e023802e80930b440474047801a01da022c0470ac500360068aea80870dbc196403b8052001c16d80ac806b013c01a861c807300340434015810e003428d81a90052003c02f8b65050a0c340278b9c801f032404e805901c50036014800b80160bf4171800d0ada0bc417b809d01c601f469a400d85e20322005c2fd05c600a400682f7001e007c00185d9006615b416880071a6a1d8438a85910a4214942a7855109fe1cf426e8bf5008604b401d81bd064a002c03a8079002900ce16880ba801f0bf4006801f00520bdc0078391002202a412180bb013e023c00380a70a4e173c0328565064e010c019830f0bb6086404b8038801f090417b82e3001e32546e38949027e117c0c985b907a601e400080630486008605d809f011e0284052809b009224fa007c2430176027c04780070142177c053400d85a200a400686c5014d003602282e300520bf4006808f00a602ec69a87610e2a1d7c1b8871704aa02ec2ec8057014a))) (q (ReplayFast.packedGroup 4 0x884389800b85a20082002c001001e003401482c9002e001400182e7006e02340768bff00320372002c0010016003401482c9000a006400840058002003400b800f04421c04014800b0226001401680370656005400d8c0500910016007802901da012401480170026003c006801b088e105c002401b85a2029200bc0010016003c006802902260b2401180d501ae179417386470ebe1bf4602832b005a034c003832f0161003e014800e8023003c06e80d7010a0232005c0010015003e00782c905a2004200ac5e700d9004e21680f107920242001c0e70022000c02f401180060322007c0030175003600080090111002e09f8024800f000400c400380020bf401840018026000400f86c5008e01442b680290006383439a8bdb1776001c00580e10de2037a005c0290026011c028856d003e1b14706873517b60b4463180d70de20362003c56d1c1a1cd45ed8bbb05a20104071800d0075000e0008013003e12c4362804700a2016c01480a7000611c401940038006029436280a7079206a4003800b0065001e2f38041000d002e1b7856d0c861d843af875d0dea1b4c6278399087202640968197033603bc07f82e30016001c65e80aa80071b1405381a90ada1794378846f0ec21d7c37a86fd075602841b780b9073201fc04c812d032e) (q (ReplayFast.packedGroup 1 0x12c00080090052001c04380050be600fc00180050daa021a001c00d00060044024800d0006003c00880131c5e1d74627800a8027003c00680b10116) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21266 : (runProg 6 (evenMask 217) (s21266,get4 s21266 0) p21266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h64 h78 h79 h86 h87 h96 h102 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s21266 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4564 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1015 68),Z6070,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2230,(R u121 Z3041 121)⟩,⟨⟨(R u65 Z206 65),(R (R Z5105 u86 86) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1341,(R Z6400 u64 64),Z1341,Z1341⟩,Z2435,Z3372⟩,⟨⟨Z543,(R Z5469 u106 106),Z543,Z543⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z6805 u64 64),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,Z2667,Z3722⟩,⟨⟨(R u79 Z742 79),(R Z5766 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u117 Z1917 117),Z7627,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2844 117),(R Z4156 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4624,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1158 87),Z6150,(R u87 Z1158 87),(R u87 Z1158 87)⟩,(R Z2268 u60 60),Z3105⟩,⟨⟨(R (R Z307 u15 15) u23 23),(R (R Z5156 u86 86) u106 106),(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨Z1389,Z6478,Z1389,Z1389⟩,Z2467,Z3422⟩,⟨⟨(R u68 Z583 68),Z5541,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1735 u38 38),(R Z7008 u64 64),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u53 Z2721 53),Z3776⟩,⟨⟨Z758,Z5809,Z758,Z758⟩,⟨(R u104 Z2008 104),Z7708,(R u104 Z2008 104),(R u104 Z2008 104)⟩,(R u57 Z2914 57),Z4260⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4674,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1182,Z6222,Z1182,Z1182⟩,Z2346,Z3211⟩,⟨⟨(R u68 Z377 68),(R Z5186 u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u30 Z1450 30),Z6582,(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2499,Z3491⟩,⟨⟨(R u78 Z631 78),Z5575,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1808,Z7124,Z1808,Z1808⟩,(R u117 Z2745 117),Z3837⟩,⟨⟨(R Z911 u86 86),Z5849,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u104 Z2076 104),(R Z7829 u64 64),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u121 Z2942 121),Z4312⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5081 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1276 121),Z6330,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2402,(R u124 Z3302 124)⟩,⟨⟨(R Z461 u14 14),Z5401,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u30 Z1518 30),(R Z6652 u64 64),(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2611,Z3633⟩,⟨⟨(R u78 Z696 78),Z5730,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z7457,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,(R u117 (R u102 Z2782 102) 117),Z3884⟩,⟨⟨(R u4 Z976 4),Z5986,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2154,Z2999,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4576 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z6090,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,Z2236,(R u124 Z3093 124)⟩,⟨⟨Z228,(R Z5109 u86 86),Z228,Z228⟩,⟨Z1358,Z6418,Z1358,Z1358⟩,Z2439,Z3378⟩,⟨⟨(R u4 Z554 4),Z5483,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1614 32),(R Z6855 u64 64),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R Z2690 u60 60),Z3729⟩,⟨⟨(R u79 Z746 79),(R Z5781 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z7666 u64 64),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,(R u117 (R u87 Z2848 87) 117),(R Z4164 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4636,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1164 87),(R Z6166 u64 64),(R u87 Z1164 87),(R u87 Z1164 87)⟩,(R u124 Z2287 124),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R Z5166 u86 86),(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨Z1393,(R Z6490 u64 64),Z1393,Z1393⟩,Z2481,Z3428⟩,⟨⟨(R u68 Z590 68),(R Z5549 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1762 u106 106),Z7031,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2728 53),Z3789⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z5818,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z2029,Z7728,Z2029,Z2029⟩,(R u57 Z2929 57),Z4282⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4690,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1205 u23 23),Z6242,(R Z1205 u23 23),(R Z1205 u23 23)⟩,Z2351,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z389 1),Z5322,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1497 u94 94),Z6602,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u57 (R u53 Z2518 53) 57),Z3500⟩,⟨⟨(R u79 Z638 79),Z5580,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1816,(R Z7151 u64 64),Z1816,Z1816⟩,(R u117 Z2750 117),Z3866⟩,⟨⟨Z917,Z5859,Z917,Z917⟩,⟨(R u57 Z2089 57),(R Z7847 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2951 57),Z4350⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5088 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1288,(R Z6346 u64 64),Z1288,Z1288⟩,Z2407,Z3323⟩,⟨⟨(R u78 Z472 78),Z5407,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 Z1560 32),(R Z6686 u64 64),(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2634,Z3642⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5741,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z7485 u64 64),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,Z2806,Z3938⟩,⟨⟨(R u4 Z984 4),Z6010,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2196,(R u57 Z3013 57),Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4588 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),Z6102,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2240,(R u124 Z3097 124)⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z5114 u86 86),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1372,Z6442,Z1372,Z1372⟩,Z2444,Z3385⟩,⟨⟨(R u4 Z561 4),Z5501,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1623 32),(R Z6916 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u124 Z2700 124),Z3738⟩,⟨⟨(R u79 Z750 79),(R Z5788 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1977,(R Z7684 u64 64),Z1977,Z1977⟩,(R (R Z2883 u40 40) u64 64),(R Z4181 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4648,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1174 87),Z6178,(R u87 Z1174 87),(R u87 Z1174 87)⟩,Z2316,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z340 4),(R Z5176 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1423,Z6502,Z1423,Z1423⟩,(R u104 Z2488 104),Z3445⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5555,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1787,Z7042,Z1787,Z1787⟩,(R u53 Z2736 53),Z3806⟩,⟨⟨(R u65 Z851 65),Z5826,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z2064 104),(R Z7781 u64 64),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u121 Z2933 121),Z4291⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4708,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u57 Z1239 57),Z6282,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u78 Z2378 78),Z3259⟩,⟨⟨(R u65 Z418 65),Z5338,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z6622,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,(R u121 (R u117 Z2551 117) 121),Z3574⟩,⟨⟨(R u78 Z680 78),(R Z5713 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u4 Z1828 4),(R Z7277 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2754 53),Z3875⟩,⟨⟨(R u87 Z948 87),Z5954,(R u87 Z948 87),(R u87 Z948 87)⟩,(R u121 Z2125 121),(R u57 Z2955 57),Z4380⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5094 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u30 Z1305 30),Z6358,(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2415,Z3337⟩,⟨⟨(R Z514 u15 15),Z5417,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R Z6706 u64 64),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,Z2658,Z3682⟩,⟨⟨(R u79 Z734 79),Z5748,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z7538 u64 64),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,(R u53 Z2817 53),(R Z4128 u86 86)⟩,⟨⟨(R u68 Z999 68),Z6030,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2212,(R u124 (R u121 Z3027 121) 124),Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4604,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u30 Z1090 30),Z6122,(R u30 Z1090 30),(R u30 Z1090 30)⟩,Z2255,(R u124 Z3101 124)⟩,⟨⟨Z281,(R (R Z5149 u86 86) u106 106),Z281,Z281⟩,⟨Z1384,Z6458,Z1384,Z1384⟩,Z2448,Z3415⟩,⟨⟨(R u68 Z574 68),Z5535,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1698 65),(R Z6970 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u124 Z2707 124),Z3758⟩,⟨⟨(R u79 Z754 79),Z5801,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2001 u40 40),Z7701,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2903,(R Z4186 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4666,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1178 87),Z6202,(R u87 Z1178 87),(R u87 Z1178 87)⟩,Z2321,(R Z3206 u94 94)⟩,⟨⟨(R u68 Z366 68),(R Z5181 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u124 Z1435 124),(R Z6530 u64 64),(R u124 Z1435 124),(R u124 Z1435 124)⟩,(R u104 Z2494 104),Z3471⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z5564,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1796,(R Z7117 u64 64),Z1796,Z1796⟩,(R u117 Z2741 117),Z3829⟩,⟨⟨Z889,Z5842,Z889,Z889⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z7795 u64 64),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,(R u121 Z2937 121),Z4298⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4730,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1268 121),Z6306,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u102 (R u78 Z2389 78) 102),(R u124 Z3291 124)⟩,⟨⟨(R u65 Z427 65),(R Z5376 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1509 30),Z6638,(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2602,Z3595⟩,⟨⟨(R u78 Z687 78),Z5719,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u68 Z1848 68),(R Z7342 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2760 53),Z3880⟩,⟨⟨(R u87 Z961 87),Z5970,(R u87 Z961 87),(R u87 Z961 87)⟩,Z2143,(R u124 (R u121 Z2976 121) 124),Z4392⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z5098 u86 86),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1336 u94 94),Z6382,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u79 Z2431 79),Z3353⟩,⟨⟨(R u79 Z525 79),Z5429,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u87 Z1597 87),Z6727,(R u87 Z1597 87),(R u87 Z1597 87)⟩,Z2662,Z3707⟩,⟨⟨(R u79 Z738 79),(R Z5759 u106 106),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u117 Z1909 117),(R Z7563 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2834 117),(R Z4136 u86 86)⟩,⟨⟨(R u68 Z1008 68),Z6046,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2222,(R u121 Z3037 121),Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4567 u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1016 68),Z6074,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2233,(R u124 Z3088 124)⟩,⟨⟨(R u65 Z212 65),(R Z5106 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1346,Z6402,Z1346,Z1346⟩,(R u79 Z2436 79),Z3373⟩,⟨⟨Z546,Z5474,Z546,Z546⟩,⟨(R u32 (R u30 Z1609 30) 32),Z6814,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,Z2672,Z3725⟩,⟨⟨(R u79 Z743 79),(R Z5768 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z7629 u64 64),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u117 (R u87 Z2845 87) 117),(R Z4158 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4626,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z1160 87),Z6154,(R u87 Z1160 87),(R u87 Z1160 87)⟩,(R u124 Z2274 124),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u87 (R u79 Z315 79) 87),(R Z5163 u86 86),(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨Z1390,Z6482,Z1390,Z1390⟩,(R (R Z2475 u40 40) u64 64),Z3424⟩,⟨⟨(R u68 Z586 68),(R Z5543 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1736,(R Z7015 u64 64),Z1736,Z1736⟩,(R u53 Z2724 53),Z3778⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5810,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u104 Z2010 104),Z7710,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u57 Z2917 57),(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4676,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1197 32),Z6226,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2347,(R Z3232 u64 64)⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R Z5188 u86 86),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1473,Z6589,Z1473,Z1473⟩,(R u104 Z2500 104),Z3493⟩,⟨⟨(R u78 Z633 78),Z5576,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1813,Z7126,Z1813,Z1813⟩,(R u117 Z2747 117),Z3839⟩,⟨⟨(R Z913 u86 86),Z5855,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u104 Z2081 104),(R Z7831 u64 64),(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u121 Z2943 121),Z4316⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5082 u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1277 121),Z6334,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2403,(R u124 Z3307 124)⟩,⟨⟨(R Z462 u14 14),Z5402,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1553,Z6674,Z1553,Z1553⟩,Z2613,Z3637⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5731,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u68 Z1859 68),Z7458,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2784 117),Z3885⟩,⟨⟨(R u4 Z978 4),Z5994,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2157,(R u57 Z3010 57),Z4408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4582 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z6094,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,Z2237,(R u124 Z3094 124)⟩,⟨⟨(R Z249 u14 14),(R Z5110 u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1363,Z6422,Z1363,Z1363⟩,(R u79 Z2440 79),Z3380⟩,⟨⟨(R u4 Z555 4),Z5486,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z6865,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,(R Z2692 u60 60),Z3732⟩,⟨⟨(R u79 Z747 79),(R Z5782 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z7672 u64 64),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,Z2859,(R Z4166 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4642,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1167 87),(R Z6168 u64 64),(R u87 Z1167 87),(R u87 Z1167 87)⟩,(R Z2290 u106 106),(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z334,(R Z5170 u86 86),Z334,Z334⟩,⟨Z1394,(R Z6491 u64 64),Z1394,Z1394⟩,(R u104 Z2482 104),Z3430⟩,⟨⟨(R u68 Z592 68),Z5551,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1765,(R Z7033 u64 64),Z1765,Z1765⟩,(R u53 Z2729 53),Z3797⟩,⟨⟨(R u1 Z814 1),Z5821,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z7729 u64 64),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,(R u121 Z2930 121),Z4286⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4692,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1218 87),Z6246,(R u87 Z1218 87),(R u87 Z1218 87)⟩,Z2354,Z3237⟩,⟨⟨(R u1 Z392 1),Z5325,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1498 u94 94),Z6610,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u121 (R u117 Z2538 117) 121),Z3501⟩,⟨⟨(R u79 Z639 79),Z5582,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1818,(R Z7157 u64 64),Z1818,Z1818⟩,(R u117 Z2751 117),Z3868⟩,⟨⟨(R Z938 u23 23),Z5862,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u57 Z2095 57),Z7849,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2952 57),Z4352⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5091 u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u30 Z1299 30),(R Z6348 u64 64),(R u30 Z1299 30),(R u30 Z1299 30)⟩,Z2409,Z3325⟩,⟨⟨(R u78 Z478 78),Z5408,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1566,(R Z6688 u64 64),Z1566,Z1566⟩,Z2635,Z3644⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5742,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u68 Z1864 68),Z7504,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2807 53),Z3954⟩,⟨⟨(R u4 Z986 4),Z6018,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2198,(R u57 Z3014 57),Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4592,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1077,Z6110,Z1077,Z1077⟩,Z2241,(R u124 Z3098 124)⟩,⟨⟨(R u78 Z256 78),(R Z5142 u86 86),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1373,(R Z6446 u64 64),Z1373,Z1373⟩,(R u79 Z2445 79),Z3386⟩,⟨⟨(R u4 Z563 4),Z5504,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1659,(R Z6931 u64 64),Z1659,Z1659⟩,(R u124 Z2701 124),Z3739⟩,⟨⟨(R u79 Z751 79),Z5789,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1990,(R Z7686 u64 64),Z1990,Z1990⟩,(R (R Z2884 u40 40) u64 64),(R Z4182 u86 86)⟩⟩,⟨⟨⟨Z88,Z4650,Z88,Z88⟩,⟨(R u87 Z1175 87),Z6182,(R u87 Z1175 87),(R u87 Z1175 87)⟩,Z2318,Z3158⟩,⟨⟨(R u4 Z345 4),(R Z5177 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u124 Z1424 124),Z6506,(R u124 Z1424 124),(R u124 Z1424 124)⟩,(R u104 Z2489 104),Z3446⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5557,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1788,Z7083,Z1788,Z1788⟩,(R u117 Z2737 117),Z3823⟩,⟨⟨Z882,Z5830,Z882,Z882⟩,⟨(R u104 Z2065 104),Z7788,(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u121 Z2934 121),Z4292⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4716,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 Z1242 57),Z6294,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u102 Z2382 102),Z3260⟩,⟨⟨(R u65 Z421 65),Z5339,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z6626 u64 64),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,Z2560,Z3575⟩,⟨⟨(R u78 Z682 78),(R Z5715 u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u4 Z1833 4),Z7287,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2755 53),Z3876⟩,⟨⟨(R u87 Z950 87),Z5958,(R u87 Z950 87),(R u87 Z950 87)⟩,(R u121 Z2126 121),(R u57 Z2956 57),(R Z4382 u106 106)⟩⟩,⟨⟨⟨Z175,(R Z5095 u86 86),Z175,Z175⟩,⟨Z1317,Z6366,Z1317,Z1317⟩,Z2418,Z3341⟩,⟨⟨(R Z515 u15 15),Z5425,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u87 Z1594 87),(R Z6708 u64 64),(R u87 Z1594 87),(R u87 Z1594 87)⟩,Z2659,Z3683⟩,⟨⟨(R u79 Z735 79),(R Z5753 u106 106),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z7541,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u53 Z2818 53),(R Z4130 u86 86)⟩,⟨⟨(R u68 Z1002 68),Z6034,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2215,(R u124 (R u121 Z3028 121) 124),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1093 30),Z6126,(R u30 Z1093 30),(R u30 Z1093 30)⟩,Z2264,(R u124 Z3102 124)⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R (R Z5150 u86 86) u106 106),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1386,Z6462,Z1386,Z1386⟩,Z2454,Z3417⟩,⟨⟨(R u68 Z577 68),Z5537,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1700 65),(R Z6981 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u124 Z2709 124),Z3759⟩,⟨⟨(R u79 Z755 79),Z5802,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2002 u40 40),Z7703,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u104 Z2904 104),(R Z4188 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4668,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1179 87),Z6206,(R u87 Z1179 87),(R u87 Z1179 87)⟩,Z2342,(R Z3207 u94 94)⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z5182 u86 86),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u124 Z1436 124),(R Z6532 u64 64),(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R u104 Z2495 104),Z3472⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z5567,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1802,Z7119,Z1802,Z1802⟩,(R u117 Z2742 117),Z3830⟩,⟨⟨Z890,Z5845,Z890,Z890⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z7796 u64 64),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,(R u121 Z2938 121),Z4306⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4732,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1270 121),Z6314,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u78 Z2390 78),(R u124 Z3295 124)⟩,⟨⟨(R u65 Z428 65),(R Z5381 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z6642,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,Z2607,Z3596⟩,⟨⟨(R u78 Z689 78),Z5721,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z7367,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,(R u53 Z2762 53),Z3881⟩,⟨⟨Z967,Z5974,Z967,Z967⟩,Z2147,(R u121 Z2977 121),Z4396⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z5100 u86 86),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1337 u94 94),Z6386,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2432,Z3355⟩,⟨⟨(R u79 Z531 79),Z5460,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u79 Z1598 79),(R Z6730 u64 64),(R u79 Z1598 79),(R u79 Z1598 79)⟩,Z2663,Z3710⟩,⟨⟨(R u79 Z739 79),(R Z5762 u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u117 Z1911 117),(R Z7577 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2835 117),(R Z4146 u86 86)⟩,⟨⟨(R u68 Z1010 68),Z6050,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2224,(R u121 Z3038 121),Z4552⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4568 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,Z6082,Z1023,Z1023⟩,Z2234,(R u124 Z3091 124)⟩,⟨⟨(R u65 Z218 65),(R Z5107 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1347,Z6406,Z1347,Z1347⟩,(R u79 Z2437 79),Z3375⟩,⟨⟨(R u4 Z548 4),Z5477,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1611 32),(R Z6828 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2673,Z3726⟩,⟨⟨(R u79 Z744 79),(R Z5769 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z7642 u64 64),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R u117 Z2846 117),(R Z4160 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4628,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z1161 87),Z6158,(R u87 Z1161 87),(R u87 Z1161 87)⟩,(R u124 Z2278 124),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R Z5164 u86 86),(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨Z1391,Z6486,Z1391,Z1391⟩,(R Z2477 u64 64),Z3425⟩,⟨⟨(R u68 Z587 68),(R Z5544 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u102 Z1744 102),(R Z7021 u64 64),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u53 Z2725 53),Z3786⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z5812,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u104 Z2012 104),Z7723,(R u104 Z2012 104),(R u104 Z2012 104)⟩,(R u57 Z2921 57),(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4686,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u32 Z1200 32),(R Z6232 u64 64),(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2348,(R Z3233 u64 64)⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z5189 u86 86),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R Z1495 u94 94),Z6594,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2503,Z3495⟩,⟨⟨(R u78 Z635 78),Z5577,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1814,Z7141,Z1814,Z1814⟩,(R u117 Z2748 117),Z3854⟩,⟨⟨Z914,Z5856,Z914,Z914⟩,⟨Z2083,Z7843,Z2083,Z2083⟩,(R u121 Z2944 121),(R Z4332 u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5086 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1279 121),Z6338,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2404,(R Z3314 u96 96)⟩,⟨⟨Z464,Z5403,Z464,Z464⟩,⟨(R u32 Z1554 32),Z6678,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2623,Z3639⟩,⟨⟨(R u78 Z700 78),Z5736,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u68 Z1860 68),(R Z7460 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 (R u102 Z2785 102) 117),Z3886⟩,⟨⟨(R u4 Z980 4),Z5998,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2189,(R u57 Z3011 57),Z4414⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4584 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z6098 u64 64),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,Z2238,(R u124 Z3095 124)⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z5111 u86 86),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1364,Z6430,Z1364,Z1364⟩,(R u79 Z2442 79),Z3382⟩,⟨⟨(R u4 Z557 4),Z5492,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z6879,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,(R u124 Z2694 124),Z3733⟩,⟨⟨(R u79 Z748 79),(R Z5784 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z7681 u64 64),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R (R Z2880 u40 40) u64 64),(R Z4170 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4644,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1169 87),Z6170,(R u87 Z1169 87),(R u87 Z1169 87)⟩,Z2295,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z335 4),(R Z5171 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1395 32),(R Z6492 u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u104 Z2485 104),Z3441⟩,⟨⟨Z599,Z5552,Z599,Z599⟩,⟨Z1770,(R Z7035 u64 64),Z1770,Z1770⟩,(R u53 Z2731 53),Z3799⟩,⟨⟨(R u65 Z840 65),Z5822,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z7775 u64 64),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u121 Z2931 121),Z4288⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4702,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1234 u86 86) u96 96),Z6262,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,Z2360,Z3247⟩,⟨⟨(R u1 Z398 1),Z5333,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1499,Z6614,Z1499,Z1499⟩,(R u121 (R u117 Z2544 117) 121),Z3505⟩,⟨⟨(R u79 Z640 79),Z5583,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u4 Z1822 4),(R Z7237 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2752 117),Z3873⟩,⟨⟨(R Z940 u23 23),Z5864,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u121 Z2121 121),(R Z7850 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2953 57),Z4362⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5092 u86 86) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u30 Z1300 30),Z6350,(R u30 Z1300 30),(R u30 Z1300 30)⟩,Z2412,Z3327⟩,⟨⟨(R Z490 u106 106),Z5413,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u87 Z1590 87),Z6694,(R u87 Z1590 87),(R u87 Z1590 87)⟩,Z2639,Z3647⟩,⟨⟨(R u79 Z732 79),Z5745,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1871,Z7508,Z1871,Z1871⟩,(R u53 Z2808 53),Z3970⟩,⟨⟨(R u4 Z987 4),Z6022,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2207,(R u57 Z3015 57),(R Z4516 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 Z1087 30),Z6114,(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2242,(R u124 Z3099 124)⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R Z5146 u86 86),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1375,(R Z6448 u64 64),Z1375,Z1375⟩,(R u79 Z2446 79),Z3412⟩,⟨⟨(R u4 Z564 4),Z5508,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u1 Z1663 1),(R Z6945 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u124 Z2703 124),Z3756⟩,⟨⟨(R u79 Z752 79),Z5794,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1995,(R Z7687 u64 64),Z1995,Z1995⟩,(R (R Z2885 u40 40) u64 64),(R Z4183 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4652,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1176 87),Z6186,(R u87 Z1176 87),(R u87 Z1176 87)⟩,Z2319,(R Z3179 u64 64)⟩,⟨⟨(R u4 Z346 4),(R Z5178 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u124 Z1429 124),Z6518,(R u124 Z1429 124),(R u124 Z1429 124)⟩,(R u104 Z2491 104),Z3469⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z5559,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1789,Z7090,Z1789,Z1789⟩,(R u117 Z2738 117),Z3826⟩,⟨⟨Z885,Z5831,Z885,Z885⟩,⟨(R u104 Z2066 104),Z7791,(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u121 Z2935 121),Z4294⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4718,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1248 57),Z6298,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u102 (R u78 Z2383 78) 102),Z3261⟩,⟨⟨(R u65 Z422 65),Z5369,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1505 30),(R Z6628 u64 64),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2576,Z3581⟩,⟨⟨(R u78 Z683 78),Z5717,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u4 Z1834 4),(R Z7289 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2757 53),Z3877⟩,⟨⟨(R u87 Z954 87),Z5962,(R u87 Z954 87),(R u87 Z954 87)⟩,(R u121 Z2128 121),(R u124 (R u121 Z2973 121) 124),(R Z4384 u106 106)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5096 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1328,Z6370,Z1328,Z1328⟩,(R Z2423 u15 15),Z3351⟩,⟨⟨Z517,Z5426,Z517,Z517⟩,⟨(R u79 Z1595 79),(R Z6710 u64 64),(R u79 Z1595 79),(R u79 Z1595 79)⟩,Z2660,Z3684⟩,⟨⟨(R u79 Z736 79),(R Z5755 u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z7557,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R u53 Z2820 53),(R Z4132 u86 86)⟩,⟨⟨(R u68 Z1004 68),Z6038,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2219,(R u124 (R u121 Z3029 121) 124),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4618,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1156 87),Z6138,(R u87 Z1156 87),(R u87 Z1156 87)⟩,(R Z2266 u60 60),(R u124 Z3103 124)⟩,⟨⟨(R Z303 u15 15),(R (R Z5151 u86 86) u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1387,Z6466,Z1387,Z1387⟩,Z2458,Z3418⟩,⟨⟨(R u68 Z580 68),Z5538,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1712,(R Z6991 u64 64),Z1712,Z1712⟩,(R u124 Z2710 124),Z3762⟩,⟨⟨(R u79 Z756 79),Z5805,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z2003,(R Z7704 u64 64),Z2003,Z2003⟩,(R u104 Z2905 104),Z4254⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4670,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1180 87),Z6214,(R u87 Z1180 87),(R u87 Z1180 87)⟩,Z2344,(R Z3208 u94 94)⟩,⟨⟨(R u68 Z372 68),(R Z5183 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1441 u96 96),Z6570,(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R u104 Z2497 104),Z3488⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z5570,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1803,Z7120,Z1803,Z1803⟩,(R u117 Z2743 117),Z3833⟩,⟨⟨Z899,Z5846,Z899,Z899⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z7826 u64 64),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R u121 Z2939 121),Z4308⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5074 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1271 121),Z6318,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u102 (R u78 Z2394 78) 102),(R u124 Z3296 124)⟩,⟨⟨Z436,Z5386,Z436,Z436⟩,⟨(R u32 (R u30 Z1513 30) 32),Z6646,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,Z2608,Z3613⟩,⟨⟨(R u78 Z691 78),Z5724,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u68 Z1853 68),(R Z7433 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2780 117),Z3882⟩,⟨⟨Z970,Z5978,Z970,Z970⟩,Z2149,(R u121 Z2979 121),Z4400⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5101 u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1338,Z6394,Z1338,Z1338⟩,Z2433,Z3357⟩,⟨⟨(R u79 Z532 79),Z5462,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z6779,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,Z2665,Z3719⟩,⟨⟨(R u79 Z740 79),(R Z5763 u106 106),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u117 Z1913 117),(R Z7587 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 (R u87 Z2836 87) 117),(R (R Z4150 u86 86) u106 106)⟩,⟨⟨(R u68 Z1012 68),Z6054,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2225,(R u121 Z3039 121),(R Z4556 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4572 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1032 53),Z6086,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2235,(R u124 Z3092 124)⟩,⟨⟨Z225,(R Z5108 u86 86),Z225,Z225⟩,⟨Z1349,Z6414,Z1349,Z1349⟩,Z2438,Z3376⟩,⟨⟨(R u4 Z551 4),Z5479,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1612 32),Z6852,(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2689,Z3727⟩,⟨⟨(R u79 Z745 79),(R Z5778 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z7659 u64 64),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u117 (R u87 Z2847 87) 117),(R Z4162 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4632,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1163 87),Z6162,(R u87 Z1163 87),(R u87 Z1163 87)⟩,(R u124 Z2285 124),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u79 Z322 79),(R Z5165 u86 86),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1392,(R Z6489 u64 64),Z1392,Z1392⟩,(R (R Z2478 u40 40) u64 64),Z3427⟩,⟨⟨(R u68 Z589 68),(R Z5546 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u102 Z1750 102),(R Z7030 u64 64),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u53 Z2726 53),Z3787⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z5817,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z2021,Z7727,Z2021,Z2021⟩,(R u57 Z2926 57),(R Z4276 u106 106)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4688,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u32 Z1202 32),Z6234,(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2349,(R Z3234 u64 64)⟩,⟨⟨Z387,(R Z5192 u86 86),Z387,Z387⟩,⟨(R Z1496 u94 94),(R Z6600 u64 64),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u57 (R u53 Z2512 53) 57),Z3498⟩,⟨⟨(R u79 Z637 79),Z5579,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1815,Z7149,Z1815,Z1815⟩,(R u117 Z2749 117),Z3861⟩,⟨⟨(R Z915 u86 86),Z5858,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u57 Z2086 57),(R Z7845 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2945 121),Z4346⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5087 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1280 121),Z6342,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2406,Z3319⟩,⟨⟨(R Z466 u14 14),Z5406,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u32 Z1557 32),Z6682,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2632,Z3641⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5737,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z7483,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,(R u117 (R u102 Z2787 102) 117),(R Z3935 u106 106)⟩,⟨⟨(R u4 Z982 4),Z6002,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2194,(R u57 Z3012 57),Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4586 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),(R Z6100 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2239,(R u124 Z3096 124)⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R Z5113 u86 86),(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨Z1369,Z6438,Z1369,Z1369⟩,(R u79 Z2443 79),Z3384⟩,⟨⟨(R u4 Z560 4),Z5494,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z6900 u64 64),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,(R u124 Z2697 124),Z3735⟩,⟨⟨(R u79 Z749 79),(R Z5785 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1975 102),Z7682,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R Z2881 u64 64),(R Z4174 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4646,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z1172 87),Z6174,(R u87 Z1172 87),(R u87 Z1172 87)⟩,Z2299,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z339 4),(R Z5172 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1418 u60 60),Z6498,(R Z1418 u60 60),(R Z1418 u60 60)⟩,Z2486,Z3443⟩,⟨⟨Z619,Z5554,Z619,Z619⟩,⟨Z1782,(R Z7036 u64 64),Z1782,Z1782⟩,(R u53 Z2735 53),Z3803⟩,⟨⟨(R u65 Z845 65),Z5823,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z2061 104),Z7778,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u121 Z2932 121),Z4290⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4704,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1235,Z6278,Z1235,Z1235⟩,(R u102 Z2376 102),Z3258⟩,⟨⟨(R u65 Z415 65),Z5334,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z6618,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3550⟩,⟨⟨(R u78 Z679 78),Z5586,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u4 Z1827 4),Z7261,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2753,Z3874⟩,⟨⟨Z941,Z5871,Z941,Z941⟩,⟨(R u121 Z2123 121),(R Z7851 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2954 57),Z4364⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5093 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1302,Z6354,Z1302,Z1302⟩,Z2413,Z3331⟩,⟨⟨Z493,Z5414,Z493,Z493⟩,⟨(R u79 Z1591 79),(R Z6698 u64 64),(R u79 Z1591 79),(R u79 Z1591 79)⟩,Z2649,Z3651⟩,⟨⟨(R u79 Z733 79),Z5746,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u53 Z1885 53),(R Z7511 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2809 53),(R Z4126 u86 86)⟩,⟨⟨(R u4 Z990 4),(R Z6028 u64 64),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2210,(R u124 (R u121 Z3026 121) 124),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4600,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,Z6118,Z1088,Z1088⟩,Z2243,(R u124 Z3100 124)⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R Z5147 u86 86),(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1381,Z6450,Z1381,Z1381⟩,(R u79 Z2447 79),Z3413⟩,⟨⟨(R u4 Z566 4),Z5534,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1689 65),(R Z6958 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u124 Z2706 124),Z3757⟩,⟨⟨(R u79 Z753 79),Z5795,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1998 u40 40),Z7700,(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u104 Z2902 104),(R Z4184 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4656,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1177 87),Z6190,(R u87 Z1177 87),(R u87 Z1177 87)⟩,Z2320,Z3205⟩,⟨⟨(R u4 Z351 4),(R Z5179 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u124 Z1430 124),Z6526,(R u124 Z1430 124),(R u124 Z1430 124)⟩,Z2492,Z3470⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z5561,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1790,Z7096,Z1790,Z1790⟩,(R u117 Z2740 117),Z3827⟩,⟨⟨Z888,Z5833,Z888,Z888⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z7793 u64 64),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,(R u121 Z2936 121),Z4296⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4720,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1265 121),Z6302,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u78 Z2384 78),Z3263⟩,⟨⟨(R u65 Z424 65),(R Z5374 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1507 30),Z6634,(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2582,Z3591⟩,⟨⟨(R u78 Z685 78),Z5718,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u4 Z1838 4),(R Z7291 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2758 53),Z3878⟩,⟨⟨(R u87 Z956 87),Z5966,(R u87 Z956 87),(R u87 Z956 87)⟩,Z2141,(R u124 (R u121 Z2974 121) 124),Z4388⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5097 u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1330,Z6374,Z1330,Z1330⟩,Z2428,Z3352⟩,⟨⟨(R Z518 u15 15),Z5427,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u87 (R u79 Z1596 79) 87),(R Z6712 u64 64),(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,Z2661,Z3686⟩,⟨⟨(R u79 Z737 79),(R Z5757 u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z7561,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,(R u117 Z2833 117),(R Z4134 u86 86)⟩,⟨⟨(R u68 Z1006 68),Z6042,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2220,(R u121 Z3036 121),Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4620,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 Z1157 87),Z6142,(R u87 Z1157 87),(R u87 Z1157 87)⟩,(R Z2267 u60 60),(R u124 Z3104 124)⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R (R Z5155 u86 86) u106 106),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1388,Z6474,Z1388,Z1388⟩,Z2461,Z3420⟩,⟨⟨(R u68 Z581 68),Z5540,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1734 u38 38),Z7005,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2715,Z3763⟩,⟨⟨(R u79 Z757 79),Z5806,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2005 104),Z7707,(R u104 Z2005 104),(R u104 Z2005 104)⟩,Z2907,Z4256⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4672,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1181 87),Z6218,(R u87 Z1181 87),(R u87 Z1181 87)⟩,Z2345,(R Z3209 u94 94)⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R Z5185 u86 86),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1447,Z6574,Z1447,Z1447⟩,(R u104 Z2498 104),Z3489⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z5572,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1805,Z7123,Z1805,Z1805⟩,(R u117 Z2744 117),Z3835⟩,⟨⟨Z905,Z5848,Z905,Z905⟩,⟨(R u104 Z2073 104),Z7827,(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u121 Z2940 121),Z4310⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5078 u86 86) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1274 121),Z6322,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2401,(R u124 Z3301 124)⟩,⟨⟨Z440,Z5389,Z440,Z440⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z6650 u64 64),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,Z2609,Z3620⟩,⟨⟨(R u78 Z693 78),Z5725,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u68 Z1854 68),(R Z7443 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2781 117),Z3883⟩,⟨⟨(R u4 Z973 4),Z5982,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2151,(R u121 Z2981 121),Z4402⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5104 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1339 u94 94),(R Z6398 u64 64),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u79 Z2434 79),Z3359⟩,⟨⟨(R u79 Z538 79),(R Z5468 u106 106),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z6792 u64 64),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,Z2666,Z3721⟩,⟨⟨(R u79 Z741 79),(R Z5764 u106 106),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u117 Z1914 117),(R Z7617 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2843 117),(R (R Z4152 u86 86) u106 106)⟩,⟨⟨(R u68 Z1013 68),Z6058,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2228,(R u121 Z3040 121),(R Z4560 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21266 ok21266)
