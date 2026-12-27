import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s20020 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 98967589650476) (lf 90119) (lf 90119)) (node (lf 33538124849165) (lf 1153024868095590412) (lf 33538124849165) (lf 33538124849165)) (lf 1108007568621101254) (lf 9445872513900345131196)) (node (node (lf 1187981) (lf 12214452278) (lf 1187981) (lf 1187981)) (node (lf 3691421747) (lf 891813885987192854) (lf 3691421747) (lf 3691421747)) (lf 843875) (lf 3244321)) (node (node (lf 12550627467) (lf 1080987063388209230) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559979) (lf 7674701306558673305632) (lf 105016045559979) (lf 105016045559979)) (lf 1663147) (lf 3391851)) (node (node (lf 125906229469349) (lf 846773493613166640) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416071) (lf 7674737344151785357360) (lf 5436416071) (lf 5436416071)) (lf 2007267) (lf 12214919222))) (node (node (node (lf 1155205) (lf 9298140892434703007788) (lf 1155205) (lf 1155205)) (node (lf 8707655931444491223180) (lf 1153009475066789902) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 9224371956382669815962) (lf 9445881521099734106302)) (node (node (lf 3288473613) (lf 125356808634426) (lf 3288473613) (lf 3288473613)) (node (lf 4094107701) (lf 999913472794427414) (lf 4094107701) (lf 4094107701)) (lf 9003056068993060733092) (lf 3260721)) (node (node (lf 12617777292) (lf 9371972930014716657754) (lf 12617777292) (lf 12617777292)) (node (lf 139100906021045) (lf 1153012775078117412) (lf 139100906021045) (lf 139100906021045)) (lf 2072813) (lf 3187075)) (node (node (lf 127005338427555) (lf 1130512370738184252) (lf 127005338427555) (lf 127005338427555)) (node (lf 15906414733) (lf 7674701319752812838968) (lf 15906414733) (lf 15906414733)) (lf 16980549861) (lf 1089614))) (node (node (node (lf 9740205152083657228294) (lf 119858445107246) (lf 9740205152083657228294) (lf 9740205152083657228294)) (node (lf 97318524477583) (lf 1153025967741452302) (lf 97318524477583) (lf 97318524477583)) (lf 69825364418639) (lf 3514795)) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (node (lf 34638441930775) (lf 1153035864151556122) (lf 34638441930775) (lf 34638441930775)) (lf 62129454227529) (lf 3522875)) (node (node (lf 122058542629006) (lf 140747018821646) (lf 122058542629006) (lf 122058542629006)) (node (lf 12819325111) (lf 1153035864822644772) (lf 12819325111) (lf 12819325111)) (lf 16175194287) (lf 100064484048903)) (node (node (lf 7046832169) (lf 140752723771472) (lf 7046832169) (lf 7046832169)) (node (lf 1712209) (lf 1153043563014766652) (lf 1712209) (lf 1712209)) (lf 16577781975) (lf 16912449543))) (node (node (node (lf 10403029131) (lf 117659824472116) (lf 10403029131) (lf 10403029131)) (node (lf 26941189365777) (lf 936836688792256534) (lf 26941189365777) (lf 26941189365777)) (lf 6510223393) (lf 3178773)) (node (node (lf 466969) (lf 126459138850916) (lf 466969) (lf 466969)) (node (lf 1405154423445192728) (lf 7010555469509138186272) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 909355) (lf 3318163)) (node (node (lf 11208532131) (lf 1130512368859136032) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 8191291208715307974694) (lf 15369543875) (lf 15369543875)) (lf 141303419347153) (lf 837765197128482862)) (node (node (lf 3959808043) (lf 6789122472035066576908) (lf 3959808043) (lf 3959808043)) (node (lf 14698569923) (lf 140751985573968) (lf 14698569923) (lf 14698569923)) (lf 1153056760913395896) (lf 1026940570868416602)))) (node (node (node (node (lf 286731) (lf 11543363628) (lf 286731) (lf 286731)) (node (lf 90673421238059478307602444) (lf 720654007852515342) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 15101272217) (lf 2089087)) (node (node (lf 9961593089371192508422) (lf 126456051843126) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550840499) (lf 1044936275599491094) (lf 12550840499) (lf 12550840499)) (lf 1892579) (lf 3260709)) (node (node (lf 14698111123) (lf 1144052852273938510) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 7674737335355692335136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8389533805) (lf 3375473)) (node (node (lf 8412526037914533249156) (lf 140749300326448) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107553867) (lf 972891880533131312) (lf 6107553867) (lf 6107553867)) (lf 2023635) (lf 981884783385329718))) (node (node (node (lf 122887) (lf 9372080991117006307372) (lf 122887) (lf 122887)) (node (lf 1433647) (lf 6789194530728616263694) (lf 1433647) (lf 1433647)) (lf 1024097) (lf 17249067249)) (node (node (lf 5436219409) (lf 139650460008506) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447603) (lf 1044957166320730134) (lf 103916265447603) (lf 103916265447603)) (lf 108203214782563847118798886) (lf 3473717)) (node (node (lf 12819112079) (lf 9372081023002843512934) (lf 12819112079) (lf 12819112079)) (node (lf 12685058221) (lf 8560081973902582349860) (lf 12685058221) (lf 12685058221)) (lf 7584211047) (lf 3416479)) (node (node (lf 8486285992611741450374) (lf 1044938474623098940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129756332376204) (lf 1153035866164822072) (lf 129756332376204) (lf 129756332376204)) (lf 8523800663) (lf 14630838362))) (node (node (node (lf 1384583) (lf 138550143057966) (lf 1384583) (lf 1384583)) (node (lf 96218744414351) (lf 972891878251429902) (lf 96218744414351) (lf 96218744414351)) (lf 140202833862871) (lf 3227913)) (node (node (lf 12013756563) (lf 139652339056726) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 6789140497428692369440) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 132506789404901) (lf 3547567)) (node (node (lf 158336117121048) (lf 138000520839190) (lf 158336117121048) (lf 158336117121048)) (node (lf 12819292335) (lf 1153018272770555942) (lf 12819292335) (lf 12819292335)) (lf 1144046262788341934) (lf 783720902088310828)) (node (node (lf 12416524455) (lf 140753059471464) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434513) (lf 8560226103384309628990) (lf 62127843434513) (lf 62127843434513)) (lf 17249001657) (lf 117656804573262))) (node (node (node (lf 11476787339) (lf 126455917625396) (lf 11476787339) (lf 11476787339)) (node (lf 11215841098488869093392) (lf 140748226035734) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 123710025179297) (lf 3162391)) (node (node (lf 14564139161) (lf 138553901154406) (lf 14564139161) (lf 14564139161)) (node (lf 12416639145) (lf 972874287273082912) (lf 12416639145) (lf 12416639145)) (lf 1941731) (lf 3375461)) (node (node (lf 12013854883) (lf 846766896543399972) (lf 12013854883) (lf 12013854883)) (node (lf 56630151028807) (lf 8191183127821809025072) (lf 56630151028807) (lf 56630151028807)) (lf 9445818464107210014896) (lf 963865986829303854)) (node (node (lf 11611234443) (lf 1153009474932572172) (lf 11611234443) (lf 11611234443)) (node (lf 52232641372183) (lf 1153049062854688862) (lf 52232641372183) (lf 52232641372183)) (lf 1040507) (lf 1135026961925505114)))) (node (node (node (node (lf 1335429) (lf 125355869110316) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 140747017994254) (lf 97318390243469) (lf 97318390243469)) (lf 12765696389844702937114) (lf 14093884496544365527102)) (node (node (lf 11745222795) (lf 9371927874227233570870) (lf 11745222795) (lf 11745222795)) (node (lf 12282388643) (lf 999902477677985814) (lf 12282388643) (lf 12282388643)) (lf 1603340847951945826) (lf 3391789)) (node (node (lf 12684894363) (lf 9371927891819419615318) (lf 12684894363) (lf 12684894363)) (node (lf 1548349) (lf 8560226086891635212320) (lf 1548349) (lf 1548349)) (lf 8389500973) (lf 3539313)) (node (node (lf 30239724216359) (lf 1022420481854636088) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698504387) (lf 140751985311792) (lf 14698504387) (lf 14698504387)) (lf 2056371) (lf 1135007170716205110))) (node (node (node (lf 1171591) (lf 9297969756748374245422) (lf 1171591) (lf 1171591)) (node (lf 34637770711055) (lf 7674638246268285353998) (lf 34637770711055) (lf 34637770711055)) (lf 53332690034767) (lf 17249050849)) (node (node (lf 14026940559) (lf 14630469710) (lf 14026940559) (lf 14026940559)) (node (lf 846777897163571364) (lf 7674566195271317061658) (lf 846777897163571364) (lf 846777897163571364)) (lf 135805189808295) (lf 3178809)) (node (node (lf 14966546575) (lf 140754333827084) (lf 14966546575) (lf 14966546575)) (node (lf 1135011022429913260) (lf 1153022670682914852) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 8523735143) (lf 3359103)) (node (node (lf 2751782949) (lf 124807858913350) (lf 2751782949) (lf 2751782949)) (node (lf 52232238784583) (lf 118760410677308) (lf 52232238784583) (lf 52232238784583)) (lf 7986667575) (lf 15301910628))) (node (node (node (lf 1253521) (lf 9298140893534214635566) (lf 1253521) (lf 1253521)) (node (lf 131404458745999) (lf 999917874062278670) (lf 131404458745999) (lf 131404458745999)) (lf 14967070935) (lf 3178765)) (node (node (lf 151736094490642) (lf 131956025983066) (lf 151736094490642) (lf 151736094490642)) (node (lf 1107989974287311026) (lf 1153011675298037792) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 15638257833) (lf 3440975)) (node (node (lf 1319065) (lf 124809468690454) (lf 1319065) (lf 1319065)) (node (lf 1144019321196298414) (lf 8560118003799113007142) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 13577312605488510992432) (lf 11543830572)) (node (node (lf 15637749925) (lf 7674485122781442850828) (lf 15637749925) (lf 15637749925)) (node (lf 16175079633) (lf 1044943978355294278) (lf 16175079633) (lf 16175079633)) (lf 16443580633) (lf 981902375571374166))) (node (node (node (lf 7453250302387237781643) (lf 1135006070466002996) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030833297) (lf 891803990382395414) (lf 132503030833297) (lf 132503030833297)) (lf 123709622460577) (lf 3293463)) (node (node (lf 1270046982567772170) (lf 139654889193596) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 833265998702641304) (lf 6936804522011184791584) (lf 833265998702641304) (lf 833265998702641304)) (lf 1958115) (lf 3359079)) (node (node (lf 10773132750418941878306) (lf 140754334023716) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 98531217785703672605851654) (lf 1153024870511509552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9445818463007429755056) (lf 1026916381478387758)) (node (node (lf 12550758563) (lf 6789194529629104635916) (lf 12550758563) (lf 12550758563)) (lf 122610110882003) (lf 2089211) (lf 1135033558995271782)))) (node (node (node (node (lf 1597579) (lf 139649520484396) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 7674566188674247294990) (lf 130303739076749) (lf 130303739076749)) (lf 1126021967331868874) (lf 141304358887615)) (node (node (lf 2214731791) (lf 12482887738) (lf 2214731791) (lf 2214731791)) (node (lf 6863008549520194945170) (lf 122058944790550) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 130307497435301) (lf 3408175)) (node (node (lf 10738679948) (lf 8412724223781565628506) (lf 10738679948) (lf 10738679948)) (node (lf 68723570810925) (lf 1153049058693939232) (lf 68723570810925) (lf 68723570810925)) (lf 16175177901) (lf 3473779)) (node (node (lf 96218610196643) (lf 140754334187576) (lf 96218610196643) (lf 96218610196643)) (node (lf 13624713357) (lf 7010609525898806263864) (lf 13624713357) (lf 13624713357)) (lf 9224480056518695862450) (lf 102259816349703))) (node (node (node (lf 204807) (lf 102266258800686) (lf 204807) (lf 204807)) (node (lf 97318524510375) (lf 7674674275065304383502) (lf 97318524510375) (lf 97318524510375)) (lf 69825498701903) (lf 3195139)) (node (node (lf 11879587985) (lf 16107044942) (lf 11879587985) (lf 11879587985)) (node (lf 1098981675319574692) (lf 1153024869035114522) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 9076870067985174806694) (lf 3359035)) (node (node (lf 122056529363086) (lf 124807724253198) (lf 122056529363086) (lf 122056529363086)) (node (lf 69823216705583) (lf 1153024869706203172) (lf 69823216705583) (lf 69823216705583)) (lf 8523735087) (lf 3473791)) (node (node (lf 3288670245) (lf 17181728964) (lf 3288670245) (lf 3288670245)) (node (lf 52232104501263) (lf 8191291220809935880252) (lf 52232104501263) (lf 52232104501263)) (lf 2023607) (lf 16107217008))) (node (node (node (lf 1006739467) (lf 9372080992216517935150) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 738678302235164694) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1843297) (lf 3162383)) (node (node (lf 204823) (lf 126458870415456) (lf 204823) (lf 204823)) (node (lf 1515577) (lf 8560036935707285307424) (lf 1515577) (lf 1515577)) (lf 1080992019110461608) (lf 3424599)) (node (node (lf 15100813457) (lf 124807724351514) (lf 15100813457) (lf 15100813457)) (node (lf 14161584323) (lf 882809991709835302) (lf 14161584323) (lf 14161584323)) (lf 13577312604388730732592) (lf 1144008871808172039)) (node (node (lf 8560118009301034123428) (lf 999876089398607884) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131956429430928) (lf 999917877820375110) (lf 131956429430928) (lf 131956429430928)) (lf 17248755897) (lf 1144031962157006934))) (node (node (node (lf 147337511043085) (lf 9298194940028278063156) (lf 147337511043085) (lf 147337511043085)) (node (lf 1080961229026328720) (lf 999895880608120854) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1153045214564843680) (lf 3244315)) (node (node (lf 1532059) (lf 1144031961552699470) (lf 1532059) (lf 1532059)) (node (lf 94905178124558541550665770) (lf 1153022670414479392) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1859787) (lf 3211625)) (node (node (lf 125905692565667) (lf 124807724449830) (lf 125905692565667) (lf 125905692565667)) (node (lf 126457193447558) (lf 891820490170613808) (lf 126457193447558) (lf 126457193447558)) (lf 811059) (lf 12080685108)) (node (node (lf 33538393350187) (lf 8191147079233580695564) (lf 33538393350187) (lf 33538393350187)) (lf 135804250415303) (lf 1711436586065690684) (lf 95669054717996))))) (node (node (node (node (node (lf 155655) (lf 8855247897879028072492) (lf 155655) (lf 155655)) (node (lf 90671650296583557193433100) (lf 8191291194421656813580) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1108007568553951430) (lf 1153060609606975676)) (node (node (lf 1417357) (lf 117659958689846) (lf 1417357) (lf 1417357)) (node (lf 3959857203) (lf 936849882931986454) (lf 3959857203) (lf 3959857203)) (lf 811075) (lf 3277089)) (node (node (lf 14698111115) (lf 1135030259721961550) (lf 14698111115) (lf 14698111115)) (node (lf 105016045559963) (lf 8560145022098342395936) (lf 105016045559963) (lf 105016045559963)) (lf 9224444023323630321834) (lf 3457387)) (node (node (lf 125906229502117) (lf 124807724531760) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 8191246178216592326704) (lf 7047028807) (lf 7047028807)) (lf 2007251) (lf 100060793061383))) (node (node (node (lf 1351813) (lf 9371927868729675431980) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488486540) (lf 1153011674090078222) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 794715) (lf 9445881521099733975230)) (node (node (lf 5435957261) (lf 126456320278586) (lf 5435957261) (lf 5435957261)) (node (lf 3825639461) (lf 1044949469739221014) (lf 3825639461) (lf 3825639461)) (lf 9003074083391570215076) (lf 3309873)) (node (node (lf 10805797007) (lf 9372081016405773746266) (lf 10805797007) (lf 10805797007)) (node (lf 12685107373) (lf 6789194542823244169252) (lf 12685107373) (lf 12685107373)) (lf 16980484269) (lf 3219847)) (node (node (lf 127005875298467) (lf 936852083230507068) (lf 127005875298467) (lf 127005875298467)) (node (lf 129756332376260) (lf 8560145035292481929272) (lf 129756332376260) (lf 129756332376260)) (lf 16980549813) (lf 1105998))) (node (node (node (lf 1106053) (lf 123156980039726) (lf 1106053) (lf 1106053)) (node (lf 105015240155279) (lf 140750642855950) (lf 105015240155279) (lf 105015240155279)) (lf 123710025195735) (lf 3383707)) (node (node (lf 188435) (lf 125358687682646) (lf 188435) (lf 188435)) (node (lf 31339772698647) (lf 1153049058291286042) (lf 31339772698647) (lf 31339772698647)) (lf 108807456308923179341512744) (lf 3309885)) (node (node (lf 1318945) (lf 140754333843470) (lf 1318945) (lf 1318945)) (node (lf 140200551866551) (lf 6789194543922755797030) (lf 140200551866551) (lf 140200551866551)) (lf 17114718439) (lf 8926117895)) (node (node (lf 7046897705) (lf 140754334384208) (lf 7046897705) (lf 7046897705)) (node (lf 62127843434569) (lf 1153049060572987452) (lf 62127843434569) (lf 62127843434569)) (lf 16577781943) (lf 16912539772))) (node (node (node (lf 11476770955) (lf 119858847760436) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688749) (lf 118757993480214) (lf 62125695688749) (lf 62125695688749)) (lf 1585320401457250336) (lf 3195157)) (node (node (lf 3825475609) (lf 138553766936676) (lf 3825475609) (lf 3825475609)) (node (lf 1405154423310975000) (lf 882802294725672992) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 811051) (lf 3375457)) (node (node (lf 11476967587) (lf 1130531060557086752) (lf 11476967587) (lf 11476967587)) (node (lf 125357547602052) (lf 1153035864956862502) (lf 125357547602052) (lf 125357547602052)) (lf 132507057660081) (lf 11678031918)) (node (node (lf 11745468587) (lf 7674566187574735667212) (lf 11745468587) (lf 11745468587)) (node (lf 14698569875) (lf 8560289163674697580624) (lf 14698569875) (lf 14698569875)) (lf 1108019664322756792) (lf 1035947770123173978)))) (node (node (node (node (lf 548875) (lf 117659287601196) (lf 548875) (lf 548875)) (node (lf 103915728511147) (lf 792711602964185102) (lf 103915728511147) (lf 103915728511147)) (lf 123159866687640) (lf 14093884496544902529118)) (node (node (lf 81605370723237347941498886) (lf 138550679928886) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148170915) (lf 140749836845078) (lf 12148170915) (lf 12148170915)) (lf 1859779) (lf 3227943)) (node (node (lf 14698111115) (lf 8265123247394833252438) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 8560181050895361425440) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7584194605) (lf 3408241)) (node (node (lf 8412526040113556504708) (lf 140752723509296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 8191291214212866113584) (lf 1663171) (lf 1663171)) (lf 2023603) (lf 1008906381149601846))) (node (node (node (lf 188423) (lf 98967723868206) (lf 188423) (lf 188423)) (node (lf 34637904994343) (lf 7010555459613533536270) (lf 34637904994343) (lf 34637904994343)) (lf 191323345518682) (lf 17249067233)) (node (node (lf 9731956877) (lf 9371954898024021098554) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 140752387293206) (lf 101716973740197) (lf 101716973740197)) (lf 108203214782563297027211302) (lf 3408183)) (node (node (lf 14966595727) (lf 138001326563388) (lf 14966595727) (lf 14966595727)) (node (lf 139100905971885) (lf 1153018272636338212) (lf 139100905971885) (lf 139100905971885)) (lf 8523751535) (lf 3441021)) (node (node (lf 8486322021408760414342) (lf 1130531062436134972) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129755929673868) (lf 882809993186230332) (lf 129755929673868) (lf 129755929673868)) (lf 8523800631) (lf 15033475168))) (node (node (node (lf 1187973) (lf 139649654702126) (lf 1187973) (lf 1187973)) (node (lf 105015105904783) (lf 8191291195521168441358) (lf 105015105904783) (lf 105015105904783)) (lf 15101321431) (lf 3260681)) (node (node (lf 14161240211) (lf 123159932829786) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 6936714450018637217824) (lf 105015642841255) (lf 105015642841255)) (lf 15638257893) (lf 3162439)) (node (node (lf 158336117121040) (lf 103360737280022) (lf 158336117121040) (lf 158336117121040)) (node (lf 140200551833775) (lf 6936804525309719674918) (lf 140200551833775) (lf 140200551833775)) (lf 1974385) (lf 810742499852582956)) (node (node (lf 15637749927) (lf 140754334580840) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192777) (lf 1153035866567475262) (lf 62128917192777) (lf 62128917192777)) (lf 16577667257) (lf 123154362794062))) (node (node (node (lf 13624270987) (lf 131953475846196) (lf 13624270987) (lf 13624270987)) (node (lf 132503030849709) (lf 828752495148040214) (lf 132503030849709) (lf 132503030849709)) (lf 141302345490641) (lf 3211543)) (node (node (lf 1269787) (lf 139653412798566) (lf 1269787) (lf 1269787)) (node (lf 12416639129) (lf 8191147090228696973344) (lf 12416639129) (lf 12416639129)) (lf 2056429) (lf 3391845)) (node (node (lf 8338730055520019054755) (lf 1022420480512458788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 8560118009296671146032) (lf 56630687899719) (lf 56630687899719)) (lf 8892402629997261095088) (lf 981880385204600878)) (node (node (lf 11745452195) (lf 6493992581253686394892) (lf 11745452195) (lf 11745452195)) (lf 65426780905495) (lf 1007707) (lf 1135030260326170720)))) (node (node (node (node (lf 1597573) (lf 126455380754476) (lf 1597573) (lf 1597573)) (node (lf 103915728511117) (lf 1153006176531857422) (lf 103915728511117) (lf 103915728511117)) (lf 122610245066955) (lf 115457101795695841518534718)) (node (node (lf 783705509597364358) (lf 9298167919530025418806) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282388627) (lf 140750105313302) (lf 12282388627) (lf 12282388627)) (lf 13134568226422340206628) (lf 3440941)) (node (node (lf 12684845197) (lf 9371954913417183887446) (lf 12684845197) (lf 12684845197)) (node (lf 33539064504365) (lf 1153035864554209312) (lf 33539064504365) (lf 33539064504365)) (lf 16175177957) (lf 3359091)) (node (node (lf 30239724199971) (lf 124807724597304) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698504331) (lf 8560289146082511536176) (lf 14698504331) (lf 14698504331)) (lf 1859795) (lf 1144014369970962486))) (node (node (node (lf 1368199) (lf 100067235512366) (lf 1368199) (lf 1368199)) (node (lf 91277957943850287122169894) (lf 8191147080333092323342) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 69825498701915) (lf 17248952545)) (node (node (lf 10805715085) (lf 15033172046) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 8560009910810986151962) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9076870068535266394310) (lf 3227961)) (node (node (lf 14966841499) (lf 137998238924814) (lf 14966841499) (lf 14966841499)) (node (lf 1564735) (lf 7010609514903689986084) (lf 1564735) (lf 1564735)) (lf 7449927759) (lf 3383707)) (node (node (lf 3288670247) (lf 15235481796) (lf 3288670247) (lf 3288670247)) (node (lf 44535523106831) (lf 140750643232828) (lf 44535523106831) (lf 44535523106831)) (lf 2089207) (lf 15301927012))) (node (node (node (lf 1384593) (lf 9298167915131978907694) (lf 1384593) (lf 1384593)) (node (lf 7010555477762724118670) (lf 140751985033230) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 17114587355) (lf 3195149)) (node (node (lf 10256632912558071889926) (lf 138553095848026) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1107986675685277862) (lf 6789149504627947126816) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 16175145189) (lf 3457359)) (node (node (lf 1319057) (lf 138003608223766) (lf 1319057) (lf 1319057)) (node (lf 1597507) (lf 1153022670817132582) (lf 1597507) (lf 1597507)) (lf 111225344864161882050265136) (lf 1035922479140667399)) (node (node (lf 12416589993) (lf 1152999579327774732) (lf 12416589993) (lf 12416589993)) (node (lf 15101206673) (lf 1044949475913433168) (lf 15101206673) (lf 15101206673)) (lf 16443449529) (lf 1026938371845161046))) (node (node (node (lf 1155085) (lf 9298122882434240004148) (lf 1155085) (lf 1155085)) (node (lf 797232803100295312) (lf 936839987327189014) (lf 797232803100295312) (lf 797232803100295312)) (lf 141302345441441) (lf 3326231)) (node (node (lf 1270064574753816586) (lf 981902372551442510) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1531963) (lf 7674674284960909033504) (lf 1531963) (lf 1531963)) (lf 2056431) (lf 3408231)) (node (node (lf 10773348923201055662114) (lf 846767996055027750) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 98531217821732469624815622) (lf 7305766433879904206896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1007735) (lf 1035923580867362862)) (node (node (lf 12550758539) (lf 7010555458514021908492) (lf 12550758539) (lf 12550758539)) (lf 119311441748167) (lf 2056411) (lf 1135039056553410672)))) (node (node (node (node (lf 1597587) (lf 1135001672419491884) (lf 1597587) (lf 1597587)) (node (lf 130304812884109) (lf 972865489971970062) (lf 130304812884109) (lf 130304812884109)) (lf 1126021967331868826) (lf 141304358756543)) (node (node (lf 3288473615) (lf 117660227125306) (lf 3288473615) (lf 3288473615)) (node (lf 1482805) (lf 936857579513495574) (lf 1482805) (lf 1482805)) (lf 9003074085041039229124) (lf 3457327)) (node (node (lf 12617777306) (lf 8486511200076538052698) (lf 12617777306) (lf 12617777306)) (node (lf 1423171021246464044) (lf 7010510435711887654948) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 16980484325) (lf 3539315)) (node (node (lf 100617059377319) (lf 107764756799548) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906513093) (lf 7674692312553558081592) (lf 15906513093) (lf 15906513093)) (lf 2072821) (lf 1026922978548154426))) (node (node (node (lf 335879) (lf 8264979110216524578862) (lf 335879) (lf 335879)) (node (lf 105015240155307) (lf 1153022669206519822) (lf 105015240155307) (lf 105015240155307)) (lf 52232909938767) (lf 3260675)) (node (node (lf 14027071633) (lf 16912449614) (lf 14027071633) (lf 14027071633)) (node (lf 1098981675520925860) (lf 7674737332057157451802) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1908841) (lf 3391803)) (node (node (lf 122058542678170) (lf 1130512367651176462) (lf 122058542678170) (lf 122058542678170)) (node (lf 69823216672815) (lf 8560145024297365651492) (lf 69823216672815) (lf 69823216672815)) (lf 7449731119) (lf 3506559)) (node (node (lf 3825541157) (lf 17181925572) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644900102929465414) (lf 8560226102284798001212) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114783975) (lf 16107044871))) (node (node (node (lf 1812045835) (lf 100067638165556) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715618958) (lf 792721498568917014) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 6510338129) (lf 3211535)) (node (node (lf 2214797335) (lf 131956428636256) (lf 2214797335) (lf 2214797335)) (node (lf 31339772813353) (lf 1153012774809681952) (lf 31339772813353) (lf 31339772813353)) (lf 909421) (lf 3473751)) (node (node (lf 15100813465) (lf 846764697520144416) (lf 15100813465) (lf 15100813465)) (node (lf 13624729795) (lf 7674701309857208188966) (lf 13624729795) (lf 13624729795)) (lf 141303419363537) (lf 810743599364210734)) (node (node (lf 1400875) (lf 140746883776524) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 1153043563685855302) (lf 14698602707) (lf 14698602707)) (lf 15638143161) (lf 1008926172224684122))) (node (node (node (lf 11610988683) (lf 9372080995515052818484) (lf 11610988683) (lf 11610988683)) (node (lf 1080961229026295952) (lf 1044931877552914454) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 9445746397715736690848) (lf 3277083)) (node (node (lf 1794203) (lf 1008926169741606990) (lf 1794203) (lf 1794203)) (node (lf 94905178124558541550665754) (lf 7674692299359418548256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1859755) (lf 3260777)) (node (node (lf 125906229436579) (lf 1130512369261789222) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035945575395639430) (lf 999906881227702320) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1666398940256026674) (lf 12080701492)) (node (node (lf 33538393350181) (lf 8560081960708442816524) (lf 33538393350181) (lf 33538393350181)) (lf 999917878962176198) (lf 141304224719037) (lf 8264925065921484406828))))) (node (node (node (node (node (lf 286727) (lf 100067101294636) (lf 286727) (lf 286727)) (node (lf 90673421238059478307651620) (lf 1153035863212032012) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15101272279) (lf 1153060609606910140)) (node (node (lf 1171471) (lf 119858981978166) (lf 1171471) (lf 1171471)) (node (lf 3959873587) (lf 118759604289558) (lf 3959873587) (lf 3959873587)) (lf 811043) (lf 3195173)) (node (node (lf 14698373275) (lf 1144037459110920270) (lf 14698373275) (lf 14698373275)) (node (lf 103916399648923) (lf 936856485370658848) (lf 103916399648923) (lf 103916399648923)) (lf 1941613) (lf 3539307)) (node (node (lf 6641602578041397330052) (lf 1130512369932877872) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047094345) (lf 8560181059691454447664) (lf 7047094345) (lf 7047094345)) (lf 2007219) (lf 100064618463286))) (node (node (node (lf 1613957) (lf 9298167914032467279916) (lf 1613957) (lf 1613957)) (node (lf 8707709974640019669132) (lf 7305658328797149446158) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 8389402715) (lf 9408965512754617893054)) (node (node (lf 3288604689) (lf 131953878499386) (lf 3288604689) (lf 3288604689)) (node (lf 4094074917) (lf 140751447654422) (lf 4094074917) (lf 4094074917)) (lf 57731273252903) (lf 3375413)) (node (node (lf 12819112091) (lf 9298194964217533874272) (lf 12819112091) (lf 12819112091)) (node (lf 139100906021037) (lf 6936768495413189017636) (lf 139100906021037) (lf 139100906021037)) (lf 1941677) (lf 3375485)) (node (node (lf 127005875364007) (lf 118759873077308) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362766885004) (lf 8191291218610912624696) (lf 114362766885004) (lf 114362766885004)) (lf 16443547829) (lf 14362402902))) (node (node (node (lf 1187975) (lf 125356003328046) (lf 1187975) (lf 1187975)) (node (lf 131404458762415) (lf 7674737325460087685134) (lf 131404458762415) (lf 131404458762415)) (lf 140202833862875) (lf 3178761)) (node (node (lf 221203) (lf 126458199326806) (lf 221203) (lf 221203)) (node (lf 34638307581975) (lf 6125057710773940551712) (lf 34638307581975) (lf 34638307581975)) (lf 13282128667113555558440) (lf 3162431)) (node (node (lf 158331889188880) (lf 137999446966294) (lf 158331889188880) (lf 158331889188880)) (node (lf 12819325103) (lf 7674638259462424887334) (lf 12819325103) (lf 12819325103)) (lf 16040911023) (lf 131950321729543)) (node (node (lf 11342766245) (lf 17181925592) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192783) (lf 936856487383924798) (lf 62128917192783) (lf 62128917192783)) (lf 16577650871) (lf 17046741118))) (node (node (node (lf 13624254603) (lf 123157382692916) (lf 13624254603) (lf 13624254603)) (node (lf 62125695672361) (lf 999887084514967574) (lf 62125695672361) (lf 62125695672361)) (lf 123710025179345) (lf 3277077)) (node (node (lf 12416458905) (lf 139653278580836) (lf 12416458905) (lf 12416458905)) (node (lf 101717107974313) (lf 7305703374689027883040) (lf 101717107974313) (lf 101717107974313)) (lf 109412288176133264657432618) (lf 3440993)) (node (node (lf 12013838499) (lf 140754333990944) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 6936804530807277813808) (lf 1630279) (lf 1630279)) (lf 132506789224625) (lf 11678048302)) (node (node (lf 11611234467) (lf 8191075021639542636556) (lf 11611234467) (lf 11611234467)) (node (lf 981902380672499858) (lf 1153043564356943952) (lf 981902380672499858) (lf 981902380672499858)) (lf 2056315) (lf 1080983766396960858)))) (node (node (node (node (lf 286739) (lf 119858310889516) (lf 286739) (lf 286739)) (node (lf 95119232770189) (lf 891790796242731022) (lf 95119232770189) (lf 95119232770189)) (lf 1794139) (lf 14093884496544902529086)) (node (node (lf 9961593105863866925062) (lf 139650191573046) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12148170899) (lf 855787287454646294) (lf 12148170899) (lf 12148170899)) (lf 1859747) (lf 3260711)) (node (node (lf 14698373275) (lf 8412697199984778100822) (lf 14698373275) (lf 14698373275)) (node (lf 9224218816401005428890) (lf 1153030366995988512) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 8389501029) (lf 3457393)) (node (node (lf 8412526040113757855876) (lf 140754334122032) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794251) (lf 8560226095687728234544) (lf 1794251) (lf 1794251)) (lf 2056419) (lf 1035927978913873974))) (node (node (node (lf 319495) (lf 8264952088618760306734) (lf 319495) (lf 319495)) (node (lf 26941189316623) (lf 882802293517713422) (lf 26941189316623) (lf 26941189316623)) (lf 1826911) (lf 141304358904033)) (node (node (lf 10805715087) (lf 9372080998813587701818) (lf 10805715087) (lf 10805715087)) (node (lf 103915996995749) (lf 140753058463766) (lf 103915996995749) (lf 103915996995749)) (lf 128108608413863) (lf 3424567)) (node (node (lf 14966841505) (lf 846753702403866636) (lf 14966841505) (lf 14966841505)) (node (lf 16980091061) (lf 7674674287159932289060) (lf 16980091061) (lf 16980091061)) (lf 7584211023) (lf 3473789)) (node (node (lf 8486322024707362447494) (lf 140750105829436) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 129756332327052) (lf 972881985733640252) (lf 129756332327052) (lf 129756332327052)) (lf 7986798679) (lf 15033171975))) (node (node (node (lf 1253509) (lf 1035923578652573742) (lf 1253509) (lf 1253509)) (node (lf 105015105872015) (lf 8560226076996030562318) (lf 105015105872015) (lf 105015105872015)) (lf 17114603743) (lf 3293449)) (node (node (lf 115460667555987) (lf 125358956118106) (lf 115460667555987) (lf 115460667555987)) (node (lf 855785096552530086) (lf 7674584212968361459744) (lf 855785096552530086) (lf 855785096552530086)) (lf 128108608659625) (lf 3260743)) (node (node (lf 1297089471455625232) (lf 15235317782) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17114325175) (lf 7010591501604692099110) (lf 17114325175) (lf 17114325175)) (lf 62129454063665) (lf 837764097616855084)) (node (node (lf 11879653541) (lf 5903597691702104670220) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192721) (lf 140751985426494) (lf 62128917192721) (lf 62128917192721)) (lf 17248985305) (lf 125353386082382))) (node (node (node (lf 11476885643) (lf 138550545711156) (lf 11476885643) (lf 11476885643)) (node (lf 132503030849681) (lf 999889283538255894) (lf 132503030849681) (lf 132503030849681)) (lf 141302345490593) (lf 3227927)) (node (node (lf 50031738707987) (lf 138554572243056) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416622761) (lf 8560081971703559094304) (lf 12416622761) (lf 12416622761)) (lf 1941707) (lf 3424613)) (node (node (lf 1351717) (lf 1130506871569350692) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 1153022671488221232) (lf 56630687948871) (lf 56630687948871)) (lf 9445818464107209818288) (lf 981880385338818606)) (node (node (lf 12550791339) (lf 1153011673955860492) (lf 12550791339) (lf 12550791339)) (lf 1540295950055694406) (lf 1007675) (lf 1135030260460388448)))) (node (node (node (node (lf 1335431) (lf 131952938975276) (lf 1335431) (lf 1335431)) (node (lf 130304812916909) (lf 6493974567954688507918) (lf 130304812916909) (lf 130304812916909)) (lf 122610245066907) (lf 141304358953183)) (node (node (lf 1187857) (lf 9371954895824997842998) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 936853181466918934) (lf 12550824099) (lf 12550824099)) (lf 1603340847750594596) (lf 3457325)) (node (node (lf 12684894349) (lf 9298194958719975735382) (lf 12684894349) (lf 12684894349)) (node (lf 68723570860085) (lf 8560289137286418513952) (lf 68723570860085) (lf 68723570860085)) (lf 16980517101) (lf 3391859)) (node (node (lf 56628540203047) (lf 1130512370469748792) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027415749) (lf 1153043562209460272) (lf 14027415749) (lf 14027415749)) (lf 1859763) (lf 12483338298))) (node (node (node (lf 1630343) (lf 8264961095818015064110) (lf 1630343) (lf 1630343)) (node (lf 91277957943850287122169870) (lf 8560081961807954444302) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 53332690001999) (lf 1157564759124345056)) (node (node (lf 11879456909) (lf 15301640270) (lf 11879456909) (lf 11879456909)) (node (lf 1098981675520925874) (lf 1153018271965249562) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 9076870068535266394278) (lf 3277113)) (node (node (lf 14966841487) (lf 1130494775464869902) (lf 14966841487) (lf 14966841487)) (node (lf 34638576148527) (lf 7674692301558441803812) (lf 34638576148527) (lf 34638576148527)) (lf 7449927727) (lf 3408255)) (node (node (lf 3825541159) (lf 124809469526110) (lf 3825541159) (lf 3825541159)) (node (lf 52232238784527) (lf 7674737350748855124028) (lf 52232238784527) (lf 52232238784527)) (lf 2023655) (lf 15436128358))) (node (node (node (lf 1384601) (lf 9371954891426951331886) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651750) (lf 1153043559927758862) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 17114587351) (lf 3244301)) (node (node (lf 10256777027746147745798) (lf 139652607492186) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107989974287311014) (lf 7674593220167616217120) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 15638241449) (lf 3342673)) (node (node (lf 1843361) (lf 17181925398) (lf 1843361) (lf 1843361)) (node (lf 13356277955) (lf 7010609516003201613862) (lf 13356277955) (lf 13356277955)) (lf 13577312605488510795824) (lf 1080958476085460999)) (node (node (lf 15637815465) (lf 720652908340887564) (lf 15637815465) (lf 15637815465)) (node (lf 16174948497) (lf 140751448604752) (lf 16174948497) (lf 16174948497)) (lf 17248887001) (lf 1080981567373705302))) (node (node (node (lf 1206988890464952330) (lf 9371927873127721943092) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 1080961229026328744) (lf 999890383049900054) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1013431976446263456) (lf 3162395)) (node (node (lf 1269907) (lf 1026938369496236110) (lf 1269907) (lf 1269907)) (node (lf 34638576115739) (lf 972878685319659552) (lf 34638576115739) (lf 34638576115739)) (lf 1958091) (lf 3424615)) (node (node (lf 10773348927599102173218) (lf 1130506871703568422) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 127008023044291) (lf 7674701315354766327856) (lf 127008023044291) (lf 127008023044291)) (lf 974947) (lf 1135002772669693998)) (node (node (lf 6862972516324592599178) (lf 7305703363693911605260) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 122610110881991) (lf 2056379) (lf 1144046255204073479)))) (node (node (node (node (lf 1597603) (lf 9298122878036193493036) (lf 1597603) (lf 1597603)) (node (lf 6936768500368374268044) (lf 8191075022739054264334) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1126021967331803290) (lf 140203773386943)) (node (node (lf 5435957263) (lf 119859250413626) (lf 5435957263) (lf 5435957263)) (node (lf 3825639475) (lf 999907975236206614) (lf 3825639475) (lf 3825639475)) (lf 9003074085041039229092) (lf 3211569)) (node (node (lf 103364831690892) (lf 9298167939321234718810) (lf 103364831690892) (lf 103364831690892)) (node (lf 103916399665325) (lf 7674593222366639472676) (lf 103916399665325) (lf 103916399665325)) (lf 1941733) (lf 3252619)) (node (node (lf 127005338443943) (lf 124807724630076) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027366541) (lf 8560136028093227171896) (lf 14027366541) (lf 14027366541)) (lf 2007269) (lf 1080966172666970119))) (node (node (node (lf 598023) (lf 11677581358) (lf 598023) (lf 598023)) (node (lf 97318524510351) (lf 7674692289463813898254) (lf 97318524510351) (lf 97318524510351)) (lf 69825364451415) (lf 3416479)) (node (node (lf 14027202705) (lf 17046683726) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 8191291202118238208026) (lf 1499191) (lf 1499191)) (lf 62129454243941) (lf 3440955)) (node (node (lf 999903581619568782) (lf 1130525561790906382) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 1432213954964701230) (lf 1153025969217847332) (lf 1432213954964701230) (lf 1432213954964701230)) (lf 16175194343) (lf 3539327)) (node (node (lf 7046766629) (lf 140754334302278) (lf 7046766629) (lf 7046766629)) (node (lf 100948774286038799349235726) (lf 1153035866433257532) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17114783959) (lf 16107233392))) (node (node (node (lf 1812062219) (lf 102266661453876) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959233624260750) (lf 828750296124751894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6510338081) (lf 3244303)) (node (node (lf 3825410071) (lf 138553498501216) (lf 3825410071) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 6789194540624220913696) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 892971) (lf 3391835)) (node (node (lf 1335331) (lf 855771896774901792) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 1153030367398641702) (lf 14161600707) (lf 14161600707)) (lf 141303419363505) (lf 819750798618968110)) (node (node (lf 3154485291) (lf 6125039685380314759180) (lf 3154485291) (lf 3154485291)) (node (lf 14430134467) (lf 1153049061244076102) (lf 14430134467) (lf 14430134467)) (lf 1153056760913527000) (lf 1008926172358901850))) (node (node (node (lf 1155211) (lf 102266795671606) (lf 1155211) (lf 1155211)) (node (lf 1080961228892078224) (lf 140749299908630) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1153045214162190496) (lf 3178785)) (node (node (lf 12550627475) (lf 1135026961187029070) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 8560136014899087638560) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 2056395) (lf 3309929)) (node (node (lf 99517413531813) (lf 1130525563401519142) (lf 99517413531813) (lf 99517413531813)) (node (lf 126458200121478) (lf 1044942877501489200) (lf 126458200121478) (lf 126458200121478)) (lf 2023669) (lf 837769595174993974)) (node (node (lf 26941055082509) (lf 1153018271025725452) (lf 26941055082509) (lf 26941055082509)) (lf 1108007568621101266) (lf 141304224653501) (lf 8486285994806401679404))))) (node (node (node (node (node (lf 155659) (lf 102266124582956) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651596) (lf 1153049057351761932) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14564384921) (lf 1139548161054703804)) (node (node (lf 9961448974183116652550) (lf 123157516910646) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282405043) (lf 999900278654697494) (lf 12282405043) (lf 12282405043)) (lf 1876195) (lf 3227941)) (node (node (lf 12550627475) (lf 1144040757645852750) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 1044942876427747360) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7584194661) (lf 3285391)) (node (node (lf 8412490009117514285188) (lf 1130525564072607792) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 1153030368069730352) (lf 1663051) (lf 1663051)) (lf 2056439) (lf 963870384875814966))) (node (node (node (lf 1105927) (lf 9298194935630231552044) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 1153012773601722382) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1024091) (lf 17249067261)) (node (node (lf 5436088337) (lf 138550948364346) (lf 5436088337) (lf 5436088337)) (node (lf 11363464596172608782372) (lf 122060286967830) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 108203214782563847118798918) (lf 3424565)) (node (node (lf 14966595739) (lf 9298194966416557129828) (lf 14966595739) (lf 14966595739)) (node (lf 16980091067) (lf 7010555471708161441828) (lf 16980091067) (lf 16980091067)) (lf 1957999) (lf 3391869)) (node (node (lf 6715398561535624495238) (lf 999902478013808700) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1062963874826322060) (lf 8560226100085774745656) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 8523800679) (lf 14630821978))) (node (node (node (lf 1253511) (lf 131953073193006) (lf 1253511) (lf 1253511)) (node (lf 131403519221903) (lf 1153030365788028942) (lf 131403519221903) (lf 131403519221903)) (lf 15101321435) (lf 3211529)) (node (node (lf 1812127763) (lf 138552827412566) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855654) (lf 6493992592248802672672) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 13282160193960214593576) (lf 3350935)) (node (node (lf 1297089471455625232) (lf 137999849668630) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17114325179) (lf 8560081975002093977638) (lf 17114325179) (lf 17114325179)) (lf 17114718383) (lf 139646903238663)) (node (node (lf 11879653543) (lf 140754334498910) (lf 11879653543) (lf 11879653543)) (node (lf 53331750412305) (lf 1153030369009254462) (lf 53331750412305) (lf 53331750412305)) (lf 17249001689) (lf 17046757502))) (node (node (node (lf 10403045515) (lf 125356405981236) (lf 10403045515) (lf 10403045515)) (node (lf 62125695672337) (lf 1044923081459761174) (lf 62125695672337) (lf 62125695672337)) (lf 141302345490649) (lf 3293461)) (node (node (lf 14563942553) (lf 131956831289446) (lf 14563942553) (lf 14563942553)) (node (lf 12416639157) (lf 7674638256163890004000) (lf 12416639157) (lf 12416639157)) (lf 1958125) (lf 3490145)) (node (node (lf 11476983971) (lf 1022418281489170468) (lf 11476983971) (lf 11476983971)) (node (lf 47834058006599) (lf 7674674293757002055728) (lf 47834058006599) (lf 47834058006599)) (lf 9445818464107210014928) (lf 95666571952174)) (node (node (lf 12550774955) (lf 8560009903114404757516) (lf 12550774955) (lf 12550774955)) (node (lf 1761367) (lf 1153049061915164752) (lf 1761367) (lf 1761367)) (lf 1024123) (lf 1135026961791287386)))) (node (node (node (node (lf 9518817198302440800262) (lf 123156845821996) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 103915728511141) (lf 999877188910235662) (lf 103915728511141) (lf 103915728511141)) (lf 6376087579) (lf 14093884496544902398014)) (node (node (lf 11745239183) (lf 8486466144289054965814) (lf 11745239183) (lf 11745239183)) (node (lf 12550856883) (lf 936852081955274774) (lf 12550856883) (lf 12550856883)) (lf 1876069) (lf 3375405)) (node (node (lf 10805797005) (lf 9298140915524447191126) (lf 10805797005) (lf 10805797005)) (node (lf 9224227823600260169882) (lf 8191291205416773091360) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7315693613) (lf 3482023)) (node (node (lf 1368103) (lf 846777891659677752) (lf 1368103) (lf 1368103)) (node (lf 1663115) (lf 1153035865627951152) (lf 1663115) (lf 1663115)) (lf 2056403) (lf 1080963973643681799))) (node (node (node (lf 581639) (lf 8855247898978539700270) (lf 581639) (lf 581639)) (node (lf 34637904994319) (lf 7305703364793423233038) (lf 34637904994319) (lf 34637904994319)) (lf 53332690034775) (lf 17249050865)) (node (node (lf 11879456911) (lf 14362001486) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447589) (lf 6493974574551758274586) (lf 103916265447589) (lf 103916265447589)) (lf 131407143297191) (lf 3473719)) (node (node (lf 12819062927) (lf 124807724236812) (lf 12819062927) (lf 12819062927)) (node (lf 16980091053) (lf 8560118002699601379364) (lf 16980091053) (lf 16980091053)) (lf 7584210991) (lf 3539325)) (node (node (lf 1384489) (lf 140754334220348) (lf 1384489) (lf 1384489)) (node (lf 44535523139599) (lf 1153025970828460092) (lf 44535523139599) (lf 44535523139599)) (lf 7986798647) (lf 15033491552))) (node (node (node (lf 1384581) (lf 8265123225404600696878) (lf 1384581) (lf 1384581)) (node (lf 131403384938639) (lf 1153035863346249742) (lf 131403384938639) (lf 131403384938639)) (lf 140202699612375) (lf 3326217)) (node (node (lf 434201) (lf 126458467762266) (lf 434201) (lf 434201)) (node (lf 9076653869361651925158) (lf 8560027928508030550048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16175145191) (lf 3342663)) (node (node (lf 1297089471455625232) (lf 138001997414422) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17114325167) (lf 7674674288259443916838) (lf 17114325167) (lf 17114325167)) (lf 13577312605488510992464) (lf 11543814188)) (node (node (lf 12416524453) (lf 6493893502061884063756) (lf 12416524453) (lf 12416524453)) (node (lf 12396644407632502259728) (lf 936857587298205766) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17248985273) (lf 138547525812302))) (node (node (node (lf 13624369291) (lf 139650057355316) (lf 13624369291) (lf 13624369291)) (node (lf 132503030833321) (lf 846767993437601814) (lf 132503030833321) (lf 132503030833321)) (lf 141302345441489) (lf 3277079)) (node (node (lf 50031738707979) (lf 139654083887216) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416622745) (lf 1153018272367902752) (lf 12416622745) (lf 12416622745)) (lf 1941675) (lf 3457381)) (node (node (lf 55528894341157) (lf 124807724433444) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 8560136023695180660784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9445818464106941382832) (lf 1008901983103090734)) (node (node (lf 11745452171) (lf 6494001588452941152268) (lf 11745452171) (lf 11745452171)) (lf 1540295950055694358) (lf 2072827) (lf 1035953267681312868)))) (node (node (node (node (lf 1597575) (lf 138550008840236) (lf 1597575) (lf 1597575)) (node (lf 103915460010125) (lf 6789122473134578204686) (lf 103915460010125) (lf 103915460010125)) (lf 122610245001371) (lf 141304358887647)) (node (node (lf 1140973581) (lf 9372080996614564446262) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 999903577189629974) (lf 12550824083) (lf 12550824083)) (lf 128108474179749) (lf 3522861)) (node (node (lf 103364831690892) (lf 9372081014206750490710) (lf 103364831690892) (lf 103364831690892)) (node (lf 68723570860077) (lf 1153043561135718432) (lf 68723570860077) (lf 68723570860077)) (lf 1974509) (lf 3424627)) (node (node (lf 88858040197222780681601030) (lf 1130525564609478712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027415693) (lf 1153049059767681072) (lf 14027415693) (lf 14027415693)) (lf 1728691) (lf 12483354682))) (node (node (node (lf 139271) (lf 9297978763947629002798) (lf 139271) (lf 139271)) (node (lf 91277957943849737030778894) (lf 1153018271159943182) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 69825498701911) (lf 3162371)) (node (node (lf 14026940557) (lf 15435874382) (lf 14026940557) (lf 14026940557)) (node (lf 1098979476296319140) (lf 7674674281662374150170) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 9076843046387410583718) (lf 3309881)) (node (node (lf 104464343318670) (lf 846754801915494414) (lf 104464343318670) (lf 104464343318670)) (node (lf 69823216705591) (lf 8560136017098110894116) (lf 69823216705591) (lf 69823216705591)) (lf 8523735119) (lf 3441023)) (node (node (lf 7046766631) (lf 127558584139880) (lf 7046766631) (lf 7046766631)) (node (lf 43435743043599) (lf 1153030368875036732) (lf 43435743043599) (lf 43435743043599)) (lf 2023639) (lf 15436144742))) (node (node (node (lf 756688309946728580) (lf 9298194936729743179822) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 8781442908838841073806) (lf 1153049057485979662) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1144037465621479638) (lf 3260685)) (node (node (lf 10256777044238889312262) (lf 125359358771296) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1107989974220161190) (lf 972868789714862112) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16175145129) (lf 3408215)) (node (node (lf 15100813465) (lf 846761398985261082) (lf 15100813465) (lf 15100813465)) (node (lf 13624713411) (lf 1153024869840420902) (lf 13624713411) (lf 13624713411)) (lf 13577312605488242360368) (lf 1135001673158066220)) (node (node (lf 15637881001) (lf 792710503452557324) (lf 15637881001) (lf 15637881001)) (node (lf 132506252353681) (lf 1153035867104346182) (lf 132506252353681) (lf 132506252353681)) (lf 17248886969) (lf 1135024762902249558))) (node (node (node (lf 147335631970314) (lf 8855464075059188760628) (lf 147335631970314) (lf 147335631970314)) (node (lf 8855234388183685070992) (lf 936845484885409814) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1153045214564909216) (lf 3195163)) (node (node (lf 1269899) (lf 1135024762163740750) (lf 1269899) (lf 1269899)) (node (lf 34638576050203) (lf 8560118000500578123808) (lf 34638576050203) (lf 34638576050203)) (lf 1958059) (lf 3457383)) (node (node (lf 99517413499043) (lf 1130507971215212582) (lf 99517413499043) (lf 99517413499043)) (node (lf 117661100425350) (lf 1153025970023153712) (lf 117661100425350) (lf 117661100425350)) (lf 974899) (lf 837768495663366196)) (node (node (lf 1417261) (lf 7674638245168773726220) (lf 1417261) (lf 1417261)) (lf 135804653084887) (lf 2072701) (lf 1144052852877934716)))) (node (node (node (node (lf 7158066364012550996100) (lf 8265123224305089069100) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 8560009904213916385294) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1126020317460381850) (lf 9445881521099734106334)) (node (node (lf 2214731789) (lf 123157785346106) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286629) (lf 1044943972181000214) (lf 33538930286629) (lf 33538930286629)) (lf 8707908163813707907236) (lf 3244337)) (node (node (lf 12617728140) (lf 9371954915616207143002) (lf 12617728140) (lf 12617728140)) (node (lf 12685107381) (lf 8560036937906308562980) (lf 12685107381) (lf 12685107381)) (lf 15906676909) (lf 3449251)) (node (node (lf 100617059360931) (lf 891816086956720188) (lf 100617059360931) (lf 100617059360931)) (node (lf 15906513037) (lf 1153024871048380472) (lf 15906513037) (lf 15906513037)) (lf 2007221) (lf 1135009369739460666))) (node (node (node (lf 204817) (lf 117659421818926) (lf 204817) (lf 204817)) (node (lf 105015240155303) (lf 1153024868229808142) (lf 105015240155303) (lf 105015240155303)) (lf 69825364451407) (lf 3482023)) (node (node (lf 7674638256168252850316) (lf 119861129461846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930791) (lf 8560226083593100328986) (lf 34638441930791) (lf 34638441930791)) (lf 62129454243913) (lf 3473723)) (node (node (lf 122058542678158) (lf 140747018625038) (lf 122058542678158) (lf 122058542678158)) (node (lf 105015911309487) (lf 1153030367264423972) (lf 105015911309487) (lf 105015911309487)) (lf 17114734831) (lf 95666437472263)) (node (node (lf 3825606697) (lf 140751447810128) (lf 3825606697) (lf 3825606697)) (node (lf 100949364644900102929465358) (lf 140751985410108) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114783927) (lf 16912523388))) (node (node (node (lf 9597722763) (lf 12080234548) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 107762877202454) (lf 1450033) (lf 1450033)) (lf 53332689952801) (lf 3260687)) (node (node (lf 270361) (lf 139653010145376) (lf 270361) (lf 270361)) (node (lf 11511025036863824265240) (lf 6936768493214165762080) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 909411) (lf 3195229)) (node (node (lf 2617548835) (lf 124807724400672) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 972891879862042662) (lf 14161633475) (lf 14161633475)) (lf 132507191877809) (lf 819750798753185838)) (node (node (lf 3959791659) (lf 6493974566855176880140) (lf 3959791659) (lf 3959791659)) (node (lf 14430134419) (lf 999917878491463760) (lf 14430134419) (lf 14430134419)) (lf 1153056760913526968) (lf 1026940570734198874))) (node (node (node (lf 11611021453) (lf 8264979114614571089974) (lf 11611021453) (lf 11611021453)) (node (lf 1466419) (lf 846777889042399254) (lf 1466419) (lf 1466419)) (lf 827491) (lf 3211553)) (node (node (lf 14698111123) (lf 1144034160575987790) (lf 14698111123) (lf 14698111123)) (node (lf 105016045559987) (lf 1153024869437767712) (lf 105016045559987) (lf 105016045559987)) (lf 2056363) (lf 3359083)) (node (node (lf 125905692598437) (lf 140754334040102) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575395639430) (lf 140750643134512) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2056437) (lf 12214902838)) (node (node (lf 33538393350157) (lf 7674692288364302270476) (lf 33538393350157) (lf 33538393350157)) (lf 1108004270019068102) (lf 1153060609606975724) (lf 8855220876281263800364))))))
set_option maxRecDepth 524288 in
private def p20020 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c2bd44c78be21f1c2fa87970eca0ce41a88781032a25da0b9c58d0b0e13cc2fa857f02e6131c3e984d30ad2159c24d85df093a074c05e802500ae30c401a84b50f861e5c3db87df062e0c543a881830ef51f7e4d58975094a26823e9c4f30fa61f7c0e984d70ad11f7e263817310ce238c2fa89af0fbe09c43f74867898e05cc27f84f30bea15b447189af0fbe02dc11187ef91420c5c40847df8f621ecc02b47d382e626bc3ef87d3062a238a3efc5f511411f4e2c8857f056a219a263c1730b2217d42bf87cd09a626bc2638999056a0a8443344c789a6238c26984c68f9b161c2bf85dd01d2177a263cc21062a22820b9c5870afe05cc2f087d3098e039c4b244c78fa615fc2c381730bbe135c66188e312ca1f7c279856d1386131c05c8057185200c44de894307661f323e9c57f0b0e05cc2ef84cf09ae178466188e30be613cc47a8ccf0ada270c3e9840512311f4e2638cd100ae30a43f787d3137a0db43e64cd1816a1a12667c4d70fbd2436015866b01a91f7e2f9842707aa1f7a47acccf0afe161c0b985df099e178466180470812101c4aa85f30be2115c1be89c7137a23d41f4890c923311842138918999f330c2f888e48fc3115c4e347df8fc21f7c02b48f5887a10fc47a4ccd832a17c42fa83511999308e6118646999b06b44bb417382e61be62ed89c48d0b13f41d444c789fa05d60128021074d05ce66188e30b0e13cc2bf854b0ad2159c2ee81d3017a03a44e5817503ee083c4b881bd199a131c37c87230d0a05cc0af897f0f6230c2666c383137a26ec01a802500ad05d60e985f5066209cc14d82af12e206f40ba87b1199713fc2798c3100ae00c412e4175845217cc121823f128625fc0af8ccb02ea24c43428021022a1c8c02b89650cfe1f84212809901be051a665c02900b2025c04381750cba1a1e38e86869987163427985f50afe134c6618569093a083c1984cc98162015a663c73918ba329a662c0e900ad23de21f88f6998716342c3859f09a6177c157849c86bb0f6c1ae8376998332a420f850307c60f840f48cbf83ca007a185c323061532f614b8295182932ee2f885bb0a86188265cc5ed066e183a36cc71f0db132de295843d0b522fea65ac0bd00ad1b0636486c099671abc62ec70f0ded1cc62f6833718b9183639886b90aef17a4306857705f132c660b8724995f154412f825498c712046314cad840227ca655c5a70a62182a654c4f90b26107a653c36d094d31ee2fa8bf3061a2fd414a829718f519d63908674994b1a0c325c64b00812fce2fa850103e207cc5f94ca38d021ace38e86b28d6f1b8435b4ca18a2e159a64fc52b0c15327638184e4993714fc30f4c998b7a187a393c5f50e4e106a64bc5f5020a107420d85010e4f165c187463d8c7a1c9a64ac28f0d31190e32187250bf1324e60a8502991303e46444c8f8a4a323a648c1e70646323e04182228c2317a430846e78a6e1842307c5ab0c1d190632086e6991b14ac2d5860a99170c8c13a4c898bea0a3c1a0830884f317d41a3862484eb09e402982748803171416b43fb880216241fd4c878a7217a42d5833b0c1912ae24084aa990b0d2c3104c838396071424e4bfb97f6182a37fc6430dfe1392640c44b08f531fe27287250e661bfa636c5f518d931f639486dc98f70e4c1c8801e982b0e3c1c5801e864b305436e421f864a148c10f46f58dea1cda63cc48b091a007a63bc3db08a2108263ac5a90882182a639c5fd0a0531c639387290e1531be5fb870898db0c9c3034c6b8a5631a62f4860c98cb121c2d0851b09391aee243851f18651a662e282d08c7f3164398423789021aec35f863d0c7e1a643798703046e31942554c678b2e100a632c3b709c91bd638f86f4860f0c8c18347018e021392631c36d09551b6e37b870f0db5318605a827a98bf020c1124c5d850a0be2305c5e90c15316e07c830e98b31ccc392469b8e1e1a6a62bc1a70a8a06aa62ac033034e151460f4c5385c2010435a864b8e0e192a628c29305a1313e1aa83788577008c0e2816103110ac615885850575313601981c7047e069a625c7230cfd312604f8144988f0a1c1684bef8b862fba622c3f107ee1662621cc4315ba070c5764c43837e070457b4c41819610541f24c2b895a30aa61fc489095e140a61ec161030d30ee2cf82b4987300d461c4c35986a2c1a61cc35b06ed30de0b381f4986b0e145824c338bea079c2814c2b806630aa618c0330392015a617c1e30a4a30b61c68502985706ac00e837a985300d402b4b19963215345894c2795d6186c5774c25891217c42dd859898471c8c3424c1d8066307260fc1c5183d308617784d310cd307e0198161035530760d5801100ad1b2e39086ca983705542268476983315ec17c87170e3e1af2085c05108150426084810b003d305e39986b885fb17a414285ab05fa300c3064c158c7a1cd25f8cbf108412ff623f850f17f9304e14482b8982304ec1218138981f121c24d4c0d8cda1c7432e4c0b8b8a1662604c5f3071a107a371cbf70dc5301e1b0801e980b144418c85f898071cd4600c7290d752ffe14182f897fb05bc24a430b83ce0c2a5fdc4e50e6a1c06394870097f30d542ce836297ef1ccc3984bf5883e165c1864bf3883e2fc61f083e3003d2fbe2448545034a12e25f6c5bf0c492fae028805504f9) (ReplayFast.packedGroup 6 0x1e543bf87b50f42143418a81e10de214d42d78195046d1bc60f08bfe8ddb05743e285b309fa00843c9830302311a4e26785b5098d082e1058502860f009424d83070f6115a63c4818f04be08ca183c5b90f7e0a6c025804f02ba0c1c13987890ad20cc4011874f063205bc59c45698096013c139850d08fe0a3c38187c50e9e0c640b787630f6a14e40ee85a70fbe0ccc62d84f70ad212ec24986e90dda1ccc38f86f10d2612a411582048fbf008c1a08b3c8f13133c29e85688e070d0c27e43078f7e143423f85b90bce0084012815d0f1213f43e287630a720c1c3ca831503c20a0c19c82f90d7e1c3c38184e50fb30e1c1d5460d8bf2316430646d38e1e1b4a183c28f03ce0c1a3e4c43d0c151e4e01081208f131efc199850d0bce1d8c1eb8795062a078414186b985f2190e32186b88eeb14041d546f9853216622bfc59f0afd1bbe2f681e1066a0be21ebc02100460f5a32cc289063e0ae2324c6ef0e1e1aa22f2c33116711646010802304d6078c110456d89ee15b22c3c69b0d7d15fe011828705ce0ada217c041085e01e21ebc1e707ad033e0678c5289fb14fc31044c78a7a12d224dc4870b3a134c24d43d7864608920aec15d0042009427e83aa86f71c3c377426d911a20cc19c887c82e71c74324804082bb1dd42bf8587098e135c27983d70ada05cc13686f90f12133c25d848f0bca16444e18965138a176c32c8057080e0dec4de83810fb22554015899901c6270c05384f30ada1f240fb826b0f2600740ae83630fbe25c40dd82a30082308c0b847df89fa08441d347d98a1a11fc15b82b502da0c4424985f90f9b1bb438f872a8f9317d43e4437b86f60d544dd47c986621bdc4d7479392aa00ac4cc80e3035225fc16181b518a519664cc80e31386029c05a80af1262250c02c802901121964390867d18911dd626384d709e60f5c2b6817304da1be426789c513861e4c2038057015e250c3ba83b507ea271a3c9c9c30be617c41be8775137a02bc1d88057138e102422b479187ea04fa3c4c7d30ece1782334c7210cd11e1e20480568ecf03943e646f9899e12ec23f86f90ecd1c5639487150af51dd64e189bd0766250a3b3c0330be617c42c885870afe1784169876712aa1dd416189988eeb00cc4bf47678f261e243c687850a6210fc3b384050f0e0db436d4767884a1e2a1ebc3d7098d1bde37b8807062a200237bc317063221721ebc3d71389198e0a3858d8b1a19b227fc7230cc510be47a8646829f1a040a743d787aa176c2b284d709fe13cc217840908ca10141eb8c29006200cc12b87750dee25244a98933129e08b41dc87668def00c437b893b0f2224f237bc7750b0e164401982d309e613fc01882570f921e444cb86f7130d1e461f487908f93161c2c8803305a613cc27f803104ae261437b89948f2317cc2f887c90fb210fc3e84775806600c449a894712f625f41f483b90f9110be21784f3006213fc01982570b0e16441698999131a25544a1897f0def0b0c116875e8863030c06a442f8be617c402b840708ae271c2f887750dee10bc218843311f11bde37b89050876244a3bac5f30be21dd448f88fb0882242a3bac5f30be21dd4488843511fd1dd621b843911e51bde21e88c088f7109c465426d898e133c26b84bb02e617cc2f885e50b22161c27f84f30afe09b42b687df0bc2219c37b83d708f60f5402b84070fc111ee2c3857f0bc211ec20383d500ad194e625865287af10241eb80568def11fc01880330fd21fdc3f8825705a60f4429885a70eea1e443f6819508661bdc25448678be216442c385f506660b44433489791e20ce44244867894e23c23f7c5a70b5e225a356c71f0d591f7e37c84c68f3f19f42c7c7210cb1163638e868088f717cc2f888671246242421d891684db131c26784bb02e6161c2bf85650b1a17843cf826d01ca0bac2fa84a708f623a2253c8a7066e222a23dc47f0bca163c2c384a708f6231a253c5a70a620ffc25383fc8def1bd430944a7885a0d9430986f5094d11ee2d3853108f6184c39c870f0dee329c45d447b885a10dc220847b120509b626b84cf0b0e15fc2f0879f097611fc2f985e50b1e1f7c1368ccb00ae30a419987f107fe14c42d3886711fa1f5a3efc4d7099e161c2bf85e10f3e17d43ef82e7114e1f0c3f788e911160ce466647df8fbe1f0c02b47df891e17d4138818d114e17d4198881710da0c4c0b7896c8db716b41f686db094d16362c6879f8be223c22c6c4c70bb6159426784d7097605cc23f85f309fa1f7c204840510ce231c47b85a90bca17d4019879f0fe2163429888fd8c26331c3e748f780ae02d41d448f58e46194a433c867087a23da433c90f088223f23efc5f310ce24743f487de90cf108c46e47ef80ae09b442447df898e159426b87d3138611844b247d381ce1f3605c80568b1b16442c38333066e0b3c44544c782e616342c384f30afe15a42b385df0f9a074c05e84c70fbe015c6188035096a1f4c3f844c7898e1f7e01289ba8e970c5c18a874a898f02f42bf85870bbe1f3423f84c68fa7272c4bf84a51379131e279858d0b0e30c425a81d300ae00d42f885e50bea1f1c3cb87b70b4e131c135875103be0c5c3ef833105ce1e0414286bd0e61131e2f887c70b4e17d43cb85e50eca0ce40f084c705ce1dec18a828318311af635e87178e3e)) (q (ReplayFast.packedGroup 6 0x34463bc4ff0cd531d629c861298bf0a3c1684c5b837a192a62cc05104f50cfe19f81ed061d312e2dc8c4a98af069416b4c4b8b3e312a62ac16f0925314e1438c3a8e1b16fc2a3870c989f0a440d44c4b85ce1782620c28705ce0aca61ec1e304b130ae0f1850280f3027c03c4c2382de0a9a610c18305710c2618f8308983b14742d28c0e938716744e14c198b66188a609ccb3058d301624085af0e2d0c2614483088e4314ec3904bff8c9a1c925fccca502892fd614282fa97e307240d64bed897612725acc08302412d3614482b492fb0c8c4be4b3d83062cc628f84a2964314741b14b1b820a31ea4f6c38d1389272e291832f0c0d270e2da89c2938f16ec2a1861e938b149404183a89387132c4d0c4b3096e139c2a289431342069a4dec63f0bc926ee2a284b2935705940c249a182c212724ccc35506ed265e58683b3144126560e581a6930f05a40d349858a3616842ff497f8e2a1cd24b8c51b12e11d9e2cd876692fb079c186497b863e0c324bbc25904b607ac0d546a38d4619124bac6390cb525c62d08c0e92db151c47bc5b30c3d1d9e29085fe8e6706fc62947298b36177a368c6d10e471b641f6472183ba1bf238fc5f319811c762f48cb68db7120436d471b8be62fc238cc5ad194d1c4e2fa8bf485fb0cdc17e470f8b8a23da386c5f119091bc62f686f0886300ac218470783a61d9a382c52518bd183e2f4860e8df70fc4620449188fe124206ac02b01a9035e01580d681a700ac06940878052021a045c029011502260148088811b00a40464197805a065a1b8c02f06e10dce017837286df00bc1b746918e521a42375c7290dd51936399864c801f1c1c007468d8e0e1a32344c7070d11195e38386568d9b1c1c37d46a18e0e1a8232fc7070cbd1b2638386cc8d171c74345466d8e3a19b234bc6c90d2d1bf63878c9c8dab1c3c38646a78e3e1a9a363c6c70da91b3e36386ce8dc31b8437e46c38dc21b0a351c6e10d4518e639186388dbf1c8c36f46778e4619da31bc7210c6d1b1639086c48af71c6c2bd464f8e3215ea326c7130af5139638284e48083193c02046458c9a010231dc6450081003e31d800e8c7318e400746dd8e6a1ca436e84108dcf17a437342f98bda0be217dc5ed05f5184e2f48612882317ac208449388fe124a24ac47f0929244e01a89128d7317c435c44fd8be213f2263c489098d25962928c90860f145c183415d8bde05721aec03506b90c2e2fa830a92ab17c464d494f8be232624a4c1c518a9251e0198c569287121c641493d806a313a10fc1e7043d24ee29b8c74926b17cc63b4933838a30f2498c1cb1855069e01981a6835300cc0d441ab806606aa1bfc03506fd0de601a837886ef00d41bb437d806a0df2311c5f10c4518862f886208c3f17c430f46258be21892493c5f117d906b601981ac830f008c0c3441d8be6107220dc5f308350c3e2fa830e884317cc21044198be6106220fc5f3083d180e2f7860282d712340b540938062024a25cc48909711276243849c8943121c25044b7891212da25ac489096912ce24484b2830b008c0c2418d804606320c4c0230311062e011818a86c700941b143098bea0c22186c5f50619248e2f38c04893f121c24f44a3890e128a303c5ef0c0d18162f786048c0317bc30045ff8bde17fa484c5e712111f8601187e08937144c24d45918a32164248fc5f3195124760128bf883ff07fc0fd89ec8c6f18dc007491980d6140a323c04101a213fc323491791da2124131881689f713ec0f981f10b3224561ee83df003d244e1ad837892231674243849d0bbe073c47d490f8a1e05bc102490b851e0d0420049098bd617a44914905806a0fea481c47f0902249a47fc5a70b52245247bc44b07f90bae17588f691fb1e1c23e48fb8bba177c47cc0e905e123de174805691e723a41b688c690cf16e426b82e90bbd1f86024801503111f7e01982d68f2716e417582d08e072fdc37444a9890214d42d784a88d270784321c3390c8512a60ca84a88c8714e4306c5e70c1917e628685e58bce17e2026c4890d25010e3df85e7004a126c0ae80430b2201343d887790e9e14342bf877f0dda1e540ef83170bca1ae43e286430e611ae62d984fc8bcb0a142c8874f062e077c012849b0f6214342f383330d71013602185910f7e009424d802305361ec43a7831902de179402181ed02ba1e4c026858b18b501363c9804d0536013c0ae87bf0086009424d87b10b221d3c0b7870305e21dfc0f6804b00462cf459882bf1642316c60e8585099e177a3c9c34500851c0e0f6828f067e0c3c08287a7084a0c1c3d546958e1e1a521ebcb3905462e7a183c021004a0f441d64043808613e411bc021004a0eaa021c7bf004a010c008804f02ba08dc1eb8609060e1d8c3ca8779067215fc0d3877f06a21a4c3da819516b11bb618f86598046167c60943d78f8a16cc64d844d08a61eac21287a6860f008c3bc859f0cb108de012849b008600440278307034e1a4c11b83d70c12013414d804f05e2010c00881a700460d443b187950efe1ed419c81950dd90f5e1eb87b08ddb2d341518b1a87af1dfc3b187b5032a010c0278011034e008c1eb874f02de2c8211bc15d046e1f142d98c9b025a13f211bc043009e004418381a70d261efc012849b02ba1bb43e285e70b6613f419987b10ec6) (q (ReplayFast.packedGroup 6 0x8cc34d86ae99ef15f467b4da5897615426d1c08302aa04726cec16d1b3936860f5819f02d5367e5f7835d1872107a6cec50d0925366e2238d999b32042420d841d07c60e4c00f4d9987c20e4420c4d97871a020c29283aa9b2b03e4144897c9b270f4c02b4d8d83ba243a657c54519b2069425d8cae8ad315a40264cb783c614642814c1386ee2fba4dec5251a2e32dc111472f863207741318923121e1a5e34b872e8b5f26f463444a98b5e065460984bd095133ee141831319f51bce24086f2820714240814d438092350a16ec0e105b920862c5882089f717d427d4d078b56341a0c1c3290305198e06386629987036c0a344df89be330a65fc285197d26562a189949a1b14ac6864d55813a355269ec1b11a79331e04b8cc69b0702d46c64d7f83a2360a1cfc32d073d35860558d60990706c46414d2d8a3634b2633c2e718cd1c662998718993b027464e4c9981523262218c0d908611bee1ac86fa9a8f18c43b34cf9838a33e2699c0af1a8d34a60148d289a3302ac6994ce18b76338259ec5a516790576275815c929305844a44933804624ca683c3371a0e1cc265fc1df066e0be24cac5bb13290a361468d7e997b305465e80fd0619040e4de8d0c81ff020c243838d0e3e0eac28180ff02060d8465f4605865e1812619c5b3186505460a9815100ad060e2d281830e0a34640f481e5003e0a3415c4d9189b613746604d8f8b8612e2662c1d3198936360e6821104f9362e6be83629b13148430345c18b8212da6c3c5b50965022e005808a923307bc12789189b0b10141fd4d83892e06226c0c5190ad5359622e8d648d431a843414cb58b6e100a037c1d5196901b6037806d0a0535fe145801e986718a44aa45758a8e0d3c310457392fa30cc12dc10101fa31e2129c25b09ee094a272c5750ae61392695c34106112f7e2658cd897b3146c6954b218e7a1842528cb2107511c6e2cb84150e351b6e5288bdf07662f62322c36d097a1b6a262c5130939032e32284c48193032c0644d7380b235ca6bec51d0939194e106850282bf057c0cb40778ca601da6aac05d1aa9356e06d8d5a9af700ac0a74d7981ea04ea339c461028d089e15182e2843b0874277822686e719cc1b9420981ce08226bbc28d187535d607a80cc9a4b0614692818899d333a40a24d679ace03426b9c09700ed35c602d80768cc7036c33180d49adf0b8435b86709adb07241784d6b812e0ed46634d6980b2025c0444ca3828a328c1704d6789fe19fc0a24d65881e232a35cc6290d71358e1f4836e9ac30d146994d5f8b7e188a66dc02f19b535760b282989ab700ac5fc46f38e2a1bcc2554d5987ea0dda032c5b70b6a0dfa031c06300ca140a6abc231010d347e0e28d1e9aab0ecc0444d53842a09d2104c0210166015a101c20309ba08226a8c4ad1225353e06d80c70cc6034a6a6c1d7039e12726a5c3d91a93145c1d54d4780d208f40494d4580ba021a375c6eb0de5350e018804504ba09ea4c8c337110d25ae07b8c7892cf25ac4b382a51321350615080e101a134fe06c80c301a534f61528c829a77008c01082249a73016c03a4d37890e123465b4d35825609724b5c2a1054625aa699c05f012534c633780d48ca7194c0a34ce999d219f2697c0db01a933d6243848d03a20622370c48709160d8a322c6e10c89124667a84909a5b0cbc695c5a10c0d34a60158a109a4f139c277825885770aec68f8d258a3e303a691c35506c534860a6867f09fe034268fc161030934760e381d5096d265625c89950965346e25181d1181d346628e83610945345e29282249a2b02d405e83a69a2717242e785988ac7158c2af85029a2300c40a04d0f871a107238dc10d061e14040f881f30e3534362d58c689a1714f426785668ae326f4305456f8ae2139c2b7471989021c6220ac597082a2fcc1874d09850216c432647c98b521f220a7c173029d341e360873d18d11a76050826900ea23d434e4d0598d2138417c4d038b8212ca327c6fd0c9d3406222861e99ff07440c64cfd86da1b6a67dc1df05f133e60b081a699ef162c1594cf58dd61c2a388c6970e2133ce2c485e2988f16e41738c4699e30c542f24c6f98de182a677c10519db0f6c604482598de153a410c4d1130e12e240fc81f084610a4410481f903e109c41243ad89ce13d41d343a5875a13b41d24ceb852a07c418642dd81a20b7435b866699d319a40694ce789de14041d44ce58b4a128a339c6cf0ce5338e017802b153933862a18624816f02dc1ec4c5980aa3162006c0d3001a065a66fc4e709ea0ea2615c52518552fa62a68be899bb014c1ec4cdb870605ca659c0bd07b1319e1438cb288031714633840099b3170c2a281a509690e7e2d1860685ab0e5c1cf8502859b0b542c582cc99af125c1b140c98192166266ac1650311334e35982e299a3167424e4ccf800e01da663c059198d333647a865a98ef034463b80d4998f0224663865a9997031c07980d50cda19e2663c8f500ed15de2f68cc30dfa1afc39c8576998715d42bc8cc198d2300c17c4cb7839a0622659c5b9059d32a637b886d194f205c18988a6923723a4214842712350ff61ed83fc8d7b1af437847cd8f9a1242652c0c701a5327604d809915cd326e02e80889933029c04e8a14992314442f24c85922a0ff2641c15f02e10cfe147833e98f7) (ReplayFast.packedGroup 6 0x1714148859888430434210858b0b2e36da367c0590f3d08de28084ef046d14d639c808b86f62ff2020c04102e61b3c32e808b06e108ce29a823298c716b46314df58b3e17cc27c83931be9138e2d484e28c27169c3094e8f99f6300c1834e1b88fe386a746c0af04f531fe23f850d18fe17e2745c4e51c793a2619b8d0c8b0f14242f24233866a1bbc0ca858704653a1e2cf8cf9034e07241594e85852a07c41874dd386c20eaa631c53318c52fb62fe8bed0aa136c62d385709943072c166469f8be6374a343c0f912f505c60b08db0800b06e4134869f0d0e05cc00281708a7f14fc6504e838a2e0e8a6dbcdb70c4932c665885f88e4311fc39041f582c607d2740c5010745383605782411c1939fe19c833b10f91c8628787209cfb18fc30844e1862e138273dc3390c2139e62298e0292ab0f4423e462d8c5a11344aa4c7b8186036463d4e77887e1b9a73ac52b0c21395e25e87189acf0314680c0df1acd15f62d584e08957150425541778a4a37140bb44458b0615f42228e571a0139ce29b843f0c15188e1a3844d0c4520962958825193d39c605c827c9cdf1454736c62f1cc539ae21b8e698b52327a733c0fb1811357e1a68d5e8473071c0b38239034d1a2e2d98624801b19b4345800c9ccb01640434e638b3617fa730c025006202bc6624e5f816a09f272ec0f91b4d05d61c681749cb703e408d4e5981f225f272ac6d50d7d37466328d1f096930b61968bd88e6314746e844ab8be630b2183c5a90e6105d618381748887169c25543fd88860ff262ac50f18a90c361938105061a161472a87129caf13d420c46058a461812703c5bb1c0d168e19685a29c0b146c70240ff924e17cc07f4e5589da181a729c52d078a153a728c05d199521ae435882b04c62002377c2850ddd393e07d813898ef030c63b4e4d83c20be2725c0fb083d34d60968d349c930f142aa4e478a56153a350c6a10289180e27a83aa8b47168c3014e458bda077c28586fc9c8703ac09c48b98a6e14ac45c4e41916610cc4584e3f888222fa683c1df1a0d38f629b843f0c251cc629b84410c25138614283371b22179427087309a0f14ac683456f87a215ba71dc3d108f10b1e16c82c69c730d941dd4d7581ee024409e45a58a3a16946078361093a05ec3638915051a35d271bc51d182a007c1b083a29a07079c13947319b2216ba270c72509c2305c3984c8f8a8a340a163c18f058d03fe64780fe9c6b14ac08141758a2e05d2719c2851c5538c61ec8cde920314ac29b89009c5f00c409b4e2d83be341a0a5c7370c2505260078683007f052401f814a9c57077c18b8e1d19620be2714c45111950c9619287c89c4f14ac3e44cc1867214e40f08cc08c9f17a424085310c9d38962a085f30a2e247a711c58d01ad388627b82229c3f0f041df45198a320882647c4f7191d12ae29884aa8c870c5c0ef85110c85387618b8c9097ff0a0c5ff8cf09c37141c37e4277838e09da6e7c2911b9d386607d8cec8e030ab42cc4579980215e43804e179226100a15cc0230571138e2f484e29c2b0c9c6444d05820a343a617c52b0a1216ba2bdc5f30a8230ba271c4df0af61c5c36087371a09137e27184de9c2704fc09d80670125384608983a89a5703e46954e0f80b2025c03a4cb78a8232da706c1c704e5382e2f88547185d375e2df834d09f910862298347021a10826a5c4531b95247e1c685739812247c1f083e31bae140a0bac0250042012c6a5817484d709ac0f18c8e82ef0ca414481e70ae61c140bb8cbc971311845c44e09826e186c09c4ddd818603646ee4225844a0eaa703c5430965243631c80d9121938062de854708aa3802702c0250046128a701c5471c030d3c3124dff890214cc1c486fc87bf0f7c0664dfd8b8a13ea6fdc0f9061137e61b183aa995f0d246574df78652368a6fac28d0b3115e6271857905f10ff620285b707f937ce1c2814e9be3167468d4cf38b0633ca4bdc28912f537be1c281729b5304346d44ded8512369a6f5c08304e937a601980350971379e2808220832f065c346c68d0cdd37961918b1a9bc705840d44de1863e2c6a3cfc0890f3e051a03bc05b013e01da6efc51d181d377663d80d29a43031406f8d209bb7147424f4dd98a5a15426e4c4811b9136861488da08df3006c00e86f89baf07bc0f5801e9883167c6204c578692315a6eac08f017d106e07d84470835374e1ed85989ba300741b08d1a9b9f0a4c00f45c38b8612da1cfc521073d37362238dcb81f6343a6e4c5ad0e2d37160418b591b89371e2a185bb09692d66194815b16b1371629284f719be345c69d817d1b25089627685010449249e011802104390d2e2a3834b124d30862d28c20985b145c6164dc383a609ca6e0c17704491b1e2d286c688430c3c27b85010c4a16242104dbf87320e84281464d8c9a1ba26dec4e709ea0e8a6ddc4cb180f16d425a46c78a3a303c603849c879f010436383ce9afb16742658d7c81970e140654db9806a0dd400f4db789ea10826d6c93304aa09740e68dac9b6b0f041d24db3946a0ee45c24c578b86315a1f2c545034205ac67f84b486bf0d7c1f247278e4e140420e4db1928606a26d7c3a50752009460a4dad815e09f26d5c0f91b51301e0bd8c069a37128c68d8184867f03e419f4da9851e0d041874da783da0d1418746af858e)))) (q (q (ReplayFast.packedGroup 6 0x14242958021004a321c1ff87388963001402580210046013c29281e704f60882257c1750a12009c18886930f29128e3a58692877b14f4748431d862e18320bac1750f710ae6002876282eb05d421387a683470a0418e40438a2e010a045c535195500160458005077a068c2c881e30afe0ae43bf87b90f2a1efc744863f0042008c2c383111a2d0ef6002857f05721d3c3bf808b0f7e0ef4237c5ab09c1022e1cf8004807b14ac2a84005804600943bc8005011600f43d8408b811609de3df806b8a4201aa045c74f063217e4045872c80d7351c736806a800b0ae401080110046078c2c887b904ee1ec429289bd04420c4412f80050a0e14ac01080250bf21cb41ffc6d51b6a155213bc023004a09da002c0050f7d0d6e31e835a877b1bb43ca439b8b6a133c2ee435b92461de21a5c9230bca0c5c3bb406b809601aa18ec47f0e2d0b7656482a515e10ae63e285b30aea380c2268e790c4e0ae43ed84270fd50ae621484230fcd09de2ce8b3084370c8432c41a986da0fb20d1c31d0cb101d602c809700ea3992083c47f0dfe1a3c487408f86f2100a035c3d9004a00841d2403d8b3a1474251403b81f6046201cc5c50b3e0a1c34f40378b423812002c32f0009009e2cf8287057100160f185231a75000e01980310a0213d412e4001805a00a46718a75141e009c000803913b2001428b851d1266000c5368aa9006e29e40fe8755020e2a841cd8a98806f02bc13b40058a4a009a001c1cb095a1362000c00100722762000c03703ee001400082bd0052283c0168a75048229e4001803b03fa29b468f829b055e0b7454340398346009a002ca91005a29d40148a0f048229e40028037805a29d400081a50696009c01785250eb20ffc3a94005804e00b453a81f703f629b428e8932800300a4507802d14ea090453c8229006e00e401e806b183e29b404781f700022a4415280048003023c013821b13b207dc0148a0f005a29d41208a790452000401d869c811f00b453a806b183e29b40148a0f048229e4013808f03fa27640d1c3a11531023e0358029141e00b453a824d004e139c3a9808f0d161d62047c02d005e0ffa035c0270a2e338c0168a75095a2aa40148a0f048229e4114802709de139c000803b12a625443dd854d15420b54292851d13b224cc7538a6c804f00a45078027011e00a4507802701622a8405589d9015e29e4029802d14ea338c03581a7035a33e40b384af095a29b41108aa90ad607f4083875480d700a4507802701622a840578053005a29d467181a3035212bc256806b1551009e0148a0f005a29d46718953004e01a2083c95f0a9a29e2035ca790ad615343dd406981260064034806b187e0de2013c029141e00b453a8ce3004e254c4a8824904820934127891914f22a5c28183871aa20d6c554846f0e8a15ac1e0891306ee12c40ce81a119b23384083874700ae32146dc80e71af1041e67183bd0f061d0c19b8db9020e1e621dec029004e00bc1de85370da61ce430585ab0e82015c2038c848e8b1d146714107820e0a5c6d347458e8a0d6c6a8802712260ddc258819d034233646708057190a36e43c787f501ce0cdc09d81070f3911be2a5854d15422aac1ec846f154d257e2a5802d14ea00a45078241038e3a321b9c3730861065e0cb80d292b30e0c0a7494d8702192a49cc3830c9524be6068d3e8fbf036463b46b381ea25aa32ac40f07d2332a113c6e1044d16064e4898b13811596606843080eb333403a437f8766331a171c0db018e33a215ac45d1985089e6fe822712b203143ef8993056a0a6c2ca8581056e159424482dd057a307c4bc82c312990ad61138959018a1f7c4c980e1056a034433386b70aca1f7c1718992856b089c4ac87df1326159407084870912123424582a3054225bc4ce82b519ea062c10b8983136e07dc49780a11a7226e432a422789f213a41d58227021e257a113c7df1326038411380a5013e02644c1892f12720ad4089813112ce26d44a6837f18ed089e3ef899301c2089c0a24565890e12240d781c3037e26dc4c1856509b1089e3ef89930d02089c4b78ea105361aca750c7df13260ad44c181bf01c212242458cf5136e26e666d8ea08d671f7c4c9822712de0ad44c181bf0d021acc171c0e105c5089e34086b301c206ec11347df8fbe26e2756c2bd1a7d26ce232840a9363025c73247df8bb226ca1bfc3e70912122c1f4837f13610ad62ca85810fbe0ad469b46478186191a755c21304e9320e1008c828d43038c05286a104d13aa6018803304b93a9e0fe869c98e3154463885869d4b021c2c7867d02893a8e64a88ee9d430de44d84e9f91520cd44464e9d861e0cc20cdc19b03b13a6e15182dc920f14a429689069bfb13e427483a2992b212c1318818931715344c5490b8bbe178c20286348fbf121c246820f039a061a3bac09f0887037c0a243ff99561bd422143df9082098c406428f8eea0d0464a828f121607242e287df01f23a141878e9b1bfa07cc2c185d307fe0f7c6dc4e9b9b4e3a140d441a3803a068c1bc4e998ba631123bac0f90ee93a5e28f84cb19a11dd6010802506820a3c18784ef0ee9302e6e78c0a9d2b135c02b4e93949e0ee45eb4bdb97ca2f6c1d98a548b7716f41ed8db68a87150c2dd8de89d23133c6c34e1f810a387a6dbc035080525d64ba80888f3f) (q (ReplayFast.packedGroup 6 0x177a39ec3910e791d7602882f089fb0a1c17382b689c712f462a44d98506138a14fc5b309fa32ec26c85de83f707ec14f88008eb70abc0c24759813e0b8a3aac0c51d351d4e0618d408a470284325414d858205342c685228e9f028c6b842f9862a0be23a6ce7f10660cdc41c42b3818e03ca0cbc4870b3a1662043c51f19a1002614382b2800f06cc006865d010e001c00481968e970ce463a47498b6a132c394c59d0bbd00962cd84cf0f12342c6f487290bba03a401246138a62184a0e2c1c51bc51d1e1ce807d0e551d1616182e28e8718ac60d471982aa25520acc1cf05e1055e0ab815900ad1bd638c86f512750c1e19d83068da30b0c6ee46b39a7a0a94344866501a10eee2d6836d0a6610ec1c486d10775001600286b28e830014664425b800a096a39fc0051d291cf60028df482a300140a8472f800a302a0bbc00502ed169600285a48e57001471b471f800a373a2b9c0050ae51c6e0028e248e0f001448f46ff800a3792377c0051bc11bb60028db88d8f001436346c9800a364a35fc0051b311a9e0028d9a8d3f001465e4183800a060a146c00505191a760028cc48d1f001458d4109800a042220ac00508291966002891489f7001427d464f800a23f2175c00505d518fe00287868c4700143e9460d800a1c1a303c00517e51806002871e8bcb001460a45bb800a31e22c8c005186115fe0028c28803f001400f4057800a015a183c195060d15be50081fd16710c1e63186f5060d15a623f82810e29154673e85868a470374069446f805e11ba289c5eb0e2d0ad604f82b489c3179c63f4225805e0892258c48d0f3d034606c80d0895f03146a040438b66010a254c0991a8910861a384208947167c5a642b38b3e0aca000c02b0001113e22785ba81ff147407f44a18b4e193a1f2c1eb07c9127e1948dc4891300cc6a141d5800a07543e940d181860342237c0a712990ffe06c80c307d2002c69842f98c7a30041418cf109ba0be21b7c0050e350d6e2cd8c6c8657166c3034321864e2f62168c9850baa25c215cc03507b632d215bc59f056d09de0028c51192508e61d4823781620f620aec517077a0134244815d0f12342c11c8c390ac508ae1f48662844b0e0c62d400b8cbe1b24044800b06dd057e0dc822b02bd087604b863a831316e42f14175859a313c1684107870a2f42037cbdf138501ae10e822302c60622027c6330add012e0028d931389009e0028057198a07542ef4025800a02f40378cc50bbd008e2a28dbb1a3e35f2010c51309a63342009c2c11a7d004600c838f1bf100160128021004e0014008804f0afe069c02582250f8a1d8c3bf8285066a008c16c84a90f6a371c2eb80128047012c0028763004215fc3bf8277004a008c158831119621bba025c04b0f2900960258795004200940358b3d0f6101ae0108023004a01ac67287b080d71d3c13b8317004215fc025859f004600943d884a10a26132c08387b8802700140088013132a05d44e3404b8dda0082021c62b0c45008603587bf00421d3c00287630ef2010c25d83ff044a1cbc3d8404380861ee415c877900d614bc3df850900421d3c18c826318e10086002804b009e010c13d80210046149411b82208467098c6c6422580861ee210fc2a3158d010e03580270f8a18a4021421b96e227f41008b2a820f00143b1874f04c6041a0bac45506ed041e00287630f6a1e543bf81e10465040e31084e70bfd033e15182a5173900de2878106804f17a4002804b0046013c15c8539004e0cac13d859b0f72033c19d83390efe1e542bf821f0e9e07741318036819f0ae4013832b0f72166c002804b009e09ec29c86090bd2008401180cf0e9e07741318037043615fc3ca877f06a238b46568b26806f00dc3d880050096013c13d80230ef205bc5958d89062217f41ad40cf8572009c1958d470f561ee4002804b009e09ec01180cf124e087c3bc83110f2a1bc4360873d1cea10e43d04027804e1efc0ba8311020505d63178225057214e4237877902ea0c843ca8e2d0afe1dfa237c0370f620894011816f167211bc193879488df145415c822503ba14e419c8cfb08de1afc2d3869b0ad21ed2237c28319810d6e01b8021004a1de43d8850f0fb2041a112c225004e1efc081c5150b36040a112c027044a1efa195c0270f7d0896197874e82eb14542cf81038c5e1802067c0050096013c195827b124d009e15c8103019e05d418f802682eb05d4295822504c60d6a1ffc023004a376a1adc509004200941d283c10aaa0d6c385422582ea152c06784b10e9d033e08181750a12033c15c84af044a128c3a6422582ea142415c822506961e52112c52502060ae425781750a12008401180250eee1a4c188822486970c5434940cf82060af40ba85090a5600140fb834b0e7e1d8418b81df1c3a1cb4395837b0d2a1b54353857f0eb60a0c1ff826504ce11bc3b8816f18aa130406782a688df0044012851d1be10ffe0028023004a154448784bb1bb61dc21a5c10302ea14242958023004a190c13184af0eee0d2c397872d0f361b5428e8da5093d040e0ba84e1020611bc321826307fe1df2237c10309c200143b0846f0eb9040e002802502061d242138d970ed5040e3bf81750a560084011833b07fe040c12f8311043a1d3a270c1750a9612c43a781750572098c3bf83ff82ea) (ReplayFast.packedGroup 6 0x27ac2e685c70192152c30d8617082e078c0988c3d04ba382c61584890bca0d7c48344178c3617342e389eb0ee217642ea810b0a9609ec2928771021617c41ec8b3b0a3e105c1d34b3b8a4a17c406486fb13321664703830502ea0ca46ae8a3d0751069e7038dc706ee00740d344178192105c51e835f091927ae0418afa938327044f582a313e12bee3d08118957f2214213888a8f3b0f641d3420b842a082a0dccabf03722c8c0de8b6a891b1c0424641c7838e1e7256fcadf0a9a2bea4f3c4e71c4101d64f38075143d0a4629283a884ef0a4413b419b859a347c0cd490782d216623c7c52b120d066e3c7819b00ad13860ef831709c12cd659a8bc8966f153448b85f9121d2c9659282a316c92cd65d382c115450d0e1a18c5e9667381c50483f519c11dae3b58b3a966317944e24993932629da597c18b1aba065a547c6f7194d29fe53f8b99058a2d2a329c7a3078a1eba10cc2190ca522265398889110a220c1dd8880947b13b46f349ff824a047a3ddcbb517762a3c5dc8a3d13fe0e0c3dd4b2d99be1892594c85f078a2192593c5090a0e238a58dc8e1118622d41dd88cc96230e0c5e74b0981060cc256ac8f3117501060178b110f362bcc5848a19161624e456a80e1070612940204b019b662e4a512cb01144a0a8c59a421f843e2b72585cb0f14320ee45844b018542289659682a5173500be017802d00522892566cd37039a083c4d58598940711745014abd841e09d2000c10700022b4a246cd2519aa1232530c0f901ea0cc40bc801e933b267455e491f805e247a3aacb0115e62b345308ab1037e1d52581c1af035a06ca55fc1b9157d2676052899c957b267405480a113c50006053845f00022fe2525c45d14952a86230845d17c528266e38c25059705a4165829892e329844b88a08820f0e040834a7394e62e8454a82c316b529ce5508a83057e29ca550c2c1058a2d3a37cc2c105c516fe5508ba5157a1d145b045bb89de3a020bac5bf02e9033606685ba8917122c37c4af7869a04fa48ac0ab00be2452533ca5b0a9a299a578c0a71be52b4e05381470d021a0c0b9846f020d29c60158a7092cf02944b34acf80921c7a49cc93912cd2b2e37b89169593036c7118144958f097c2a68a9914ce2b3c5598b030eab0b043aa4939815224e20dcc1c1037206fc15d8b2e95872df41c18b78957f0aec555478381c6328a0c5c783031612362468598857706bc15d81b2955706ec0e18b28954f0f7c48b8425111d2a6656e854d15ed1eb63d6814e952f040400f4a91870618ea538c02f005a29c2322c0a70ce514a6294864493ef00ac4fb4a878066071c02b4a6d85462962526c3c1186a0e141c0899916150b7616e82a105462b2a518c1730d0219ca067c0cf165e0a8459b4a0d957e12a452649f7805228224f7c23100e925ae053896a8fcf038406f80d914b91f6e3f387da93a300cc02b42df85860b7a4e7cb6714ee1b445a249c993922f9c1c18bd693930e141c08bdc938327f44eb89ef0bb21b444f849b9946e331c4fe49b78cae35ca4dac9d713f227d41f487a6933b267404f80a713ed26764ef80a315cd254e4a98a15012e277a4cac995133a028c04e89cc933b278c04b8a18932b027c053809913a1264e5b382c116e9262e5c688ab17011d862dc876093071f6432e497980b23a924b8c9d51ad629924b7c46108ba2e2a4b5c099149d259e64e8c991461257e01880ab00ad25560a38953813e02644e7495193322e1a2acc2c11bb9155e5b68b490da229f226dc55909b6155a3e6c461171d1d5e284850b0ead1a161ec83a489d713ac34245f98f9a17e24a6c76504c61d4249cc09b143124ce23883d8924f0bb402b491f8052283248cc09b0142273248ace030125243e4088263108923f600a8056915700bc49c488f901e098c421487f8a96215605d83d8909b334c340483b8e9a212a28fc51f106b1674607463b805618ec3fac66908160f9c21844f38be213cc27585ef0c6a17542b541b38fea20d40e081b316a120d63fa8b43036e2daa3fac1b5038606fc5a347eb96a606cc5b647e7836e070c56947db95b206d457b47d9838637ba3e9cbef1826266400e8d1a800f08b400343ff87720ffa117c22f058a001a3e2c38107620ffa3ddc3b90f75187e51b83b3170d17fe5ed83b50762291a2b7c61f025a1882081c6270b3616cc08186270b3616cc2ff84e7025a187a10dc1bb037e2caa0ffc21b03fe15ba0fdcb8f16822ea40fd8bbc8a6714cc67e458b8b1616142ef84d500ad1efe2028c808ad315a439a40258b6a009218ec1df063913861c4852d09c11c062cf87008e8300c43a047bb812e0ffa3dcc1cd041e09f23dac3811ac5083610687b182c606123d5c1c301c2336a3d3c0c31a5d1e86073840a8f3f179c5ff46d7890216b41b687150dae0fb23cec16903551e6e50c8ad5045a2b9a3ccc5ab0b4e16a44474795892e33fa3c7c03305991e26688814102761e1e0568056839700cc0e580568f0705940c5452f8a5e14b4294884c8c93308c3248bfc8eff2ad4560854d15851df652789b114091de627784e71d510cd63bc88ab112a0cd442a47798ef220ec19d887e8ef30ce419b88348eef16d42658dd08ee3015420546138e6e184a3b5c2a3174515f618a857c8ec72ccc1518b98830f0a2c0c34477889611da3b0c59f05ce))) (q (ReplayFast.packedGroup 6 0x1b6020806111ee147c030804111ee13dc27386031cc630644e3854b0c420f0408c8303066208840b680eb00da0c4419985b31abe373433b84948c0701840208cdf11ed17463018952892b2c9c58d84950dd2305c2e882fb17ea0a0c42d4677892e2442310c7a108e2337a2e8c8a31132226c1dd889c8aeb27844e689d50d1627722abcb7116da0a842ab44e980ea2b64571822d143d121e0aa87a0889b102424341738c2a05ca14fc7b10932140a030c44d00c1086e4e4896b029d05d604c809f13a501862a5806100db042c1ec406189d201b42e885db0b660184020854b0266049c2298575026232ec31081750fce0df448f877118c20a7c0d684f91112001c6de8497043505d665d8ca102e9001e5778a210c3a29a40038ada82e70ac43e689eb10c901b60208061026632ec1be85b3026215d422986770a9613a43b38113010609d427c82b10c2a037c3e681470cfe1a0427f87710816246c074817500da06b425f817289d3018402081330b6613a233bc12700c31134030464795a6241c5e9461d95f229a41618ada8c2f2cbc6c545958dc236fa2acc3a50a4226141d4834d87160d8a030c54b02160f64030434793be331c50a406180c20d0e074840a83f7246c30a81a78b2a2e5a030c0410ece2bec2d985751a321e84229842d026e18741a683470106152c085877104f613e402085b3034e156414d81fb035a24c403041fb868607ec30ac54b154d07ee5778ab508c234820d3c54b02161dc413d84f90b6601042ef81a70b3e16741be81ad0662063448f81b303f512e623d88dc80c3018425c421b8786086c3f54603814a24622acc5590235088e292822283f7152c0fd86030786036c0718a8a8c072bfc5658c268b7727246ad8aad14fa15345524595969212945c345938102054c08e4559961204622a3c52503ca088228fc4e70c0513e64b3893889d3337c31044e181ba0b8435886691a7d12b633b80f2890f009c024827a882f02d401343c993fa281c2a68a0482eb1c340ba42a98b32177c15488fa86872c4c5528ac116c61d145d443099a32046216ec4d100ad0ac658c8aee80c3208403042ad855a26aa145c4ad05a508362cb82d2830f27c46638a28823f10a421188d2808318ac02040cd8b3e0cc2036ca7b16de1d4c5b5406199f20ada020c11f00da042c184804100c2044c2e380cd122a176409287e70c32189c2ea854b07b21dc413e879d0be2380c1a68347000a352c0d381ad06fa06cc538818712ce08340a28683154e262a106c9670515061e34282dd03ea36fa020c5d90216047c18481250fce152c1ec806d0ee209f44ce86270b8e17543ce80cd1c060d34097834701ea352c07b81a7035a0df40d98a71041a010414587bb028a1a0c4c589170dee1b1c0c3428b8fce0f0a020c1b305620102106c37d14e2042c2a5877104fa06cc3f383d9133a1e741888331074a0a6c363828b06c60e2c1d48505041a273c447859315410836106896f082e053a158c2b105160a8454c43098216171c06686250f42151c709428b8fce06cc184804083571b846fe411f819a171c3d0851f15f5033e1d28019071e2942066c61b019a119c0678c4700da185c2ea85d90c4e042c098854b0ee209f41ec879d023e044c0d583a519ce266412c8e07035a29cc44384291115047e0c38d771876047c60e828b0e8d06ae03684670216152c3b8827d019a049c30d80cf188e0a6c30a85d50bb217341ec85f102260e9437089990df6166414581aa841b152c59b40cf88ce189c03680cd0c2e17542ec85cd01f20cc4085854b0ee209f41ec85f1023e033c1a1818d041a121c6df8dde86870cc4512886d067b10a443240cf88ce0cf46ef818d019d0cf630b84670be21b846df820d019f2ca419885950a9a033a184c99d09d106ae3f38e0703560d0a066c06d08ce186c30a86170baa17642e686270f42046c08c807d0216152c3b8827d07b21e742f88d4b1c12033468c833d05360c2462383c9157e29cc59a8993049236fc60e8dad03821f9c3aa80a5028a3404062884d156d0f2614d854b079216ec60e8dad043e207c23088b31196237446b84e1113d087e6218ac7043d0f263f385f1133236fc124834394e206cc27c83cd079222ca19ec2290be2182419882f306863a140f681851b7e06e432387e7157e264c3aa80a5028a19f4362833d1789087e5338a99043e156457046478fce2ca432380a7028a19f4362833d0ed611841c287ac8c8f2b1c10f4071871e01c22caca8f1649164e58d84bd1146204c45b88e909c2233a0c3c18718750ac656f8afc830f061c158406d810601b2066c5950b26033216ec1b30fce24e40208a4d05ba191a4f5cb25054a0a84591479d808e102a036c62b00d91a2e161800689f30f0c274ca4d0c8d01b6274806d09f20482323ca670056191a27cc54b02161dc427c89ff0d1513e62a3827b13cd13a6036811e87872fe41e583c31165047e0908127023d01b6041862b00da1b8427c84e90a96042c3ce491f8056247a483cad31622053a342cb0715c61534582451f922a3822036c62b00d905ce0d98a7102e501b64f5811300d90d7e1ac8d8a80db171c1af8e030a96042c4f585cd0b8e189c1ec8cdf0d0a042c29285f100da152c1ec877104f60324205804706522cc44e2801d147a29841b1441787020e145c2435f8be2) (q (ReplayFast.packedGroup 6 0x9a41888359098225ba0a7c54b080616640a786ed0532385c16682490a06093c2a4414f803a05946c583a480a3044407d85b70b9a014207bc9e314322c2c663406d857606e2028c113080e1754028814f09e604cc05f8cdf074a03dc2cb83dd07e60d7c1b184b3093201b41a4817105a501b66738cdf0baa0c0c60f825706a2189c0368187823e1eba07bcdb70806015c1aa80f6829f053c0b4c3f7027d053e2e6805101ea044c07c84070baa04fc22a83f10a9613f405f81ab19ce337c2758599044200cc0b485e518e618d207bc04901ea03dc002801f0b3205a40b281d880eb08341a840518a960f9c66e83d9016e011402880950b9a17542e3814f08aa0fd409987e7035a01d40e1854b09fa09a40c341c38fce310c5768a5b15222b920c3c1fd028a19fc47a8187044a0af416781c2844b0cd43a6843283fb094c1b48d1f057a070e564822514f6070c3c140758b9a0fd43f3813308aa171c2ea854b07ce001427e826904b6310c1be8c45135614bc621891f0452349c1b4849d057a01d418280d713aa07f452c43058ce21adc17089e10aa6285a12dc52f04a60da468f82bd07fe08960a28ac90d062a04544822514d506b62fa830504b631120a7c54b07b2011400280f701f203d42e385d50b9a025405b8cdd07ce053c621813f0fce27dc1a383ab08060f742e885f1069e2bdc3138e070c2a01b40d6891b03ee0d8c2ba84e9097e10ba2f8c54b062209a41ef45d193ca2874532855308610f7e1ef83490b1712341ac45578846208a246c43308723902219c42311a90f7e2a5888f1d4610cc1ef43478baa17341ec8045016e2b8c1a3893d1a460fcc24686c716650d1e50a8aeb15ca0ee41a3414f829e04fa260c54b04d214ba1b4c253137625dc4a389490a3e00746c5418793e635cc515414f81f2152c2ea85cd07b2025405b8cdd07ce1f9c0c383ab123e13041a78af70c4e381c0d6891b1606155c22e81471166053c33e84bf06d219a42188a9e8aaf155c24884308aaf2a7455484a514e913062a5831104d2130422e888f06920d62260c52f045212442188a0f12f22762248c6690cfa110a1d5c54b07b2011400280f901ea17542e680b707e612341a786270c2a01b429283291a460eac5048912891b171c2ea85cd016e337431a84fd04d217bc2908556830f1f9c1ec8045000a03e407a85c70baa173404a80b719ba061c2f8834f15ee189c036848d123e100c70383dd16060d8c5618b7b08ba053a246c3f31a4616642468b7b08ba255433f88f5145a35cc4c389c0830f1f9c2e385d50b9a0f6404a8051016e33741f3863509fa09a42f785210aae061c58084c108ba255433e867f0cd223d43d38491136913065c18b6914f20e0c260863a8aaf0fcc2cc82cb1356334469183ab0a3e12d448945538cd619bc47a865f1c1e098c4d8454d944229a458b8b130f8a2c32215c1450cfa19fc33a86df085613c45418a39156e0ace02e82b289e3051433e858f0d0206fc3c182bd06a208a45068cdb148a12a455d442b88c210aa226c54d14ce287c3458ad881c3113450a8add15ce2b9401480e1076613c22a3c547084610a44284547909e109c429452f911e108c1ef43ff837e1e0a0c3c5d1030e13041a3891f07fe28cc5178a3508ba25621ffccc713f2275c4fd89f507060ffa260c1b31a3e2aaa134c9cb0c6901d6408807504d21304351451d9442331c4f444fd865a18d2278c4f9142a2b9c5768983193513865f28be9172909261248c36892b0d246934251959e26aa125c22704a2092c6df42cf9a3e26ac1674487962a2bac2a68b0e889b2abc559854d1561106620c80a7014a2e2a20ccaeb01522c3a1e9ca9915e50df64a289611522258a0bfc17f010d0d6646f880f113e341c44342fb8a561e64157cc6f0aa909b6283850b102105ce539826d02e508861668d5d0532076447e417394e62a542708ba080c302ec49940418bfe3a4c5ed4007808201844b680070a9637ac030804112da001c6a5808302e60e742a580b71a8e2dfc2a58917084e0f7a0b9c061008223dc243896d000e346409c81730bb6139c6af89c71cc611e40418d4b022608843b881ad0aad088623c861482e70104243806112da001c68c813911ee13d427385b31b7a398c23c8771081603a42ef85830b3e167420c8363003a020c089818502e5072e04e80a9146d01b607a80f70a3a1b1c036838b1ba501b607c833101ea03dc5308547003d001e030804111ee08842d98061008223dc278806d0be2147c00382e706b213f2003c44d0b66018402088f709e201b42cf8cdf07a6102428f85f10552177c0e580068553167c2ed82ed055e0d7c15440078b6601840208c1911ee13c4036859f0a9618844b6832904ea113408c812f0ba203ac66f83d30782102422c831f0ece147c188829b138e14bc1be83330be2177c3f384bb06b20adc13f8007028e19f433f866911ea13fc17d858b092a245c48785090bf112564da80d1092335cc50542fb8f2e1d5c4a682fb1caa154a1acc70106b21252226c54b0082018447b810b1c61001e3f3854b04ea001a222c3b10f6901b62a5804100c223dc036896d18b2102c6a3827504be13d44e3852f0b6627141e080bd089a16742228b271636180c24885528c0712f4467842711d112561b18cd70e5101b6030804111ee01b4110c6210241) (ReplayFast.packedGroup 6 0x45471883a519ce2a1c066848904ba05440ea810304e9033607385b7017204b40d68187004d021e000854b0c6a17547008abd04ea271410980870371001600082210a960f9c002879102d204dc0898239049203d44ca8ce7091203341f88197045207f411280df034e19ca0cbc4eb132a00042a583e7157a09d410a89c516620e2c1b1859d093a065c74b84b10bb6071c3f381ab03350336125804111650016002820d02660462002c0010a9602d408980831cbe3aac0028beb00920d140668026841b0884125800107ce265466f83a5043a08fc2db820d1b7624f42a680df049d08761d28cdf129e265412580010a960f9c6a98abd04ea08741d485c5071608340d68d8b1d2e176c49e87e70a9a093e0d381468497092c589845d17c9092e22d8461162d092608983a4847313d42738e10844b2c4c4cb851c8443152c6598000843f08ec1228502843b322c1a841fd8efa159455241fb87020dca0ecc74d1d3e20ea0d9c58d0f4d06ae0a281a78cfa19fc33488f5034e35cc0cc8a10834f10c44ed419b95f229a4568861d05463772005c431001619ba0ccc67d0cfe19a447a8ccf01a9062e0638d2e82ff02640a341778a561542008c07d002101e606f807882e70ca40bb41658bd637fa012c5150049054e014821c81af036406b40e1839e1d6a060c4d502fd02fe2298420816f16845f64079813e1b3a03ac5f30ae501b62f9870680cf140434f405f93de2dda000c0670002017c091812b022a152c1f385d90bb608dc3bf83c909c2031402d840f01e619e433d866d0cae10c43a78aa480cf01b402f800101d2176c70c80750562019c08980ab12be1dfc2c881af0ece01e46b284e080f30fd42e0891b034e02942dd40678562037c70c803107ce26741e4811901f204c4270845d028e19fc47a807905da0cb419480571baa019a03cc767066207dc03c407580be152c11b406d8bb2000202fc00100be045407485d90b96176c2e9887f1c32054c2c88075030e0e946738cdf00ae040c12b84b5039e07ec1aa8d8a80bf02dc036800101d217642ed858102263864041813700be061c040805705da0cc42fa82ff1d3204e205bc11900da02fc00080e90bb2172c2ed858101f603e402f8187074a13ac02b82eb02060aa4198407580be0002036c54b016e046407d800102e2017e2ec8766800b0fdc09c400180020014676817080a3237c459843f119500063b385b700a201b402f8915000101b602f8051022a001409c40018a96000431a405f8002152c22a863480372a6c54187ab15450006313801b00a2045403a85fb0bfa1754036800100a20cb40d5840712be16dc2f7800507e604ec2cc82ff065e017c16883a30316244c0ec819d1a31017e02f803106aa092c3978350800301d4028806d000a0454203895f035e175400d8ced0622030468c832f064e04ec126834900022b8c1ef8486800329c43f383590002123420c85be818317bc06040cf8916185a060c13b04963462036c051022a001409c801b80a2045403a80050baa101c1fa83f707e217ec2fe85f70bde0c440d58083065a0c9c03e801b074636f4168806d070e0e2c259818b08aa1e3c13683f1085a33b40608031010a04d43978359086602b464687390da61b540678461043d033e1df8e47116e12f445a40c18fce0fd422a8137123e13e4342864708c2033c211842a8037020404187e7080e0fdc1f8845519da006c09a895f1a3206bc0cd848b06c6250c1ac80ad14e60f3423083cb0c76299a056c4231109006e03e808101060fc41fb81ab0b321f9c1fa8455085a33b41f3813709f20ccc00d8361093a347c0b28251053206cc0608359086605cc1e980e1089a02b20b9c91f028a0f0c33e80cf0cd213c46978a8280370d8c0c5801a819f29dc5c08a911719006e00b801b00ae0b2c0ec40758a9602dc028c40700a2033c03a8005074a07f4094812b02821e22028c5b702e6033c03a800519da0c4408c8cdf0ade0e940c381510386348c1b1801b003a2cc46d781990c2a1254693834500a1070e2ce84d50bbd05ce03a8559019f001406741418b6e06b42ef84d50419033e2a58855023102b623186e31ce901d60fe854b10aa01d40958129015a16f459640ad83fa01d405681290062152c42a85cd0c6a17f40a88ce719be070c067894304aa024a03ac1fd00ea152c42a84f30baa17340028ced0282115431a84fd04d217f41ad83f5074a339c0d58cdf019e0ea4622825906ae362c68f825102e614bc11289f316e60dfc5154173836605ca03ac54b03fa21542ea800519da04b403a86350b7a186413c83a5019e061c0a8810306621694106c3631a460f742014103938a05fc1a6407583fa040c2fe81fd0baa152c42a812d0b9a171c1ad84fd04d20e946738cdf07520d5c1b18d8b0eee347c1bc825700ea100a0fec0050231070e11b823903730d341d2406786620a6c30a8066800b03ec00241ad8b6e160c48e840283332e3c30f89b8800b00143b38171823e12e20a7cb7714fa0b045b640678fbe29f2028c11f06b10016028812f0262152c00285bd0c4a245427384f5047100162a580510246019c0978131006203d408980fb01f2001411b854b0b9a09a427e86350bfa17bc2e384070baa00c4188814f0b2e196434c81710b16121a0b8c54b02e237540f58057033238c412a41718a96))))) (q (q (q (ReplayFast.packedGroup 6 0x163c334867509fe351421880f101a216c413843cb983e05844a38d8681a7031c16280d28793151449e43c3858a24bc6ab43bf944e0b0c50843ad880a001a182c51119221a5c10242038c4e1d9a086c10d0609041e22583ad1202114422a842d07860f2c45988db11ae041c23f83890b36272c4078e4504061ce443283c90dcd080e141850708fe077c29a83131c5a39140b783bf0dce32ac44386a9054e0ccc10188d88797112c71443c391960f0c616810687930ccc62389908787236c1e188651a5a240417981030792264412788dd17be14246d888d887930a0c0608e7509be1cdc39a82f910a6144c04385ab124a2f7c44943c390ca240414188b3101e0e240ef83130a160efc01184a111b10efe1798843049e009c37886c109c90eb6225845511bd0eae26484c71a3e13120cfc40502aa067a1d4c3db0e7a24d2186c30d09de0d6a1d2c0fb1b3d0e5e1438c4b0f26102a0f4c0eb038d02de0b680b6834f07a40d3438f913a0c5c406427984f222720cfc44b0e1e165c2e283491aea067a19cc3391081067e32c819f05ad089e07e8a968417089c10541b9844e06e21c5c2270955033611380cc86ff089c6894063844e018a10fc227043d033e11380ce853f089c14f4039844e00e21bec2270af50de61138cb68193089c0644373844e158a16ac22705a90da6113850286bf089c2cc43598a2e342a19dc8410676221215dc2bb1015071e21e81c6818314e40604245848a1c9a0a6c0db02990926039824885bf037416f41a18a8a0682154c5450551086e694821a86af06fc350431d8a220c7216fc1b505bd02f605e869c80031014000434d929a1ef210cc7970ef60c543e140e1842e0382031c21900c508be211880c835734640d5421583d609ca105c55d041507d610a81f515e902b60db88aa8137026c1174093812602b2145c28b14fe2a341618b54846b14e411a42bf89de15b2145ca7f05820afc5374189851606221a3c2dd180d0cd62658834865f0d841d64051891a0142196c0530eb901ae292806a864b16b40d440258c5e14f40124319860e21e2060c33901823932182c6071b510c0e655893b116d0b4616888f085f717a429c81dd17f50b26164843f087a22ba164ce3f1161052e0ca833b0a62120414085a902961c5437986ab07d20b22168c8490676222a0a5c53906760a04602814a859f0f4428b83a8859715146c342bb84c620fa103c50b04c6077410342b183be07843ff426f866e2202043c481010d000e27a8501069209bc6d683491b42000a137c34904de000a0d0c1eb03410ab63f788ff12510aa60ce84d1180d09e619b888484ef0f0471c420385b2080a138c5ed05061af2137c17b1b4109a61bb89c280070e4c1c88003003d096e2168333192d09660f68d0284af02741e742558b620a1438b40278672009c3784251871a3522127c89f11be0ce4421424b89da13d42b3424982ea025c5104245882a107a11cc1cf030908b602d805d13a5089627684f50ad501c60f78070844313bc27b856a842b038c06d8a84842708541098461143608b456b421d81b6051210acb8915d1084e3cd8b8916be08b4524420d8f32182a101c1a5059907f613682fa83eb037453140058a220012031c50300c607d20d0c1a104ad071e29583250821070e23f85ed050619345fe4197832e1484195417982f200820dcc1eb095506b6177892683570d4409b41a783ca007a0cdc1c10c95065e0b8816981f6046a0a0c0f9023904fe1c486dd1c7904ee43183191019041e21388dc8207237444f831510c903362ad80cc81ef156c6de40f586920b32067c397019b158428140c18d822c82057c26f04e2015a056c13f060604e2043c5e90b4e25fc65540818a2e134c39f83d50102021a000c0011cde38640b840019c32000446d800108462342047c8a50672211a013cc030e95006e6a681c2800b14344084001844e0014000801b004e152c19782751c32189c70682430bb20c9c1108311059a023c1ac83c5086602b444c8d071011023e1668a73015a0d6200dc54b0002001401385d50bfa088400d80b9022a1ee4632808783720ea200dc54b0002001419780270c4e175413a801b07ea323c3c780050002152c19780270baa16dc2f7859b065a0fc45668c65188a0fd42168e190c4e17642fe832704420c44043811301ea04cc124823919ce122413b80ce810f152c13a825f07ce04dc08c8333048a08ec1a480731cbe16540d78087020e0d6448f87e7079a192c33784610862297a043c26d0aaa1c2c384869117ee18441ac85570846080c490816f10e9006e110800106220014193832d065e152c2db80270bfa2fac2ea85d90c4e021c089859b04ea08a41f383a9074a337c1c583631b1637440e68d1f127a0ab4169801b06b21f9c4ca83cb08c225c43ed863a80371f9c4ca80f7011e051c33e86810cd21e9c00d408f9406292c6b98ccd1361021e2a58c1104e9009e3b38004803312d40474005844200042a58005006234cc00c82470482090c7008635004e0fdc69a81310232020c5f58087082d009e2a58635006208840008027022a0e94730814102a1009e2a586350442000401381130275021e2c2859f1d39009e0578031074a16dc20381ad004d00660578275012609ec10a80c100320e3c1b183a2800b386411080010a96021c00280b901ce) (ReplayFast.packedGroup 6 0x20201fca7d000228dc016803f131a014c5c7874101d22db403380131a7e2ddc1618b49049a01a42188135170e0fa45ca4069816208dc28b806880cf002c57786690cfa019c04f805480cf29f40058cc315dd014e53e80c300162bbc0538001146e014c0978b77029a2db407480db007e04740a3405380a62e5453e800b15de029c06d802b007e2ad46618d4f0456198c34082bd170e0f9c1a18b6d0fb21d145cb89311691014e53e800b15de029c06d802b000228dc016803f026204d405c8ab516ee330c37c8d4f0cc61a0c5b682bd058a0f9c2ed810b01d22d245cb857f18b60402007c29b0cd23ab417840019722003c55a800b15de014c0998b9500ce044c4fe845d00f22dfc1dc800112a1019e5b8800b15de003c55a805314fa036c0998b95172200fc033867d0cfe19a427f87530f4e2db41f3834280a729f40058aef01b602640a2867d0cd22e4401680c31a0234fc14d82bd11f2053a007ca7d018a002c57780df01d6023402e8099005202144c481370666025433e867f0d06163c334867509fe02240c5805301e214ec2d88271050a003c0f084af0d5d02560058aef0132110a007c3e70322064c325800f06ce0d4c1bb8b86811b002c57784a90b1e19f404c8145001602aa029c0db1949002e53e80f3172a04b45bb805316920b1449780f3172a04ac0938ab5025a2ddc005805316922e440738a370462094c02e802d007e35144d8808d012a072c4fe857f171e2e1c1ec836d041201343b94053806600b40a8400b972203cc5ca812d16ee04ac51b802d007e039c00580bb00ae27445a4825304621dbc3b4845108461db2005c02d024a03cc5ca812b171e072c53e8a37170e014c1c0800a81e700b45c880e701e628dc018878681e729f401680f307d22e1c092c03502a103ce016815101e629f455a8035170e0ee4092866f0861049632f8d691aaa056c4fe40f3824628dc0798b8f076a072c5c880e714fa00b401f80d901861f145c380350afe08244fe8d690cba19b406a83e7021503ce0928b77024628dc5c880e7085a29f401680bb0afe274402b8b871692094c1f48231058a1da4200875e805b2e440168a7d007e1dc41f3800102fe1f7a02fc05b0ca901560a589fc80a72e1c30f83b102562e52016cb6d00be2bbc0d98b8f014e075c07981ab00a601542c88b49005a06bc06f8a308367052c07941ab972e0e140adcb8f02970e745bf40f396da075c5cb8b9101e60e145c7805f15de27f404f8055029629f2079c1af16da014c02a8591169200b402f8aef13fa027c0558bf880bf014c02a85911692073c0798123021e04940888a3713fa07fc02f40f3835629f402980550b222d2455a81b3022a27f406c805b03922e540ad840f146e03cc094867916ee19b406941c994fa04ac0968a3716ee025c1e141b3956a29f40e78b2b00a601542c88b4916e20a946ee80d1058a19845bb8675025a04a45ca8a37081e0aca0d5c0c314f905fe1508b7082b72ad402e80c5022a27f420780f3136e19ea0abc33b11a902ae06f8aee807f00fc53e40778592235421d88c8807f055401f807708ca2e4203bc07708f900fe5778b9516fe055c22c81b3007d01de57780db171e11e4322867d0cfe19a447a84ff00ee2ad40988a371ae627f40898b710186034469f8d4105360a9415e8b6d165603a40ac407795de036c5c780a708b201dc6a789fd0156029c33183e701b6191433e858f1aaa2e1c4cc8b7e815728dc23c8031015604d45bb814f058a2d240e4864e8297036c0a58b9508ba051c5bf867d0cd21e9c0abc3e707d225420a5c465088604763fa867c82030f2c59540b987022e445c38b7f07ea2662040c45d1729019e22e817e8097012c19180808097012c14b80fd12f9012e191806712ca14942fa804b0616087c0a5404b81060c8c0f389bd0096019c35d870512ca073429281010172007c135836119660e9a025c32300ce1aec0f3870512ca0734041804b02b6147c08e8361044d02e607e81010172007c2af832e82970c8c033808303ce26f435d870512ca07342928e59052e02e42af89c48173019c13d80b91a2a045c1b08a96816b351c4368dcd063102be1d68742810303e4675404f9a3e170a017c15508ed001631983d1000a135c01784050f7e112c4828156805f18cc6a383d106b2001425d8719081205546e680811c7610b43d187c3009e14cc017404f884e1f42017c4270fc500762d9862c800b0554027863307a2092c16780b50a2e0e8c2b38541000a012400b8363004208441394005809e18cc1e8824b059e02d423e8409150e18fc34e80050b72219c2c282d2800b013c1e8863308fa1024057824b059e145c1d180b50c7e07346688363003a1a740d78a87080a0d6449e85670a82149c27b853f1a8e116435380050b3e1a1c20b81ab022633da002cd19005e1f9c1e68351000a396c188821b02960f3c1e98319050219240b782c3163a2c7c5788ac487a7109c40643cf91ca238442288c3060e22d210dc7e7079e052c10d8319884e218a10dc7e7043629b20a5c9090632231c42488e9029623c218cc87310f620c418c8870879f29745448af115050f3609b83cd01f2044c0ec8ca91519001619983511cb60c444458005079e109c44843cf8f3216ba1e6c13701f2044c0ec8ca917321d8c3688b5484e30174061867d0cfe)) (q (ReplayFast.packedGroup 6 0xc60038056802f14ac1574007800e005c6a387c3084e01f200bcd470101002e5ab82c3173d001e04a87c3000e011473783d8800f011c003800b0f863734038400b8062002c01a85a30c0a26143bd87e10ea21ecc0b78b3f16820ecc3d14007808e01ac3de8017000e26143e140078f5e10943d4804700d6001c3de85090f5e1f1c29585e90062002c0228035006601244f6827d0ea200044a682530f46194c1998439137e2f5c3738177076e1ce40fc86fc802f005c329836317a9001e3d1804700d602143de8031006a01043d783c508aa001c5f040858f7a02140038c1a810b00d42248d8480d71e8c0358085008e02243bc8e630f85022601a8047010a00c400580ad011208c43b2406b810a011c04686b9011200c40058035015a08c404a81551c5e03e43b285410ef2159c25d87970f8e0cdc3d287810dea01ac3db408d806200d4020844b006200d40208451011902b65e583b3178d021601a83bd008e02146eb834f0f4602243db8781032a1d92042c0850f8d0226018800b006a00cc5ae83b316c5021602380350062021402087670f9e001421487ca810b18240238767000a02240028094808f0214023809588521eba046c5f7030d011e04680950f7a189c02340ab8b36272a023c0470b3610b402280490a420e7c6c4835b13960c4413e87a30f2e1f1c2968751006600c4716877b0f020a0c06087650692094a04ac08d010a011c3f987ed012a150c3f884530fd202ac22a87cf07761f5a055c3c50f9d02560428634811b0214023862f0c5202263fb8035077a1fc43f6842d01121f5c21184510fd1022665587370db20c943e74085808e18c4040c7c3084e111c3d44071884e1ea2023c0710c561e8c0388035010a0224023843501020fec6a587d08103022421a8c3301560202023c071010a023402380950157001c22787a8812b00d401886da808f011c01a80310fca113c20586da811b18a403840899a961f72042c4230f5d01c60388085011a022421287ae811300d40448d850f49022604287a30f8e10ec1c48031011102363d1838900621fdc04680950fae18cc3f9815503d204e204ac0351b09023621187ec811324ec39a8c7d02aa390c208408580e202146e587e8810b10a403e8dcb0fb901f63d4803102aa393a038c07100f902063ea844f0fc901f631387c680e318c43d18031006a1ebc21c84230db61ea415c879c80d700d4019853d1b1d01a62968e4880cf09d4751800080ab167c146835e805b09d4000401580ce00b43e18ca908b20c4407d838d0a4a020c4f6801500aa1802033c067020500b60168315043232a4188838d0a4a020c4f68069114a015407d860080d332a410c83110a960054033c31102aa05a202ac55f13cd00b643680b5067900564f6808319ba32cc07f806a801f01f4038400b801628fc0168a3b1422011c024801513a601540888a21049203640618c491a02003c33e40559422284c0638015045a274c01a8a470066289c02a80d900be29540aa812d0f5e2904069866b084612b202aca13002a274c0168a3b1422011c0248a210492036c3ac8145057a19fc17884ff0536034200ac00b147e00b451d8035148e00cc5138a11002a34a407081151446288406c81b114860e74527896b007d002e02a806900160c5c04187508017002c51080551422019c14d80d10cce1b0c087804500920c6c0fb8a43073a1e5c4bd825903da0afc1a6800080f3245c000406980ce168c3e1406780aa00cc5138a1100d21acc0334069805a28ec00a81f70472288c152877a80ab274c0168a3b006a291c0198a271422011c00a80551446290c0348d7f14ae12940ac85c30f6d01a600b836314220a6c06886650d9a00cc5138055144600b451d82ab01b2002c5108311006a291c0248d29091e308424b8a57036e12941c1852309860004029c54b1ce1002e18881430242014c00580679446012400a80830309002e50880db006a291c0198a270362290c033800b0cca0e742378a4e80cf00cc5138a1113a6015610086b280a7014c0ba805512d5014e14d8a1101a2199406d8035148e00cc51380ad14ae019c511801700a5019e14d8a1101a2199434480db006a291c0198a270362320c23789d3149e01561ce8a42807f0e04518402d806628441df803f005a0054024829b0546288c0c28055042e0a8451f405580920a6c00a82a31446061401f8033077e289c0da8a1101ba00d452389d301ae0a843378a3f041e000405088ab14ae35fc521403f80aa284401a8a4714a60fa452a846500660efc033878b078200fc14d83eb01ba0b6400a8049127e250469482a305420a745118a3f0e2e1f840c286e50e92083c10b84630f1a00040ba836b0e6501560338a1100660efc51381b501ba015435a82e080cf00fc16c8033002e16e416985850bbe0a8c511805399ae290a01fc053142200cc513803f00aa1ad416f4055806a291c527838100660efc50883e914aa294c51381b501ba34a4237864b144211a43c583c70f09014e01f8a4f006a291c01982d9059a28441f48a55144e06d406e82df0d6a11bc0968a20807f00d45238a1114a6011c1f383e913662952016cc7b01ad002e15280d080032e4401f800b15de1f3401f800b15de29f40008a37005a1d040748b6d00a62ddc00986690cfa1dd402a4053800228dc0058aef026a) (q (ReplayFast.packedGroup 6 0xbbc2514061910e237c42188d911660c1c460402b8056315c5f781eb03de0a4c376405d861a232a02dc0e502b1016613a807880170cc4654800a808b17b412a403f8ab6033a015c3490171006e1438c56803300d438940138b6a0622006c29f0319002e5df8a9301b226b400c800d08b2004c57f805b0016051c33e867f0cd213fc2188d3f01a20a0416d8d09173e1a942ed82a7037a2f0a005c00d00262bfc02d84591526036400d800b177a11945e081470cfa2ecc334843107ce0fa402c400b801a004c57f805b08b22a4c06c8381070a2edc5e181470cfa19a42188d3f07ce002a00dc00d00262bfc02d8459152603646bd401382aa00360098bbd1526030c06c800d0f420f9c06a866f0056006c3ef402b9526036401580410bb600045e180a9070a066a00dc29b152603640158b9f07ae00fc00080a9037e192c1c28bb301ba2f0a006c013177a2a4c06c8aff014e006c55c86450cfa19a421883e70019006e57f8013177a029c54980c301b2006c1f3849101a9006e57f8013177a029c549834305c62a4c57f8bbd014e2e7c37c8baf057a0b0c5ab8d67053601741eb401380c2046c0308ab9152603640098baf025204b451f8bc1081e39441f3801a802702ec07380311526036400980bd008e1644078815900022d5c59c809b008a28fa009c1af152603645cf8013058235ba030c061021e280403283e71526030c06c80d50cd623d46b98123147d018603283e715fe01f40308a0080fb2a4c06180d900fa0352006c343173e2a4c0618d01043a0f5c006867d0cd234fc15e82c319f22d5a03ec6690cfa1dd2032c01b024201861ce8bb280170af454985db1262002a02fc2c91179016e0538bbd135e029404f809916e2280451f805b1a3100365cf80e3135e0a6c1eb800d175e004c334867d043a312405380a5013228045de8b71147e016e123823d05a9003611480e300b62d5c16181b5001a1a0410e8099025e28fa02dc2291a3e08fc0fb805a80bb058468f8cf9189a07dc114805b86ae000202cc999176d01160948123175e2ae416280d30d1a057a01fc1cd0089006e23887a08033269400c801b0241006600c8937007e267c00d892d129605f409189570256017c4d34019890612144a580c30056006c49680590c7219ac32d8637007e267c00c817d00b610c469f89b106ce0af41148153032225cc67c896902fe06ec4c080bd131d016e4a580c30056006c4968059012e062a01fc01b125a252c061899b00561214241835506ee0f9c01f893700b2243201fc05b13360d5400d892d1ab2269c1bb83e7007d016e00d892d0032266c495809f0142025c4ad8981126e0e540308d3306e500fe4a5817d0862066433582b511ea256c6b88192803700641ce899a8033268c00c895b014e266c4a5817d0906006c4d3845f0186051c33e86cb0cd211140c18d2e803700fc098801a807f252c061801912b624dc4d1899b02fa191433e86cb0cd234bc1f381810702061200dc9a31296255c063801b126e017404e401b8032256c4a589571346029c4cd801b00b624b423086631a9e0f9c0c089a30032256c0be80a7134a252c015803f035e05fc4af89811a3203a412182410515006e4a580c70056121424186390cfe00644ad894b1346029c10e40199346252c0158485090606544ab80c7003224b4051805b0c6e19446b840199336269403e81af016606544ab80e71346252c015817d090211fc1d083990036006423487a1030e33b41fa832b1236271415480ff1a3a207c2a389a9130209840654019933626944d1894b02fa269c207819f1ca2267c49b83551a460ddc68c893d07e60fe41e484cd033a006200dc99b12960f9c3d0847308d2269c1f4899f06aa348c48e8065003506564cd89a5129606541f387a108d2269c1f48180832b252c061802b090a120c218866b0c72043c49680590329067e241848103f5065609189368327048c4ab409d813a266c4a5802b02fa12142418639031619ac1d980d50307060c4cf418b890a120c4ba41878b6e102a0c2c48309020ecc1b8417f837e07040bf418387ce26620c0c999133d05fe4c785db1351037606e8d7f0f2a07440b1807d044505f606c894a817315140d28bef18ae09741ba8091017105d6634825b0c1505ce2db890a82df101423a415b87c6007a0a6c1511a8e05320a8c42311bd053e31a8066829b109c478414b8b360c9c6c44145878a169c21c882482870c4426c413383ca370207ac60900a232ac46781a519b2175c07a400985ca05f400441278db20c92024c59f05120124343410b877a16d4267859f0736177c1fa877102160bbc2bf4125862e077c182411d89aa060466840d781ae012a08ac5391cf501561898026800f001c02a404b800e012a089c007033d0436003810c8223001c1d44109800e069a05ec00701790406003834681ff001c16e40f3800e0912078c007035903860038dae81bf001c3a340dd800e075206dc00702a1035e0038172818b001c39540b9800e1c7a03ac00700e902d6003871a80db001c03640b1800e1bfa056c0070ddd025600386c8811b001c24f4089800e1afa042c0070d4d0206003818280fb001c1044071800e0dba035c0070d1d015e00381088093001c27d4047800e0baa022c0070c450106003860c806b001c3034033800e180200fc007003d) (ReplayFast.packedGroup 6 0x1be14b801e8083245409c401981f600646878453002e18d4236811a8033006403782e901b5006603a86330bae022c0208105044a0062020c041032d022e045838b002e005431485d90121022e19680750bae08840e9808f0116079410a408f802e01d42eb82210082005431485f30b92173c2ec80c9011e02461a881d91759023e28084ef043e08f409b408b83a60cb42f9829906fe0f84084801f03de09ca03ac06b0ab615841c680750116173c2f983690c52175c73383e307c202440b181eb011d0246084801f047207bc047cd8b06a207645d5408b802e01ac00a4075808e02ec037c633032d01b6173832918a501a600b88dc80b3005c4694055815a210201bc5410a2e00dc22b400b802e002a027c017118d00de07d806c804b005c31a80588027004c1fd4017873e00dc2118025002e218a012ce19002e00941cf8860804b166c01285a9009e10dc1f38e6f015603ec03780750116327c39c87370daa1b646c4839f06220154053850b002e216c034886b064a367c4344055873e0152045c02500de24ec39b86d90e721a6c73383e107c616242cb859b1b120c441cf852100ea0c3405585a9009e10dc73785e9064a0fb447383650166004400f83e50562023c26c886b100621dc4178235076e1c8203ac30d073e005c42e406f873e005c42f405d824e1cda02ac01701562002027c39f006f351c00b8864804b352c1cf801710dd008e13c88d4802f080c0128037002e372c46a4017806e009405580171b96203200bc0370046386400b8d4700a238641898e6f11a2341c4428283018221040158087119d008e01280370046372c45f40238b52005c0128037009e10dc02a829b1cde008c45c805c804702ac23f84811b9621044668023119d01760128017006e013c21b85a9050617b44bf860a809f351c6e588ca806f02ac6a380b71a8e10340288e6f029a005c14182f301560a6c0ef8313006e108c46b88b311b60e2428584a101222364011824e806f0c4c0ef828308fe143c05280a70182108c6a388d9110e22cc46d884307121c7401588c0802f005c454830d029a235200bcd47002e00dc46b8321113d00de01284230296372c44e4017806e013c00b830d1c2a030c4424017809e02ac403889d0186005c43e404f9a8e017444f40379a8e108c05440258156013c037802500ea00dc403830d045d00de027806f00ea028c70a80371cde229201bc04f00de01d40518e151a8e009421680bd002e22742f4859b0a56022c45180b9107207741318d89062200dc1c48898802f38542878e1901f639bc44d8899114a02741e288a3002e367c04f40a3817a009405180c310fa0c3444240c3829616ac2f4889d0ece3864317889b114a15a473540bd8296228203ac075009e01bc051c423004901d6216804f0506021c216804f0b3636241888075014e0a0c060852100de02ac14d80c31c32399c00885970b120f841f1801f018e028c05e40c7908a0f9447040c39a8e233c44280b9108102f645f883f11060e9446240a38b52070a03ac04f0506166c6c48311085a1d9c060862f0a4201bc0558811102a1fe4051880d1c3203ec1c68075101620242a285291025028e05587670c5e205403788110a0e013c01280a3097a051440440a3881a013c6a380ab0ece18bc40a806f10220a0c2cd8d89062210b406087f9004a17a440980a30e6e02e440285ab034502e60158456814739ac65c81151016201401587f88117169c2718703193d009621680ab1a8e203c46b814b113e14d404588d9004a041c46d8e691181022e6a380ab0116203a037cd47014601bc054c14b113d01be0378e1901460c84211889c80df028c28d804f085a02ac6a38457061a39bc44f88a5100e226c44c850b1cd60f142d487390e6e005c36a86d904c6394c41c84bb106a266403781a91145028e6a380a3081a02a422b40b7901e103411740a98146013c0548d47016e108c46c40b7804a108c08340a9850610b4052c5a7090232ac289873681470a0c28d804f0bd210b42cd80ab0536351c0518e19101a22c418987670a6e38b406088851082029407a88cf0e6e12042d3871681470a0c02785e9085a166c6a38d890622030405481df08ae1d9c2cd8d89053602ac398804f085a399c1bb85890166028c04388b6814718bc027842d1a8e14dc04388e711b2231473585a90e721cdc39d86d90c82028a059c4cb096e347c63240a39a8e239c46c83c501460fb41f7826504ce118c1b38d5a815302ac14d880b0ff2008c40486d71025013e02788d51a8e0542027c0a90a3610b42cd80ab05360c3470c88a9119222f42f682830dae23ac2da84cb066a2664632804f134102a66a380ab1032237c216829b11ca143c0a688d5061a386473788a9119222f447783130a5223ac2908e67002216d42cb83e107c6007c1f2884b1d4608cc3888068814f0cdc65f8c030c1d027e1318838812314dc04f40178b52110400b400f8122003a052c02b0fa5028e28583110d2a1b5405b8204813310fc04c40a1861204f204fc1df071217a467d85790d821cd4745409d9cae1bac271409b8b6e0442004c32900122d642928083012a04cc070409982ca1ce465540979b2a012a03ec9c5010628f203cc84b00f201f421c883c80fb210c03c807d107e110441e407d80f220f421f83fd108101e6373883c80cb)))) (q (q (ReplayFast.packedGroup 6 0x2e4061802b051e021a009c333006e029429587390e6a1b4c63e842300d202ac1c4841101d6055422580131c3e04f202fc43f0155016e70c80e2806f352c02c80af006d014e25d805280ab373402c40539ca602aa024c47504ee0fea00ec0af003900f62cf817b01b100ce1c68525006500c605c8dc9009d00b603b805e8053068c065401b8002002a001c02d00060cfc0054003805a0cfc06480b303be142c016870d014a02ac00180590132006c05c4003800200b401c8003072d004e225816e8007111c20d80fb083a0f8c0014001822a004c01480310002014c1a88839009222a4173859f023e14241998c2f0b0e16a439686d5007a12ec00b889a80a701c4000c05b016e049c000404984c6201a018c02900260d1401880478852227a018cdcd00260d140148427113900a60098029068a02ca014c1150026014c2958333004a0304016804902aa019c02a828906821a1c18f806501f2011c0ed84f703e207cc0a08e87010a10b423584670c221ce434d86d5046a055422c8593018a040413681fd01aa01ec083803101e200f41c282fb035e07d4014408581f205546b0813880cf004c05940498b6e01240594053814e0d140338024802704541998013010a00941a4809500a604840344053816e00042cf80a50a56034c40285ab1a1a0a1439c86d50aaa136c26e850504da364425d82fd093a047418880eb019a014c08b40d38a56142c2aa870917ee34340614095822a0214009825f004a0d240518e191b96399c07d842d026a16241f0800f000e068408380a50156013c18180d30e461cda042c013022a02140524067812a019a042c08503be142c00983330a56373402c80ab071210fc73b85770e6a0c4463e8155082203ac08d40858192004e08a8333010a0494295831d002620140918333022a0214092852b063a10a440740138692004c093c429111d004e1a4812506660a1c179859f05ce047c295831d0a121a4c0bb85af085a16a42d382bb0ffa10140094125866632541a488191c662232042c115024e206408a8127066604a40008067047608fc1a48e2b0852109c092827f050a225446a816d02d60212094c0b7084e373446a41278a560ccc18e82f30852203c09188050692049c08fc427023d049e295831d0a121a4c3fc412385e6109c71a811f9b9a0e3a014c3af005104561a78115005a186c6e5811e82430f14055411f805a18ac05141159a9602bc214847a8223235444e857d1109022e2a5808a804b152c01240939d06024a016c54b005900160028092802f152c00b41098a960422085c10b0125019e2a58066821f0eac049401d803a024a001c54b000503fe128809281fb05e404940f78372024a079cd490125039607b8092807f00fc04940db82ba024a010c021012503662628092816b02d404940cf86fa024a066c54b1b0503062a580d8817f126c049404d809a024a05dc4d3012502de2a580ce8153156c04940798a7a024a03ac5170125016e2a5827480ab016c02a80051085015602a8dfb00aa01e403a884080f3010c4258093017a20ac07c805506161fe4491872517ee389c41f828f106616ac739883c80ab010c19980bd00f21cd431e80551056248c02587f880ab02f4213805480df0a5403740a380d2108c02c409f887e04fa023c31f008d025631580a480cb0c7c0324093814610a446d8dcd11a2109c051408f820a03ca045c85505210226242814912b9021e07f80b280ff17a421b8dc90c2501c60aa80f9063e046a020c59d008201c42f0407d80ae3022038c4d3019d011e07e811a808b11fc0224043808602fc08140418bc600642ee402d81b200b201dc52d06f61b54249854f1bb205b41e0825f00f900a60148256806f108c03440199b960064056801900e2010431482e700760d4422880368077011c03880410c52114407d803b026e00dc68c404180e2033c2e4804708a603ec020803a80e3011c00c82ed05de1764223809508e9001e2f9815b000d011e00c82ed01b5006600c8047021e165c0388301068201fc072812d0116022203fc019008e043c0388341065a03ec2cb8da70646370c1ed85f30bb20c0419980bf02320d740498d61083a10b422380cf077a03345f8811100fe021c3928bf700f1021e043892308521fea043c429105901fe06080b7017602a4140808680f7201404f808f00f60c1c03f411184260182049c3930826024a087c0470be600641bf82ff00eb03ec03a4017802e05ca084c017029d005600b8014820f005c1564103802e05c207fc017112d03d600b82d081d3005c08140e3802e047a070c01715a9037600b8b2681b3005c48b40d5802e240a069c01711e5034600b84a6819f005c31a40cb802e238a064c017102d031e00b87c08187005c44540c1802e215a05ec017109102ee00b88308173005c47440b7802e20da059c017114d02ae00b88ba8153005c42c40a7802e22b2052c01711e1028e00b88ec813f005c414409d802e0cc2048c01710d9023e00b881c80ff005c40d407b802e209a023c0471ccd016e00b84291091011e6e5801707c2006419883e30212165c2e485f301f6175c2298447082618d406683790416360429e80470232023c096805b038a0b5a023c109042e01fc03d801f02d6011c5f8408f84161462045c1591ada05aa03ac0351d0a03cc18783910726) (q (ReplayFast.packedGroup 5 0x34ac45f813b0b520b242b84017812e0026004801701060e3407d8dcd0116046200bc009002e002c0118039003637341cb402380461cd431e80030012009470e84291b9a203a011c003004614ac00480251d12201418e8e19110624ec1374023803a000c011842911bd008e6e68008802f002400e8dcd016d002600e80250026000c28488d50a56008c05b88b1001209e44428111063a16ac744828510c6203439c87370b3e020404686ad119a00ec02284bb097a22fc4678017058e301a004c013000614ac4588509005a218c173802b0672210418e8693101a0c446bb8008805700ac1a481130e72319c45f8c5d031e069463188ce805b0d2c67888410e4a2fdc458802b9276044c45f4023803a004c46a852b004a000c0178023063a203401587390e6e1cd41bd82f910c6020419488cd085200b44658885080a011445f402d8ec212ec6ce8c408057004c46a8e7518d616a445f840500a1008e00e801311aa009400185090666008c19c802d006232ac73488cf005622fa018c7350c7a33c46238862805b00b40898050805f007400988d50a5600940018509005e008c19c8c4b10c6002c67881e30e5a1b5465788cf0902169c3cf402f979a004c012801d11aa0ccc01888bf005e040a018c0130a56000c18e880d0b5231ac39b873505f2218c0408c4b119a0114442401d9a960072012c013113a000c6e68046803b00740814013884e000e00980030205004e009804f006e029400180691cd61cdc36c84370b520094014c0e107d900961c68e4b006e0294009804f0b52000c0348e6b0e6e1b6421b83ed06ca02dc01480dd0e721b5402983e105960d8c6cb8024805316d42ce84cb0e920d0c2ee400380aa012401b80a50026013c29587c90e721a5439b85a90156027c07580590122000c04b8da3028602ca001c0910156004c0278037014a032474780b300520d040014029812200dc0528013009e16a42f480c300520a042ce873104d200c202cc037014a004c027852b0f921ce405585a90092027c075838902aa11640638df7000203246fd80b301da03bc72284830111012601b80a50026013c29587c90e721cdc0558389038e03ac01b80a50026013c2d485e90092030c06880f501ae37b40078e5d0122161403787310051012607583330d2a00dc05280130a5617a400180b3010e0bdc17a8e1b01962f7c018400382aa035c6448dab067e03240018311017a0284103846b00e6339a009c037014a004c02d806907fa017c02c40139c32040c70c8059002600dc052852b080a05542258e750e721b4c05583890091004e0098e1900b1004e01b80a50a56004c3058cab0b56) (ReplayFast.packedGroup 4 0x4a005c00b001f10a4004400b814603ec000800b012202b4059801319da02d4687804f017a10b408585a90e9602ac02e80b88017003c0fb829b0016005c08680c2802f00240008281057a04140098cef016a036c027801700fe02e2007c29b002603240078451009e008c02580150166006c26c40238002033a00ec01d0081006e00e8086802f007407a4013803a0292007cdcb020500260818009000203ec05a40098012386400e8013001e0182009c013021a0022009c01d00d2237c421889f00260074421889f11be003c46c85a70012005c0748865004e10b46e54017803a002400780fb00da026c030400f8002002407d807900660074007889f1086237c03480138c86203a007c001001202c4407800f11ae11fc00e80690a22210c0ee800901f6237c29c85e700261cb439286fd17ee0e1c0ba89350b522302009c0690012248c0568864801f16d4026800f004234ac67c400f8b3a043a004c8cb084e01a2002c0e308b2102c073816880070014000c0030012010c00b8001071a01ac682808f1b9a0c442168333068a05dc08440018012005c00080f90086004c001850911aa2034295801b110a16ac09d8863124616bc396815706f6003c72e858500de1cc45fe88cc800300046fd401b8012010c00988d50a56005c0018509051e))) (q (ReplayFast.packedGroup 3 0x6460480b5002e160c2cb83e106c6043c01081c505a5001673383e1001a0d8c6cb8007001e005473383e1001a0d8c004809d000a2ec2007c00b1cce0f840068363000204142f9838d01e6024c01a803e801b000473385890b06001c00580190be6003c00480bf004200741c680050ee21e8400d80fd013a00340878d050a4e1e64216820d0e6e1b642148029009d001e0118e67000201d400880ad0016165c2c483e1000e03dc1b18012804700040058019017e02ec01e836100fa015c1f18cf301be2bea00dc3e107c6015c06f8118802f00044f680a90065004e00080750be600641c682b701fe0394031400f801e) (q (ReplayFast.packedGroup 1 0x386408180010016006400285b901f6001c05f80010be6002c03a838d18120394008859707c20f8c1b4801f02ce0b4a003c00101f6002c00285b9000e) (ReplayFast.packedGroup 0 0x30206))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20020 : (runProg 6 (evenMask 217) (s20020,get4 s20020 0) p20020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h10 h32 h42 h46 h64 h74 h75 h78 h79 h96 h100 h102 h103 h110 h124
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u38 := (R u102 Z1924 102)
  have u106 := (R u42 Z2136 42)
  have u41 := (R u46 (R u42 (R u10 Z2143 10) 42) 46)
  have u44 := (R u46 (R u42 (R u10 Z2149 10) 42) 46)
  have u34 := (R u46 (R u42 (R u10 Z2154 10) 42) 46)
  have u58 := (R u46 (R u42 (R u10 Z2155 10) 42) 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have good : Claims4 f s20020 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5075 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1093,(R Z6847 u64 64),Z1093,Z1093⟩,(R Z2240 u75 75),Z3206⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R (R (R Z5432 u32 32) u96 96) u103 103),(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u57 Z1239 57),(R Z7241 u75 75),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u57 (R u53 Z2518 53) 57),Z3471⟩,⟨⟨(R u78 Z633 78),(R Z5734 u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1475,Z7455,Z1475,Z1475⟩,(R u117 Z2751 117),Z3803⟩,⟨⟨Z905,Z6453,Z905,Z905⟩,⟨(R u4 Z1825 4),Z7667,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 Z2932 121),(R (R Z4320 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5170,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1125,(R Z6945 u64 64),Z1125,Z1125⟩,Z2347,Z3259⟩,⟨⟨(R u4 Z346 4),(R (R Z5515 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u10 Z1300 10),(R Z7280 u75 75),(R u10 Z1300 10),(R u10 Z1300 10)⟩,Z2610,Z3548⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z5827,(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1533,(R Z7500 u64 64),Z1533,Z1533⟩,(R u117 (R u102 Z2787 102) 117),Z3866⟩,⟨⟨Z956,Z6544,Z956,Z956⟩,⟨(R u102 Z1969 102),Z7699,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u121 Z2977 121),(R (R (R Z4426 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u4 (R Z158 u2 2) 4),(R (R Z5239 u32 32) u96 96),(R u4 (R Z158 u2 2) 4),(R u4 (R Z158 u2 2) 4)⟩,⟨Z1161,(R Z7008 u64 64),Z1161,Z1161⟩,Z2418,Z3337⟩,⟨⟨Z387,(R (R Z5618 u32 32) u96 96),Z387,Z387⟩,⟨Z1347,(R Z7387 u64 64),Z1347,Z1347⟩,Z2678,Z3596⟩,⟨⟨(R u79 (R Z757 u75 75) 79),(R Z6099 u64 64),(R u79 (R Z757 u75 75) 79),(R u79 (R Z757 u75 75) 79)⟩,⟨(R u79 Z1591 79),(R Z7556 u64 64),(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u117 Z2836 117),Z3915⟩,⟨⟨(R u4 Z989 4),(R Z6670 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2030,(R Z7767 u64 64),Z2030,Z2030⟩,(R u121 Z3039 121),(R (R Z4463 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5343 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1185,(R Z7196 u75 75),Z1185,Z1185⟩,(R u46 Z2469 46),Z3412⟩,⟨⟨(R u10 (R u4 Z560 4) 10),(R (R Z5638 u32 32) u96 96),(R u10 (R u4 Z560 4) 10),(R u10 (R u4 Z560 4) 10)⟩,⟨(R (R Z1419 u32 32) u60 60),Z7425,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,(R u53 Z2729 53),Z3756⟩,⟨⟨(R u65 Z840 65),Z6324,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1744 102),Z7620,(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2899,Z4198⟩,⟨⟨(R u53 Z1038 53),Z6782,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2126 121),(R (R Z7836 u44 44) u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u124 Z3101 124),Z4628⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1102,(R Z6902 u75 75),Z1102,Z1102⟩,(R u124 Z2287 124),Z3211⟩,⟨⟨(R Z303 u15 15),(R (R Z5438 u32 32) u96 96),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1268 121),(R Z7246 u75 75),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 (R u117 Z2544 117) 121),Z3493⟩,⟨⟨(R u79 Z638 79),(R Z5752 u103 103),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1496,Z7468,Z1496,Z1496⟩,(R u53 Z2755 53),Z3826⟩,⟨⟨Z914,(R Z6489 u64 64),Z914,Z914⟩,⟨(R u53 Z1885 53),(R Z7673 u44 44),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2937 121),Z4340⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5192,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,Z6971,Z1129,Z1129⟩,(R u46 (R u42 Z2360 42) 46),(R u124 Z3295 124)⟩,⟨⟨(R u4 Z353 4),(R (R Z5520 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1315,(R Z7290 u75 75),Z1315,Z1315⟩,Z2635,Z3568⟩,⟨⟨(R u79 Z739 79),Z5868,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u78 Z1543 78),Z7510,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u53 Z2807 53),Z3875⟩,⟨⟨Z966,Z6561,Z966,Z966⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z7722 u64 64),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u57 Z3011 57),(R (R Z4440 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5245 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1167,(R Z7022 u44 44),Z1167,Z1167⟩,Z2433,Z3353⟩,⟨⟨(R u65 Z430 65),(R (R Z5624 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1367,Z7400,Z1367,Z1367⟩,Z2693,Z3620⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z6188 u75 75),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u79 Z1596 79),(R Z7577 u64 64),(R u79 Z1596 79),(R u79 Z1596 79)⟩,(R Z2857 u103 103),Z4122⟩,⟨⟨(R u68 Z1004 68),(R Z6710 u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2040,Z7785,Z2040,Z2040⟩,(R u124 Z3085 124),(R Z4520 u103 103)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5347 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1203 u32 32),(R (R Z7201 u64 64) u75 75),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2487,Z3422⟩,⟨⟨(R u68 Z592 68),(R (R Z5645 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u124 Z1429 124),(R Z7429 u44 44),(R u124 Z1429 124),(R u124 Z1429 124)⟩,(R u117 Z2738 117),Z3775⟩,⟨⟨(R u65 Z851 65),Z6361,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1771,Z7640,Z1771,Z1771⟩,Z2907,Z4220⟩,⟨⟨(R u117 Z1059 117),(R Z6792 u64 64),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2207,(R Z7852 u64 64),Z2207,Z2207⟩,(R u57 (R u53 Z3116 53) 57),Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5121 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R (R Z6916 u64 64) u75 75),Z1114,Z1114⟩,(R Z2321 u41 41),(R Z3235 u64 64)⟩,⟨⟨(R u79 Z321 79),Z5487,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u121 Z1276 121),(R Z7254 u75 75),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2581 u34 34) u58 58),Z3528⟩,⟨⟨(R u78 Z681 78),Z5795,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1500,Z7477,Z1500,Z1500⟩,(R u53 Z2762 53),Z3832⟩,⟨⟨Z922,Z6494,Z922,Z922⟩,⟨(R u117 Z1914 117),(R (R Z7681 u44 44) u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2941 121),Z4364⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5206,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1146,Z6976,Z1146,Z1146⟩,Z2403,(R u124 Z3302 124)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1335 u74 74),Z7301,(R Z1335 u74 74),(R Z1335 u74 74)⟩,Z2659,Z3581⟩,⟨⟨(R u79 Z746 79),(R Z6028 u64 64),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1548 u96 96),(R Z7521 u64 64),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u53 Z2817 53),Z3880⟩,⟨⟨(R u4 Z973 4),(R Z6602 u34 34),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1982,(R (R Z7743 u34 34) u44 44),Z1982,Z1982⟩,(R u57 Z3015 57),(R (R Z4446 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5290,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1175,(R Z7028 u44 44),Z1175,Z1175⟩,(R u79 Z2440 79),Z3372⟩,⟨⟨(R (R u10 (R Z461 u2 2) 10) u14 14),(R (R Z5628 u32 32) u96 96),(R (R u10 (R Z461 u2 2) 10) u14 14),(R (R u10 (R Z461 u2 2) 10) u14 14)⟩,⟨(R Z1390 u75 75),(R Z7410 u64 64),(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R u124 Z2701 124),Z3683⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z6222 u75 75),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R Z1601 u96 96),Z7586,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R Z2881 u64 64),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨(R u68 Z1012 68),Z6725,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z2070 102),(R Z7801 u34 34),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u124 Z3092 124),Z4592⟩⟩,⟨⟨⟨Z225,(R Z5371 u103 103),Z225,Z225⟩,⟨Z1224,(R Z7220 u75 75),Z1224,Z1224⟩,Z2498,Z3428⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5652 u32 32) u96 96),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1441 u96 96),Z7434,(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R u117 Z2742 117),Z3784⟩,⟨⟨(R Z885 u2 2),(R Z6400 u64 64),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1788,(R Z7651 u64 64),Z1788,Z1788⟩,Z2911,Z4230⟩,⟨⟨(R u117 Z1067 117),Z6818,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2216,(R u121 (R u117 Z3142 117) 121),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5126 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1121,Z6940,Z1121,Z1121⟩,(R Z2342 u110 110),Z3246⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1282,(R (R Z7269 u34 34) u75 75),Z1282,Z1282⟩,Z2605,Z3538⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z5817,(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1518,(R Z7488 u64 64),Z1518,Z1518⟩,(R u117 Z2783 117),Z3839⟩,⟨⟨Z944,(R Z6532 u64 64),Z944,Z944⟩,⟨(R u102 Z1957 102),Z7688,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z2945 121),(R Z4379 u103 103)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z5222 u32 32) u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1156,Z6986,Z1156,Z1156⟩,Z2409,Z3319⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5604 u32 32) u96 96) u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1339 u74 74),(R Z7361 u64 64),(R Z1339 u74 74),(R Z1339 u74 74)⟩,Z2665,Z3589⟩,⟨⟨(R u79 (R Z753 u75 75) 79),(R Z6070 u34 34),(R u79 (R Z753 u75 75) 79),(R u79 (R Z753 u75 75) 79)⟩,⟨Z1568,(R Z7530 u64 64),Z1568,Z1568⟩,(R u53 Z2821 53),Z3884⟩,⟨⟨(R u4 Z982 4),(R (R Z6626 u34 34) u64 64),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1995,Z7756,Z1995,Z1995⟩,(R u124 (R u121 Z3029 121) 124),(R (R Z4454 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5312,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1179,(R Z7188 u75 75),Z1179,Z1179⟩,Z2454,Z3382⟩,⟨⟨(R u10 (R u4 Z548 4) 10),(R (R Z5633 u32 32) u96 96),(R u10 (R u4 Z548 4) 10),(R u10 (R u4 Z548 4) 10)⟩,⟨Z1394,Z7421,Z1394,Z1394⟩,(R Z2715 u100 100),Z3719⟩,⟨⟨(R u79 Z793 79),(R Z6262 u34 34),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u65 Z1694 65),(R Z7597 u34 34),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2885 u64 64),Z4187⟩,⟨⟨Z1018,(R Z6761 u75 75),Z1018,Z1018⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z7824 u44 44),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,(R u124 Z3097 124),Z4620⟩⟩,⟨⟨⟨(R (R (R Z254 u2 2) u14 14) u38 38),Z5410,(R (R (R Z254 u2 2) u14 14) u38 38),(R (R (R Z254 u2 2) u14 14) u38 38)⟩,⟨(R Z1232 u96 96),(R Z7235 u75 75),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2504 u110 110),Z3445⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z5724 u103 103),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1469,(R Z7443 u64 64),Z1469,Z1469⟩,(R u117 Z2747 117),Z3794⟩,⟨⟨Z897,(R Z6418 u34 34),Z897,Z897⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z7660 u34 34),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u57 Z2927 57),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨Z1078,Z6826,Z1078,Z1078⟩,Z2223,(R (R Z3180 u58 58) u64 64),(R (R Z5060 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5084,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1097,Z6871,Z1097,Z1097⟩,(R Z2241 u75 75),(R Z3207 u110 110)⟩,⟨⟨(R u102 (R u78 Z274 78) 102),(R (R Z5434 u32 32) u96 96),(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R u57 Z1242 57),(R Z7242 u75 75),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 (R u53 Z2524 53) 57),Z3472⟩,⟨⟨(R u78 Z634 78),(R Z5736 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1476,Z7459,Z1476,Z1476⟩,(R u117 Z2752 117),Z3806⟩,⟨⟨Z908,(R Z6462 u34 34),Z908,Z908⟩,⟨(R u4 Z1828 4),Z7670,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 Z2933 121),(R Z4327 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5171,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1126,(R Z6958 u64 64),Z1126,Z1126⟩,(R u46 (R u42 Z2349 42) 46),Z3260⟩,⟨⟨(R u4 Z347 4),(R (R Z5516 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u10 Z1302 10),(R Z7281 u75 75),(R u10 Z1302 10),(R u10 Z1302 10)⟩,Z2611,Z3550⟩,⟨⟨(R u79 Z733 79),Z5837,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u78 Z1534 78),Z7501,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u117 Z2788 117),Z3868⟩,⟨⟨Z958,Z6545,Z958,Z958⟩,⟨(R (R u102 Z1971 102) u110 110),Z7703,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u121 Z2979 121),(R (R (R Z4428 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5240 u32 32) u96 96),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1163,(R (R Z7015 u34 34) u64 64),Z1163,Z1163⟩,Z2428,Z3341⟩,⟨⟨(R u10 (R u1 Z389 1) 10),(R (R Z5619 u32 32) u96 96),(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨Z1349,(R Z7397 u64 64),Z1349,Z1349⟩,Z2689,Z3603⟩,⟨⟨Z758,(R Z6100 u64 64),Z758,Z758⟩,⟨Z1592,Z7567,Z1592,Z1592⟩,(R u117 Z2843 117),(R Z3931 u103 103)⟩,⟨⟨(R u4 Z990 4),(R Z6672 u64 64),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2036,(R Z7768 u64 64),Z2036,Z2036⟩,(R u121 Z3040 121),(R (R Z4464 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5344 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1186,(R (R Z7197 u44 44) u75 75),Z1186,Z1186⟩,(R (R Z2479 u44 44) u64 64),Z3413⟩,⟨⟨(R u4 Z563 4),(R (R Z5641 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z7426 u34 34),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,(R u53 Z2732 53),Z3758⟩,⟨⟨(R u65 Z843 65),Z6344,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7622 u64 64),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z2901,(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u117 Z1053 117),Z6787,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2128 121),Z7840,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u124 Z3102 124),Z4632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5118 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1104,(R Z6905 u75 75),Z1104,Z1104⟩,(R (R Z2290 u100 100) u106 106),(R Z3232 u64 64)⟩,⟨⟨Z304,(R (R Z5441 u32 32) u96 96),Z304,Z304⟩,⟨(R u121 Z1270 121),(R (R Z7247 u64 64) u75 75),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 (R u117 Z2550 117) 121),Z3501⟩,⟨⟨(R u79 Z640 79),Z5789,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1497,Z7472,Z1497,Z1497⟩,(R u53 Z2757 53),Z3827⟩,⟨⟨Z915,(R Z6490 u64 64),Z915,Z915⟩,⟨(R u117 (R u102 Z1903 102) 117),Z7675,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u121 Z2938 121),Z4344⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5195 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1134,Z6973,Z1134,Z1134⟩,(R u46 (R (R Z2372 u14 14) u38 38) 46),(R u124 Z3296 124)⟩,⟨⟨(R u68 Z361 68),Z5571,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1316,(R (R Z7291 u64 64) u75 75),Z1316,Z1316⟩,Z2639,Z3574⟩,⟨⟨(R u79 Z740 79),Z5914,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1544,(R Z7511 u64 64),Z1544,Z1544⟩,(R u53 Z2808 53),Z3876⟩,⟨⟨Z967,Z6564,Z967,Z967⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z7733 u34 34),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u57 Z3012 57),(R (R Z4442 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5246 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1169,Z7024,Z1169,Z1169⟩,(R u79 Z2434 79),Z3355⟩,⟨⟨(R u65 Z431 65),(R (R Z5625 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,Z7401,Z1378,Z1378⟩,(R u124 Z2694 124),Z3642⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z6193 u75 75),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1597,Z7578,Z1597,Z1597⟩,Z2859,Z4126⟩,⟨⟨(R u68 Z1006 68),(R Z6712 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2047,(R Z7786 u64 64),Z2047,Z2047⟩,(R u124 Z3088 124),(R Z4528 u103 103)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5348 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1212,(R Z7204 u75 75),Z1212,Z1212⟩,Z2488,Z3424⟩,⟨⟨Z599,(R (R Z5646 u32 32) u96 96),Z599,Z599⟩,⟨(R u124 Z1430 124),Z7431,(R u124 Z1430 124),(R u124 Z1430 124)⟩,(R u117 Z2739 117),Z3776⟩,⟨⟨Z859,Z6362,Z859,Z859⟩,⟨Z1773,Z7641,Z1773,Z1773⟩,Z2908,Z4222⟩,⟨⟨(R u117 Z1062 117),Z6794,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2209,(R u57 (R u53 Z3122 53) 57),Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5122 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1116,(R Z6931 u64 64),Z1116,Z1116⟩,Z2332,Z3237⟩,⟨⟨(R Z330 u103 103),Z5492,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u121 Z1277 121),(R (R Z7256 u64 64) u75 75),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2582 u58 58),Z3530⟩,⟨⟨(R u78 Z686 78),Z5801,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1505,(R Z7478 u64 64),Z1505,Z1505⟩,(R u117 Z2780 117),Z3833⟩,⟨⟨Z928,(R Z6502 u34 34),Z928,Z928⟩,⟨(R u117 Z1917 117),Z7685,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2942 121),Z4368⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5209 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1151,Z6979,Z1151,Z1151⟩,Z2404,(R u124 Z3307 124)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5601 u32 32) u96 96) u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1336,Z7305,Z1336,Z1336⟩,Z2660,Z3583⟩,⟨⟨(R u79 Z747 79),(R Z6036 u75 75),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1553,Z7522,Z1553,Z1553⟩,(R u53 Z2818 53),Z3881⟩,⟨⟨(R u4 Z976 4),(R (R Z6610 u34 34) u44 44),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1984,(R (R Z7747 u34 34) u64 64),Z1984,Z1984⟩,(R u124 (R u121 Z3026 121) 124),(R (R Z4448 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5296,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1176,(R (R Z7030 u44 44) u64 64),Z1176,Z1176⟩,(R u79 Z2443 79),Z3373⟩,⟨⟨(R Z514 u15 15),(R (R Z5630 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1391 u75 75),Z7412,(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R u124 Z2703 124),Z3684⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z6224 u75 75),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1659,(R Z7587 u64 64),Z1659,Z1659⟩,Z2882,Z4171⟩,⟨⟨(R u68 Z1013 68),(R Z6730 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z2071 102),(R Z7806 u34 34),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u124 Z3094 124),Z4600⟩⟩,⟨⟨⟨Z228,Z5388,Z228,Z228⟩,⟨(R Z1229 u96 96),(R Z7221 u75 75),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2499,Z3430⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5717 u103 103),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1447,Z7438,Z1447,Z1447⟩,(R u117 Z2743 117),Z3786⟩,⟨⟨(R Z887 u2 2),Z6409,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1789,Z7653,Z1789,Z1789⟩,(R u57 Z2919 57),Z4236⟩,⟨⟨(R u117 Z1069 117),Z6820,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2217,(R u121 (R u117 Z3148 117) 121),Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5146 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1122,(R Z6941 u44 44),Z1122,Z1122⟩,(R Z2344 u110 110),Z3247⟩,⟨⟨(R u4 Z340 4),(R (R Z5512 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1288,(R Z7272 u75 75),Z1288,Z1288⟩,Z2607,Z3540⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),Z5818,(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨(R (R Z1521 u14 14) u32 32),Z7492,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u117 Z2784 117),Z3841⟩,⟨⟨Z948,(R Z6537 u34 34),Z948,Z948⟩,⟨(R u102 Z1962 102),Z7691,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u124 (R u121 Z2973 121) 124),Z4398⟩⟩,⟨⟨⟨(R u4 Z146 4),Z5228,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1157,(R Z6991 u64 64),Z1157,Z1157⟩,Z2412,Z3323⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1340 u74 74),Z7377,(R Z1340 u74 74),(R Z1340 u74 74)⟩,Z2666,Z3591⟩,⟨⟨(R u79 (R Z754 u75 75) 79),Z6076,(R u79 (R Z754 u75 75) 79),(R u79 (R Z754 u75 75) 79)⟩,⟨Z1571,Z7537,Z1571,Z1571⟩,(R u53 Z2822 53),Z3885⟩,⟨⟨(R u4 Z984 4),(R (R Z6628 u34 34) u64 64),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1998,Z7757,Z1998,Z1998⟩,(R u121 Z3036 121),(R (R Z4455 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5314 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1180,(R Z7190 u75 75),Z1180,Z1180⟩,(R u46 Z2456 46),Z3384⟩,⟨⟨(R u4 Z551 4),(R (R Z5634 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1396,(R Z7422 u64 64),Z1396,Z1396⟩,(R u53 Z2721 53),Z3721⟩,⟨⟨(R u78 Z797 78),Z6309,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1698 65),Z7599,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2893,Z4190⟩,⟨⟨Z1023,(R (R Z6763 u64 64) u75 75),Z1023,Z1023⟩,⟨(R u121 Z2121 121),(R Z7831 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u124 Z3098 124),Z4622⟩⟩,⟨⟨⟨(R u78 Z262 78),Z5417,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1233 u96 96),(R Z7236 u75 75),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2505,Z3446⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z5725 u103 103),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1470,Z7447,Z1470,Z1470⟩,(R u117 Z2748 117),Z3797⟩,⟨⟨Z899,Z6424,Z899,Z899⟩,⟨(R Z1815 u100 100),(R Z7664 u34 34),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R u57 (R Z2929 u41 41) 57) u58 58),(R (R Z4264 u32 32) u96 96)⟩,⟨⟨Z1087,Z6827,Z1087,Z1087⟩,(R Z2237 u75 75),Z3197,Z5066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5089 u32 32) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1098,(R Z6873 u64 64),Z1098,Z1098⟩,(R u124 Z2274 124),(R Z3208 u110 110)⟩,⟨⟨Z281,(R (R Z5435 u32 32) u96 96),Z281,Z281⟩,⟨(R u57 Z1248 57),(R (R Z7243 u44 44) u75 75),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 (R u53 Z2525 53) 57),Z3489⟩,⟨⟨(R u78 Z635 78),(R Z5737 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1479,(R Z7462 u34 34),Z1479,Z1479⟩,Z2753,Z3809⟩,⟨⟨Z911,Z6468,Z911,Z911⟩,⟨(R u4 Z1837 4),Z7671,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 Z2934 121),(R Z4328 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5176,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1127,Z6964,Z1127,Z1127⟩,(R u46 Z2351 46),Z3263⟩,⟨⟨(R u4 Z351 4),(R (R Z5517 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u10 Z1305 10),(R (R Z7282 u64 64) u75 75),(R u10 Z1305 10),(R u10 Z1305 10)⟩,Z2623,Z3563⟩,⟨⟨(R u79 Z734 79),Z5845,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1535,Z7502,Z1535,Z1535⟩,(R u117 (R u102 Z2789 102) 117),Z3873⟩,⟨⟨Z961,(R Z6549 u44 44),Z961,Z961⟩,⟨(R (R u102 Z1972 102) u110 110),Z7720,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u121 Z2981 121),(R (R Z4436 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5241 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1164,Z7016,Z1164,Z1164⟩,Z2430,Z3351⟩,⟨⟨(R u10 (R u1 Z392 1) 10),(R (R Z5620 u32 32) u96 96),(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,⟨Z1358,Z7398,Z1358,Z1358⟩,(R Z2690 u60 60),Z3606⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z6176 u75 75),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u79 Z1593 79),Z7572,(R u79 Z1593 79),(R u79 Z1593 79)⟩,(R u117 Z2845 117),Z3959⟩,⟨⟨(R u68 Z999 68),(R (R Z6688 u44 44) u64 64),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2038,(R Z7770 u34 34),Z2038,Z2038⟩,(R u121 Z3041 121),(R (R Z4466 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5345 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1195,(R Z7199 u75 75),Z1195,Z1195⟩,Z2485,Z3417⟩,⟨⟨(R u68 Z589 68),(R (R Z5642 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1422,Z7427,Z1422,Z1422⟩,(R u53 Z2736 53),Z3760⟩,⟨⟨(R u65 Z845 65),(R Z6348 u64 64),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z7633,Z1765,Z1765⟩,Z2904,(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R u117 Z1056 117),Z6790,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2131 u106 106),(R Z7841 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3105,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5119 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,(R Z6910 u75 75),Z1108,Z1108⟩,Z2295,(R Z3233 u64 64)⟩,⟨⟨(R Z307 u15 15),(R (R Z5442 u32 32) u96 96),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u121 Z1271 121),(R Z7248 u75 75),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 (R u117 Z2551 117) 121),Z3503⟩,⟨⟨(R u79 Z641 79),Z5790,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1498,(R Z7473 u64 64),Z1498,Z1498⟩,(R u53 Z2758 53),Z3829⟩,⟨⟨Z916,(R Z6492 u64 64),Z916,Z916⟩,⟨(R u117 (R u102 Z1905 102) 117),Z7676,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R u121 Z2939 121),Z4352⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5201,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,(R Z6974 u34 34),Z1135,Z1135⟩,Z2401,Z3298⟩,⟨⟨(R u68 Z365 68),Z5586,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1319,(R (R Z7292 u64 64) u75 75),Z1319,Z1319⟩,Z2649,Z3575⟩,⟨⟨(R u79 Z741 79),Z5989,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u78 Z1545 78),Z7516,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u53 Z2809 53),Z3877⟩,⟨⟨Z968,(R Z6567 u64 64),Z968,Z968⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z7736 u44 44),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u57 Z3013 57),(R (R Z4443 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5263 u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1172,Z7025,Z1172,Z1172⟩,(R u79 Z2437 79),Z3357⟩,⟨⟨(R (R Z436 u74 74) u75 75),(R (R Z5626 u32 32) u96 96),(R (R Z436 u74 74) u75 75),(R (R Z436 u74 74) u75 75)⟩,⟨(R Z1388 u75 75),Z7405,(R Z1388 u75 75),(R Z1388 u75 75)⟩,Z2696,Z3647⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z6202 u34 34) u75 75),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u79 Z1598 79),Z7579,(R u79 Z1598 79),(R u79 Z1598 79)⟩,Z2878,Z4134⟩,⟨⟨(R u68 Z1008 68),Z6716,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2050,(R (R Z7790 u44 44) u64 64),Z2050,Z2050⟩,(R u124 Z3090 124),(R Z4532 u103 103)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5350 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1218,(R Z7212 u75 75),Z1218,Z1218⟩,Z2490,Z3425⟩,⟨⟨Z618,(R (R Z5648 u32 32) u96 96),Z618,Z618⟩,⟨(R u124 Z1435 124),Z7432,(R u124 Z1435 124),(R u124 Z1435 124)⟩,(R u117 Z2740 117),Z3778⟩,⟨⟨Z864,Z6364,Z864,Z864⟩,⟨Z1782,(R Z7642 u64 64),Z1782,Z1782⟩,Z2909,Z4224⟩,⟨⟨(R u117 Z1064 117),(R Z6805 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R (R Z2210 u41 41) u44 44),(R u57 (R u53 Z3123 53) 57),Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5123 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1117,Z6934,Z1117,Z1117⟩,Z2334,Z3243⟩,⟨⟨Z334,Z5493,Z334,Z334⟩,⟨(R u121 Z1279 121),(R Z7259 u75 75),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2585 u34 34) u58 58),Z3531⟩,⟨⟨(R u78 Z692 78),Z5809,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1507,Z7486,Z1507,Z1507⟩,(R u117 Z2781 117),Z3835⟩,⟨⟨Z935,Z6508,Z935,Z935⟩,⟨(R u102 Z1951 102),(R Z7686 u64 64),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u121 Z2943 121),(R (R Z4370 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5215,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1153,Z6980,Z1153,Z1153⟩,Z2406,(R Z3314 u96 96)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5602 u32 32) u96 96) u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1337 u74 74),(R Z7342 u64 64),(R Z1337 u74 74),(R Z1337 u74 74)⟩,Z2661,Z3585⟩,⟨⟨(R u79 Z751 79),Z6052,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1564,Z7525,Z1564,Z1564⟩,(R u53 Z2819 53),Z3882⟩,⟨⟨(R u4 Z978 4),(R Z6618 u34 34),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1986,Z7748,Z1986,Z1986⟩,(R u124 (R u121 Z3027 121) 124),(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5297,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1177,(R Z7035 u64 64),Z1177,Z1177⟩,(R u79 Z2446 79),Z3375⟩,⟨⟨(R Z515 u15 15),(R (R Z5631 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1392 u75 75),Z7417,(R Z1392 u75 75),(R Z1392 u75 75)⟩,(R u124 Z2707 124),Z3696⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R Z6232 u64 64) u75 75),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u65 Z1689 65),Z7588,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2883 u64 64),Z4175⟩,⟨⟨(R u68 Z1015 68),(R Z6749 u75 75),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z2072 102),(R (R Z7807 u34 34) u64 64),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u124 Z3095 124),Z4608⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z5396,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨(R Z1230 u96 96),(R Z7224 u75 75),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R Z2502 u110 110),Z3441⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z5719 u103 103),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1459,(R Z7439 u44 44),Z1459,Z1459⟩,(R u117 Z2744 117),Z3787⟩,⟨⟨(R Z888 u2 2),Z6412,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1805,Z7654,Z1805,Z1805⟩,(R u57 Z2920 57),Z4248⟩,⟨⟨Z1070,Z6822,Z1070,Z1070⟩,Z2220,(R u121 (R u117 Z3149 117) 121),Z4719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5163,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1123,Z6943,Z1123,Z1123⟩,(R Z2345 u110 110),Z3257⟩,⟨⟨(R u4 Z341 4),(R (R Z5513 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u10 Z1291 10),(R Z7275 u75 75),(R u10 Z1291 10),(R u10 Z1291 10)⟩,Z2608,Z3546⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5821,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1531,Z7495,Z1531,Z1531⟩,(R u117 (R u102 Z2785 102) 117),Z3854⟩,⟨⟨Z950,(R Z6538 u34 34),Z950,Z950⟩,⟨(R u102 Z1963 102),Z7695,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u124 (R u121 Z2974 121) 124),Z4407⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1158,Z6995,Z1158,Z1158⟩,Z2413,Z3331⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1341,Z7385,Z1341,Z1341⟩,Z2667,Z3593⟩,⟨⟨(R u79 Z755 79),Z6092,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z7538 u64 64),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,(R u117 Z2833 117),Z3886⟩,⟨⟨(R u4 Z986 4),(R Z6652 u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1999,(R Z7758 u64 64),Z1999,Z1999⟩,(R u121 Z3037 121),(R (R Z4456 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5327 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1181,(R Z7191 u75 75),Z1181,Z1181⟩,(R u46 Z2458 46),Z3385⟩,⟨⟨(R u4 Z554 4),(R (R Z5636 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1415 u32 32),Z7423,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u53 Z2725 53),Z3735⟩,⟨⟨Z811,Z6313,Z811,Z811⟩,⟨(R u65 Z1700 65),(R Z7617 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2894,Z4194⟩,⟨⟨(R u53 Z1027 53),Z6780,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2123 121),(R Z7832 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u124 Z3099 124),Z4624⟩⟩,⟨⟨⟨(R u102 (R u78 Z263 78) 102),(R (R Z5418 u32 32) u96 96),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R Z1234 u96 96),(R (R Z7237 u64 64) u75 75),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R Z2506 u110 110),Z3469⟩,⟨⟨(R u78 Z631 78),(R Z5730 u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1473,Z7451,Z1473,Z1473⟩,(R u117 Z2749 117),Z3799⟩,⟨⟨Z901,Z6440,Z901,Z901⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z7665 u34 34),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,(R u121 Z2930 121),Z4314⟩,⟨⟨Z1088,(R Z6828 u64 64),Z1088,Z1088⟩,(R Z2238 u75 75),Z3199,Z5068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5102 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1100,(R Z6883 u64 64),Z1100,Z1100⟩,(R u124 Z2278 124),(R Z3209 u110 110)⟩,⟨⟨(R Z302 u15 15),(R (R Z5436 u32 32) u96 96),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1265 121),(R Z7245 u75 75),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 (R u117 Z2538 117) 121),Z3491⟩,⟨⟨(R u79 Z637 79),(R Z5746 u103 103),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1495,(R Z7466 u34 34),Z1495,Z1495⟩,(R u53 Z2754 53),Z3823⟩,⟨⟨Z913,Z6484,Z913,Z913⟩,⟨Z1871,(R Z7672 u64 64),Z1871,Z1871⟩,(R u121 Z2935 121),Z4336⟩⟩,⟨⟨⟨Z88,Z5185,Z88,Z88⟩,⟨Z1128,(R Z6970 u64 64),Z1128,Z1128⟩,(R u46 (R u42 Z2354 42) 46),(R u124 Z3291 124)⟩,⟨⟨(R u4 Z352 4),(R (R Z5519 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1310 u58 58),(R (R Z7284 u44 44) u75 75),(R Z1310 u58 58),(R Z1310 u58 58)⟩,Z2634,Z3566⟩,⟨⟨(R u79 Z735 79),Z5855,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u78 Z1536 78),Z7503,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2806,Z3874⟩,⟨⟨Z964,Z6557,Z964,Z964⟩,⟨(R u102 Z1973 102),Z7721,(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u57 Z3010 57),(R (R Z4438 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5243 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1165,(R Z7021 u64 64),Z1165,Z1165⟩,(R u79 Z2431 79),Z3352⟩,⟨⟨(R u1 Z398 1),(R (R Z5623 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1363,Z7399,Z1363,Z1363⟩,(R Z2692 u60 60),Z3613⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z6184 u75 75),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u79 Z1595 79),Z7576,(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R u117 Z2847 117),Z3971⟩,⟨⟨(R u68 Z1002 68),(R Z6708 u64 64),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2039,(R Z7781 u64 64),Z2039,Z2039⟩,(R u124 Z3084 124),(R (R Z4468 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5346 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1198,(R Z7200 u75 75),Z1198,Z1198⟩,Z2486,Z3418⟩,⟨⟨(R u68 Z590 68),(R (R Z5643 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u124 Z1424 124),Z7428,(R u124 Z1424 124),(R u124 Z1424 124)⟩,(R u117 Z2737 117),Z3762⟩,⟨⟨(R u65 Z849 65),Z6358,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1770,Z7637,Z1770,Z1770⟩,Z2906,(R Z4212 u103 103)⟩,⟨⟨(R u117 Z1058 117),Z6791,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2189,(R Z7842 u64 64),Z2189,Z2189⟩,(R u57 (R u53 Z3110 53) 57),Z4642⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z5120 u32 32) u96 96),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1113,(R Z6914 u75 75),Z1113,Z1113⟩,(R u46 Z2299 46),(R Z3234 u64 64)⟩,⟨⟨(R u79 Z315 79),Z5476,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u121 Z1274 121),(R Z7251 u75 75),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2560,Z3527⟩,⟨⟨(R u78 Z680 78),Z5794,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1499,Z7476,Z1499,Z1499⟩,(R u53 Z2760 53),Z3830⟩,⟨⟨Z917,Z6493,Z917,Z917⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z7677 u64 64),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,(R u121 Z2940 121),Z4355⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5204,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1137,Z6975,Z1137,Z1137⟩,Z2402,(R u124 Z3301 124)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1325,Z7295,Z1325,Z1325⟩,Z2658,Z3577⟩,⟨⟨(R u79 Z745 79),(R Z5998 u34 34),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u78 Z1546 78),Z7520,(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u53 Z2810 53),Z3879⟩,⟨⟨Z970,(R Z6568 u64 64),Z970,Z970⟩,⟨Z1981,(R Z7740 u64 64),Z1981,Z1981⟩,(R u57 Z3014 57),(R (R Z4444 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5285,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1174,(R Z7026 u64 64),Z1174,Z1174⟩,Z2439,Z3359⟩,⟨⟨(R u42 (R u10 Z456 10) 42),(R (R Z5627 u32 32) u96 96),(R u42 (R u10 Z456 10) 42),(R u42 (R u10 Z456 10) 42)⟩,⟨Z1389,Z7409,Z1389,Z1389⟩,(R u124 Z2697 124),Z3651⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z6208 u75 75),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u79 Z1599 79),Z7582,(R u79 Z1599 79),(R u79 Z1599 79)⟩,(R Z2880 u64 64),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R u68 Z1010 68),Z6719,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2052 u38 38),(R Z7797 u34 34),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u124 Z3091 124),(R Z4548 u103 103)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5351 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1221,(R Z7217 u75 75),Z1221,Z1221⟩,Z2497,Z3427⟩,⟨⟨Z619,(R (R Z5649 u32 32) u96 96),Z619,Z619⟩,⟨(R u124 Z1436 124),(R Z7433 u64 64),(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R u117 Z2741 117),Z3780⟩,⟨⟨Z882,(R Z6370 u34 34),Z882,Z882⟩,⟨Z1787,Z7650,Z1787,Z1787⟩,Z2910,Z4228⟩,⟨⟨(R u117 Z1065 117),Z6806,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R (R Z2212 u41 41) u44 44),(R u121 (R u117 Z3136 117) 121),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5125 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1119,Z6935,Z1119,Z1119⟩,Z2336,Z3245⟩,⟨⟨(R u4 Z335 4),Z5508,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R Z7262 u75 75),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2602,Z3534⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z5816,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1509,(R Z7487 u64 64),Z1509,Z1509⟩,(R u117 (R u102 Z2782 102) 117),Z3837⟩,⟨⟨Z938,Z6524,Z938,Z938⟩,⟨(R u102 Z1954 102),(R Z7687 u64 64),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u121 Z2944 121),(R (R Z4372 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z5220,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1155,(R Z6981 u64 64),Z1155,Z1155⟩,Z2407,Z3317⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5603 u32 32) u96 96) u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1338 u74 74),Z7347,(R Z1338 u74 74),(R Z1338 u74 74)⟩,Z2663,Z3586⟩,⟨⟨(R u79 (R Z752 u75 75) 79),Z6061,(R u79 (R Z752 u75 75) 79),(R u79 (R Z752 u75 75) 79)⟩,⟨Z1566,Z7529,Z1566,Z1566⟩,(R u53 Z2820 53),Z3883⟩,⟨⟨(R u4 Z980 4),(R Z6622 u34 34),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1990,(R Z7753 u64 64),Z1990,Z1990⟩,(R u124 (R u121 Z3028 121) 124),(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z5305,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z1178,(R Z7036 u64 64),Z1178,Z1178⟩,(R Z2448 u103 103),Z3376⟩,⟨⟨(R Z518 u15 15),(R (R Z5632 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1393 u75 75),(R Z7418 u44 44),(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R u124 Z2710 124),Z3718⟩,⟨⟨(R u79 Z791 79),Z6253,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u65 Z1692 65),(R Z7596 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2884 u64 64),Z4184⟩,⟨⟨(R u68 Z1016 68),(R Z6752 u75 75),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2076,(R Z7822 u64 64),Z2076,Z2076⟩,(R u124 Z3096 124),Z4616⟩⟩,⟨⟨⟨(R (R (R Z250 u2 2) u14 14) u38 38),Z5404,(R (R (R Z250 u2 2) u14 14) u38 38),(R (R (R Z250 u2 2) u14 14) u38 38)⟩,⟨Z1231,(R Z7232 u75 75),Z1231,Z1231⟩,(R Z2503 u110 110),Z3443⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z5723 u103 103),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1461,Z7442,Z1461,Z1461⟩,(R u117 Z2745 117),Z3789⟩,⟨⟨Z895,Z6416,Z895,Z895⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z7659 u64 64),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u57 Z2922 57),Z4258⟩,⟨⟨Z1076,Z6823,Z1076,Z1076⟩,Z2221,Z3158,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5165,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1124,Z6944,Z1124,Z1124⟩,(R Z2346 u110 110),Z3258⟩,⟨⟨(R u4 Z345 4),(R (R Z5514 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1299,(R Z7276 u75 75),Z1299,Z1299⟩,Z2609,Z3547⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),Z5822,(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨(R u78 Z1532 78),Z7499,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u117 Z2786 117),Z3861⟩,⟨⟨Z954,Z6541,Z954,Z954⟩,⟨(R u102 Z1966 102),(R Z7696 u64 64),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u124 (R u121 Z2976 121) 124),Z4416⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5238 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1160,(R Z7000 u64 64),Z1160,Z1160⟩,Z2415,Z3335⟩,⟨⟨Z384,(R (R Z5617 u32 32) u96 96),Z384,Z384⟩,⟨Z1346,Z7386,Z1346,Z1346⟩,Z2672,Z3594⟩,⟨⟨(R u79 (R Z756 u75 75) 79),(R Z6097 u64 64),(R u79 (R Z756 u75 75) 79),(R u79 (R Z756 u75 75) 79)⟩,⟨Z1590,(R Z7551 u64 64),Z1590,Z1590⟩,(R u117 Z2834 117),Z3907⟩,⟨⟨(R u4 Z987 4),(R Z6669 u64 64),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2001,(R (R Z7762 u44 44) u64 64),Z2001,Z2001⟩,(R u121 Z3038 121),(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1182,(R (R Z7194 u34 34) u75 75),Z1182,Z1182⟩,Z2463,Z3386⟩,⟨⟨(R u10 (R u4 Z557 4) 10),(R (R Z5637 u32 32) u96 96),(R u10 (R u4 Z557 4) 10),(R u10 (R u4 Z557 4) 10)⟩,⟨(R Z1418 u60 60),Z7424,(R Z1418 u60 60),(R Z1418 u60 60)⟩,(R u53 Z2726 53),Z3743⟩,⟨⟨(R u1 Z814 1),(R Z6318 u34 34),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z7618 u44 44),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2895,Z4196⟩,⟨⟨(R u53 Z1032 53),Z6781,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2125 121),(R Z7834 u44 44),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u124 Z3100 124),Z4626⟩⟩,⟨⟨⟨(R u78 Z268 78),Z5424,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1235,(R Z7238 u75 75),Z1235,Z1235⟩,(R u57 (R u53 Z2512 53) 57),Z3470⟩,⟨⟨(R u78 Z632 78),(R Z5731 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1474,(R Z7452 u64 64),Z1474,Z1474⟩,(R u117 Z2750 117),Z3801⟩,⟨⟨Z903,(R Z6448 u64 64),Z903,Z903⟩,⟨(R Z1817 u103 103),(R (R Z7666 u34 34) u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u121 Z2931 121),(R (R Z4318 u32 32) u96 96)⟩,⟨⟨Z1090,Z6842,Z1090,Z1090⟩,(R Z2239 u75 75),(R Z3205 u110 110),Z5069⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20020 ok20020)
