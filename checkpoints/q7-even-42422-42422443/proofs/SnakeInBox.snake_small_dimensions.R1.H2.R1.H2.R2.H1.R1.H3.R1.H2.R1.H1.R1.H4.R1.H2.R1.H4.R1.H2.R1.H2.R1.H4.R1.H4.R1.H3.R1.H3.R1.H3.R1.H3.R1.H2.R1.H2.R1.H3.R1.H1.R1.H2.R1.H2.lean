import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s16262 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 136347764326484) (lf 155659) (lf 155659)) (node (lf 11363716796102272647188) (lf 5903651740395191353366) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 9076843046387410583718) (lf 3424627)) (node (node (lf 1171471) (lf 1022435872601735188) (lf 1171471) (lf 1171471)) (node (lf 1026930679425286276) (lf 999883785980477466) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 909415) (lf 117656804606038)) (node (node (lf 14563877015) (lf 1044959921273897028) (lf 14563877015) (lf 14563877015)) (lf 101553310987325458780586000) (lf 7986667575) (lf 1008906378532012084)) (node (node (lf 1026913085091496068) (lf 6789095451536813932558) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 15034196172) (lf 3408175) (lf 1026943867054456890))) (node (node (node (lf 7158066364012550996100) (lf 136347764326490) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9076626847213796245654) (lf 8560009908611962896406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 136904835899593) (lf 3441023)) (node (node (lf 5436088337) (lf 1022407285701640218) (lf 5436088337) (lf 5436088337)) (node (lf 5436416071) (lf 7231979448788838760480) (lf 5436416071) (lf 5436416071)) (lf 132507124990128) (lf 1080989262411497479)) (node (node (lf 10403070090) (lf 5682236762817187397644) (lf 10403070090) (lf 10403070090)) (lf 12544308436063486509076) (lf 136904835801273) (lf 117656066375732)) (node (node (lf 3825541157) (lf 990888684574605326) (lf 3825541157) (lf 3825541157)) (lf 123710025162959) (lf 3391803) (lf 1008918473160163404))) (node (node (node (lf 1630343) (lf 1022408384273760268) (lf 1630343) (lf 1630343)) (node (lf 1414164371814629402) (lf 6789122479731647971354) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 909355) (lf 1080963975187660854)) (node (node (lf 12013756563) (lf 1022425977802244128) (lf 12013756563) (lf 12013756563)) (node (lf 6107553867) (lf 828753596270444582) (lf 6107553867) (lf 6107553867)) (lf 2007267) (lf 100063880069166)) (node (node (lf 6375858209) (lf 7010555458514021908492) (lf 6375858209) (lf 6375858209)) (lf 135804250415255) (lf 991329) (lf 963870384137617462)) (node (node (lf 1400973) (lf 5903633724897170210836) (lf 1400973) (lf 1400973)) (lf 123710025212065) (lf 3342673) (lf 8486466157483194499150))) (node (node (node (lf 1646761) (lf 1022424877082640398) (lf 1646761) (lf 1646761)) (node (lf 1564833) (lf 990888685379911706) (lf 1564833) (lf 1564833)) (lf 2056395) (lf 927853682484691020)) (node (node (lf 963853893275631750) (lf 1022418282294476848) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1062970472097415308) (lf 999903577189777470) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8121131061) (lf 6040485934)) (node (node (lf 270361) (lf 5903624714399380570126) (lf 270361) (lf 270361)) (lf 136903762043081) (lf 3162391) (lf 1080977167783411770)) (node (node (lf 11216124826914795094032) (lf 8560081965106489327636) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 107598678076773038304280644) (lf 3473755) (lf 1080981565829988436)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080981566635507798) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339772698647) (lf 693636811356061718) (lf 31339772698647) (lf 31339772698647)) (lf 66527500755045) (lf 3187075)) (node (node (lf 927820697673220230) (lf 1022401787874983958) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 56630687948871) (lf 999920073890840602) (lf 56630687948871) (lf 56630687948871)) (lf 909359) (lf 126452897726554)) (node (node (lf 12416458905) (lf 1022439174492110918) (lf 12416458905) (lf 12416458905)) (lf 101553901350691461164236816) (lf 16577781975) (lf 131948912001076)) (node (node (lf 88859811120682653817520134) (lf 7969687072256372719630) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 6510338127) (lf 3260721) (lf 123153624596538))) (node (node (node (lf 565253) (lf 1080987064193646688) (lf 565253) (lf 565253)) (node (lf 66524279136309) (lf 828744800177422358) (lf 66524279136309) (lf 66524279136309)) (lf 9150666052579048063176) (lf 117656804573230)) (node (node (lf 11879456911) (lf 1022425977399590938) (lf 11879456911) (lf 11879456911)) (node (lf 7047028805) (lf 990896382364074016) (lf 7047028805) (lf 7047028805)) (lf 958563) (lf 126452897906790)) (node (node (lf 1812111373) (lf 7010429357724455305228) (lf 1812111373) (lf 1812111373)) (lf 48934106488855) (lf 9187586568371679461560) (lf 1080987063388209204)) (node (node (lf 7046897705) (lf 8191183109130111352846) (lf 7046897705) (lf 7046897705)) (lf 1843297) (lf 3522875) (lf 112158508220492))) (node (node (node (lf 598041) (lf 1022425976460066828) (lf 598041) (lf 598041)) (node (lf 1564735) (lf 7969714100451206758426) (lf 1564735) (lf 1564735)) (lf 13355938164704931299370) (lf 117656804573242)) (node (node (lf 5704687637) (lf 138003474546720) (lf 5704687637) (lf 5704687637)) (node (lf 13893198019) (lf 990900781484392496) (lf 13893198019) (lf 13893198019)) (lf 2023651) (lf 117653516009518)) (node (node (lf 4228079631) (lf 7231979437793722482700) (lf 4228079631) (lf 4228079631)) (lf 9076798002144061571222) (lf 3416479) (lf 8855464076158700388406)) (node (node (lf 15906250893) (lf 7010456383720266088468) (lf 15906250893) (lf 15906250893)) (lf 1013431976714764448) (lf 3490133) (lf 1080977167783510094))) (node (node (node (lf 1812045835) (lf 138003474399246) (lf 1812045835) (lf 1812045835)) (node (lf 1515681) (lf 990893083426488346) (lf 1515681) (lf 1515681)) (lf 8389533805) (lf 1080976069681348684)) (node (node (lf 1677910037) (lf 1022424879901212728) (lf 1677910037) (lf 1677910037)) (node (lf 52232238784527) (lf 120959433048132) (lf 52232238784527) (lf 52232238784527)) (lf 7852564565) (lf 126450683035694)) (node (node (lf 15100813457) (lf 8191020979543525720078) (lf 15100813457) (lf 15100813457)) (lf 1117015867454570696) (lf 3391773) (lf 126450682986554)) (node (node (lf 1974449) (lf 855765298430066708) (lf 1974449) (lf 1974449)) (lf 9003074085041039229124) (lf 3514795) (lf 131948912263252)))) (node (node (node (node (lf 1204359) (lf 1117015860944044122) (lf 1204359) (lf 1204359)) (node (lf 101717107859607) (lf 8559982887014198624278) (lf 101717107859607) (lf 101717107859607)) (lf 132506789404901) (lf 3416479)) (node (node (lf 1140973581) (lf 1022424877619511318) (lf 1140973581) (lf 1140973581)) (node (lf 127007486189767) (lf 7010501426313609642016) (lf 127007486189767) (lf 127007486189767)) (lf 16040911055) (lf 8926494810)) (node (node (lf 483355) (lf 127558583386192) (lf 483355) (lf 483355)) (lf 6107619411) (lf 66528440164409) (lf 1008919572671742004)) (node (node (lf 8486322021408760414342) (lf 6789122473134578204686) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 6376087639) (lf 3506487) (lf 1080990361923141690))) (node (node (node (lf 1613957) (lf 1080990362728530022) (lf 1613957) (lf 1613957)) (node (lf 11511308765289616048152) (lf 990896381692985366) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 9150666052579047833768) (lf 9060712494)) (node (node (lf 1543675923) (lf 138003474497562) (lf 1543675923) (lf 1543675923)) (node (lf 13490512069) (lf 8191246169420499304480) (lf 13490512069) (lf 13490512069)) (lf 974931) (lf 136348502556792)) (node (node (lf 2214813711) (lf 990874390789013516) (lf 2214813711) (lf 2214813711)) (lf 103367511432038389123694614) (lf 974959) (lf 100061598400566)) (node (node (lf 15637749927) (lf 8191210130727875624974) (lf 15637749927) (lf 15637749927)) (lf 6510338129) (lf 3227975) (lf 1008918475039309900))) (node (node (node (lf 1253511) (lf 1022439170599796748) (lf 1253511) (lf 1253511)) (node (lf 4228341807) (lf 6789140494130157486106) (lf 4228341807) (lf 4228341807)) (lf 1941707) (lf 126452763508794)) (node (node (lf 10201768068) (lf 1022418281489170468) (lf 10201768068) (lf 10201768068)) (node (lf 12249124497688531386436) (lf 855785089639366712) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2056403) (lf 126450682773550)) (node (node (lf 6375530511) (lf 990899679556829196) (lf 6375530511) (lf 6375530511)) (lf 1777753) (lf 3227913) (lf 1080963974449463350)) (node (node (lf 34637904994343) (lf 990879888884105236) (lf 34637904994343) (lf 34637904994343)) (lf 827491) (lf 3490135) (lf 1008919574550937678))) (node (node (node (lf 11476787339) (lf 1022401787740766228) (lf 11476787339) (lf 11476787339)) (node (lf 4765294659) (lf 7969849208440028119066) (lf 4765294659) (lf 4765294659)) (lf 16175177957) (lf 1117005966346223694)) (node (node (lf 3825410069) (lf 1022424880303865918) (lf 3825410069) (lf 3825410069)) (node (lf 122609439662223) (lf 999920076843630662) (lf 122609439662223) (lf 122609439662223)) (lf 991351) (lf 1026943867054456878)) (node (node (lf 11208532131) (lf 6789077437138304417806) (lf 11208532131) (lf 11208532131)) (lf 1117015867454455960) (lf 3490079) (lf 1080981565829988410)) (node (node (lf 3691421747) (lf 990899680093700116) (lf 3691421747) (lf 3691421747)) (lf 1892455) (lf 3457383) (lf 1035951066443415636)))) (node (node (node (node (lf 1597579) (lf 1117018059967332442) (lf 1597579) (lf 1597579)) (node (lf 135802505322647) (lf 720658409120333846) (lf 135802505322647) (lf 135802505322647)) (lf 136904835915945) (lf 3539325)) (node (node (lf 2214731789) (lf 124809334931478) (lf 2214731789) (lf 2214731789)) (node (lf 8486430125394151096454) (lf 792721500716531744) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129454063665) (lf 1026943869403299936)) (node (node (lf 10403070090) (lf 124809469722718) (lf 10403070090) (lf 10403070090)) (lf 12544308436063486623812) (lf 66527500640313) (lf 125351037141044)) (node (node (lf 3288670247) (lf 7969714093854136991758) (lf 3288670247) (lf 3288670247)) (lf 6376054863) (lf 3277113) (lf 131949717749818))) (node (node (node (lf 581639) (lf 1022399588180606988) (lf 581639) (lf 581639)) (node (lf 16711622825) (lf 120956346040342) (lf 16711622825) (lf 16711622825)) (lf 893003) (lf 9060712500)) (node (node (lf 14161191059) (lf 1022413883174158368) (lf 14161191059) (lf 14161191059)) (node (lf 15638012101) (lf 999920074293493792) (lf 15638012101) (lf 15638012101)) (lf 679987) (lf 100061195714606)) (node (node (lf 4228128791) (lf 8191048000041778364428) (lf 4228128791) (lf 4228128791)) (lf 122610110881991) (lf 1024121) (lf 8855364996966898057270)) (node (node (lf 15637815465) (lf 990910674807488526) (lf 15637815465) (lf 15637815465)) (lf 53332287299617) (lf 3457359) (lf 113258019848270))) (node (node (node (lf 1384593) (lf 1022401787338113038) (lf 1384593) (lf 1384593)) (node (lf 516143) (lf 990883187821690906) (lf 516143) (lf 516143)) (lf 1958091) (lf 136347495383047)) (node (node (lf 118207768879251) (lf 1022413883576811558) (lf 118207768879251) (lf 118207768879251)) (node (lf 1062970472097464516) (lf 999920075904106552) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 9224480056518695862450) (lf 112155823800366)) (node (node (lf 10551960982613844508694) (lf 999920072951316492) (lf 10551960982613844508694) (lf 10551960982613844508694)) (lf 103972048137830297584074776) (lf 3244301) (lf 1035940071326974010)) (node (node (lf 91277957943850287122169870) (lf 7010555462912068419604) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1859779) (lf 3342681) (lf 1035941172315209806))) (node (node (node (lf 9887797105876965343236) (lf 1022421578950361108) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 13624729795) (lf 990899680496353306) (lf 13624729795) (lf 13624729795)) (lf 1941733) (lf 126452897726548)) (node (node (lf 5973155865) (lf 124807723745348) (lf 5973155865) (lf 5973155865)) (node (lf 1071978770998050958) (lf 999920078051590232) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 974935) (lf 126452159529006)) (node (node (lf 1351717) (lf 8191029986742780477454) (lf 1351717) (lf 1351717)) (lf 1558295504352788506) (lf 3227941) (lf 126450683035706)) (node (node (lf 12282388627) (lf 990910675210141716) (lf 12282388627) (lf 12282388627)) (lf 131407277777095) (lf 3285391) (lf 125352647884884))))) (node (node (node (node (node (lf 286731) (lf 1008923970718351446) (lf 286731) (lf 286731)) (node (lf 1499191) (lf 6493947550754970746902) (lf 1499191) (lf 1499191)) (lf 9076870067985174806694) (lf 3506547)) (node (node (lf 5301985295) (lf 124809334915092) (lf 5301985295) (lf 5301985295)) (node (lf 1026932878448541828) (lf 1044919782925271066) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7449927759) (lf 1117010363385823237)) (node (node (lf 10805780629) (lf 124807857963078) (lf 10805780629) (lf 10805780629)) (lf 101553901283135817486237712) (lf 16712130791) (lf 1080963973643681844)) (node (node (lf 1368103) (lf 7010456380421731205134) (lf 1368103) (lf 1368103)) (lf 1826911) (lf 3457327) (lf 1035951066443415610))) (node (node (node (lf 106501) (lf 8855464099248444571744) (lf 106501) (lf 106501)) (node (lf 9076653869361651826838) (lf 747680006884605974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 136904835899561) (lf 3473791)) (node (node (lf 5436219409) (lf 1022408385213284378) (lf 5436219409) (lf 5436219409)) (node (lf 5973286983) (lf 7305766425083811184672) (lf 5973286983) (lf 5973286983)) (lf 132507124957360) (lf 125353252061284)) (node (node (lf 10403070090) (lf 7010402336126691033100) (lf 10403070090) (lf 10403070090)) (lf 1761367) (lf 1121531563521933528) (lf 123151745499188)) (node (node (lf 7046766629) (lf 8191147080333092323342) (lf 7046766629) (lf 7046766629)) (lf 15034212566) (lf 3440955) (lf 1035940071327039564))) (node (node (node (lf 598023) (lf 1022418279878557708) (lf 598023) (lf 598023)) (node (lf 1414164371814563866) (lf 7010483408616565243930) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 811083) (lf 112159246352442)) (node (node (lf 14161240211) (lf 124805307826208) (lf 14161240211) (lf 14161240211)) (node (lf 13893214411) (lf 855775194034716710) (lf 13893214411) (lf 13893214411)) (lf 2007251) (lf 112155286781998)) (node (node (lf 1812127759) (lf 990888684440387596) (lf 1812127759) (lf 1812127759)) (lf 122609976533143) (lf 925793) (lf 1080963973643976758)) (node (node (lf 1450149) (lf 7010438369321756573716) (lf 1450149) (lf 1450149)) (lf 123710025179297) (lf 3375445) (lf 8855401038958056620110))) (node (node (node (lf 7379454317793767374980) (lf 124804099866638) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12819308705) (lf 8191147086930162090010) (lf 12819308705) (lf 12819308705)) (lf 1663147) (lf 112159246467148)) (node (node (lf 963870386017198214) (lf 1022424879364341808) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1695823) (lf 990910678028714046) (lf 1695823) (lf 1695823)) (lf 8389566565) (lf 123151745450030)) (node (node (lf 270353) (lf 6124985643284297842702) (lf 270353) (lf 270353)) (lf 136903762043033) (lf 3277079) (lf 113258019799098)) (node (node (lf 1369155862660448272) (lf 7010591491709087449108) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 130307766132933) (lf 3490139) (lf 117656066375764)))) (node (node (node (node (lf 1138821) (lf 1117010363654537302) (lf 1138821) (lf 1138821)) (node (lf 34638307581975) (lf 7969687076654419230742) (lf 34638307581975) (lf 34638307581975)) (lf 57731273498665) (lf 3219847)) (node (node (lf 113259362508934) (lf 1022405086409916438) (lf 113259362508934) (lf 113259362508934)) (node (lf 98530627489893313900199942) (lf 1044956070164627482) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7449731119) (lf 136347495645189)) (node (node (lf 14563942553) (lf 124809065988176) (lf 14563942553) (lf 14563942553)) (lf 1728595) (lf 16577781943) (lf 8321974324)) (node (node (lf 127005875298467) (lf 990876589946519566) (lf 127005875298467) (lf 127005875298467)) (lf 794719) (lf 3309873) (lf 1035953265466703930))) (node (node (node (lf 1155205) (lf 1035953266943115364) (lf 1155205) (lf 1155205)) (node (lf 11511025036863824265240) (lf 990893083158052886) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 9150666052579048063144) (lf 131950321729582)) (node (node (lf 10805715085) (lf 124804905173018) (lf 10805715085) (lf 10805715085)) (node (lf 5973352521) (lf 8191210140623480274976) (lf 5973352521) (lf 5973352521)) (lf 958547) (lf 131950321827952)) (node (node (lf 2214764557) (lf 990873291277369356) (lf 2214764557) (lf 2214764557)) (lf 52232641372183) (lf 1121531562716496056) (lf 123153624596532)) (node (node (lf 11342766245) (lf 855761999895183374) (lf 11342766245) (lf 11342766245)) (lf 53332690018385) (lf 3350935) (lf 1008918473160212556))) (node (node (node (lf 598057) (lf 124803965648908) (lf 598057) (lf 598057)) (node (lf 4228341815) (lf 990879889286758426) (lf 4228341815) (lf 4228341815)) (lf 1958125) (lf 9060433978)) (node (node (lf 83572884127876) (lf 1022439171941974048) (lf 83572884127876) (lf 83572884127876)) (node (lf 13893197963) (lf 120958090870832) (lf 13893197963) (lf 13893197963)) (lf 2023635) (lf 6040272942)) (node (node (lf 6375563279) (lf 855760900383555596) (lf 6375563279) (lf 6375563279)) (lf 9076770979996205891734) (lf 3514795) (lf 8855473083357955145782)) (node (node (lf 1351821) (lf 990876590349172756) (lf 1351821) (lf 1351821)) (lf 123709958095008) (lf 3359063) (lf 1117005965339344974))) (node (node (node (lf 9597722763) (lf 1022439170734014478) (lf 9597722763) (lf 9597722763)) (node (lf 1450145) (lf 8191183115727181119514) (lf 1450145) (lf 1450145)) (lf 8389501029) (lf 112159112527948)) (node (node (lf 3825410071) (lf 1022435875017654328) (lf 3825410071) (lf 3825410071)) (node (lf 52232104501263) (lf 999920076709412932) (lf 52232104501263) (lf 52232104501263)) (lf 7852433461) (lf 131948912263214)) (node (node (lf 123156108083344) (lf 5682272792713718054926) (lf 123156108083344) (lf 123156108083344)) (lf 1008925627905540248) (lf 3490077) (lf 131948912214074)) (node (node (lf 16174686353) (lf 7969849205141493235732) (lf 16174686353) (lf 16174686353)) (lf 9003074085041039229092) (lf 3424613) (lf 136347495645268)))) (node (node (node (node (lf 1597575) (lf 123153624596570) (lf 1597575) (lf 1597575)) (node (lf 105015642841239) (lf 6493974572352735019030) (lf 105015642841239) (lf 105015642841239)) (lf 136904835916005) (lf 3441021)) (node (node (lf 2214731791) (lf 1022425977131155478) (lf 2214731791) (lf 2214731791)) (node (lf 127007486173379) (lf 7010510433512864399392) (lf 127007486173379) (lf 127007486173379)) (lf 1974385) (lf 8322236423)) (node (node (lf 745499) (lf 124809335472216) (lf 745499) (lf 745499)) (lf 14430134467) (lf 8121032793) (lf 113258019799092)) (node (node (lf 1035927981128999046) (lf 7010483402019495477262) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 6376087631) (lf 3178809) (lf 1117019159478976570))) (node (node (node (lf 122887) (lf 1117019159747559526) (lf 122887) (lf 122887)) (node (lf 12416639145) (lf 8191210135125922136086) (lf 12416639145) (lf 12416639145)) (lf 9150666052578913616040) (lf 123154362794036)) (node (node (lf 10134659219) (lf 1022439171539320858) (lf 10134659219) (lf 10134659219)) (node (lf 14564270279) (lf 120957017128992) (lf 14564270279) (lf 14564270279)) (lf 974899) (lf 123151745187886)) (node (node (lf 4228128795) (lf 6493947545257412608012) (lf 4228128795) (lf 4228128795)) (lf 122610110882003) (lf 974911) (lf 1008906378532044854)) (node (node (lf 12416524453) (lf 990900779202691086) (lf 12416524453) (lf 12416524453)) (lf 53332689952801) (lf 3457357) (lf 1035940072803582028))) (node (node (node (lf 1646727) (lf 1044959917515800588) (lf 1646727) (lf 1646727)) (node (lf 516155) (lf 990882088310046746) (lf 516155) (lf 516155)) (lf 1941675) (lf 126452897726522)) (node (node (lf 1237015) (lf 1022424878559035428) (lf 1237015) (lf 1237015)) (node (lf 121509793849485) (lf 8191210153817619808312) (lf 121509793849485) (lf 121509793849485)) (lf 1859795) (lf 131948912001070)) (node (node (lf 6375858199) (lf 990900779068473356) (lf 6375858199) (lf 6375858199)) (lf 53332287348821) (lf 3260681) (lf 1116992771468492854)) (node (node (lf 26941189316623) (lf 8191075026037589147668) (lf 26941189316623) (lf 26941189316623)) (lf 843875) (lf 3178841) (lf 8855464089352839921742))) (node (node (node (lf 13624270987) (lf 1022405086275698708) (lf 13624270987) (lf 13624270987)) (node (lf 13356277955) (lf 990896381961420826) (lf 13356277955) (lf 13356277955)) (lf 16175177933) (lf 113258758373454)) (node (node (lf 5972893717) (lf 1022435875420307518) (lf 5972893717) (lf 5972893717)) (node (lf 1071978770998051014) (lf 120960775290960) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8121147495) (lf 1117015860944044078)) (node (node (lf 12013838499) (lf 7010438366023221690382) (lf 12013838499) (lf 12013838499)) (lf 1558297154224275530) (lf 3522847) (lf 117656066375738)) (node (node (lf 3959857203) (lf 990900779605344276) (lf 3959857203) (lf 3959857203)) (lf 57731273252903) (lf 3359083) (lf 1080987063388209236)))) (node (node (node (node (lf 1335443) (lf 1080990361923141722) (lf 1335443) (lf 1335443)) (node (lf 7010591510958326464662) (lf 7969714098252183502870) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 136905372803301) (lf 3359103)) (node (node (lf 3288473613) (lf 1022439171270885398) (lf 3288473613) (lf 3288473613)) (node (lf 8486466154191170060422) (lf 990888685782564896) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7583965233) (lf 1080987064931844192)) (node (node (lf 10403070090) (lf 138003609256030) (lf 10403070090) (lf 10403070090)) (lf 12544182333624451366932) (lf 136905775456473) (lf 131948912214068)) (node (node (lf 3825541159) (lf 990879888481452046) (lf 3825541159) (lf 3825541159)) (lf 6376054863) (lf 3309881) (lf 136347764326458))) (node (node (node (lf 1171591) (lf 1022401787203895308) (lf 1171591) (lf 1171591)) (node (lf 16711622809) (lf 990910675344359446) (lf 16711622809) (lf 16711622809)) (lf 892971) (lf 100064618299446)) (node (node (lf 10403111059) (lf 1022421579755667488) (lf 10403111059) (lf 10403111059)) (node (lf 15638143177) (lf 1044956070567280672) (lf 15638143177) (lf 15638143177)) (lf 13651122103079349665842) (lf 1008906378532012078)) (node (node (lf 6375612439) (lf 7010483400919983849484) (lf 6375612439) (lf 6375612439)) (lf 122610110881943) (lf 1024113) (lf 927841587118587958)) (node (node (lf 15637881001) (lf 8191327224318187470862) (lf 15637881001) (lf 15637881001)) (lf 6510288929) (lf 3244369) (lf 963883575995449422))) (node (node (node (lf 1646737) (lf 1022405085873045518) (lf 1646737) (lf 1646737)) (node (lf 1564854) (lf 8191102050933888303130) (lf 1564854) (lf 1564854)) (lf 1958059) (lf 136348502523962)) (node (node (lf 118209782161559) (lf 1022424878693253158) (lf 118209782161559) (lf 118209782161559)) (node (lf 990904631520952460) (lf 990900782423916606) (lf 990904631520952460) (lf 990904631520952460)) (lf 2007157) (lf 1008918473160097838)) (node (node (lf 10551960982613844508686) (lf 1044956069225103372) (lf 10551960982613844508686) (lf 10551960982613844508686)) (lf 123709622509769) (lf 3326221) (lf 112158508154938)) (node (node (lf 91277957943849737030778894) (lf 7231916391796985692180) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1859747) (lf 3359067) (lf 1080977168588996686))) (node (node (node (lf 13758472331) (lf 1022424877485293588) (lf 13758472331) (lf 13758472331)) (node (lf 1613893) (lf 990900780007997466) (lf 1613893) (lf 1613893)) (lf 1941709) (lf 131950321729620)) (node (node (lf 10268893333) (lf 1022435875822960708) (lf 10268893333) (lf 10268893333)) (node (lf 1071978770998018190) (lf 1044957174105440350) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 974903) (lf 131949717749806)) (node (node (lf 10773132748219717271556) (lf 5903651735997144842254) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 12765570287405265141786) (lf 3260709) (lf 131948912263226)) (node (node (lf 100067571941522) (lf 8191327227616722354196) (lf 100067571941522) (lf 100067571941522)) (lf 128108608413863) (lf 3482023) (lf 126452159529044))))) (node (node (node (node (node (lf 286739) (lf 1080981565830021206) (lf 286739) (lf 286739)) (node (lf 34638441930791) (lf 6789095455934860443670) (lf 34638441930791) (lf 34638441930791)) (lf 1908841) (lf 3252619)) (node (node (lf 81605370723237347941498886) (lf 1022439171136667668) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1026932878649892996) (lf 990910675612794906) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7449927727) (lf 1117010364392734806)) (node (node (lf 12416393365) (lf 1022435875957178438) (lf 12416393365) (lf 12416393365)) (lf 101553901350691461298487312) (lf 16712130775) (lf 6040272948)) (node (node (lf 56628540203047) (lf 7231817309306648477710) (lf 56628540203047) (lf 56628540203047)) (lf 6510338139) (lf 3506479) (lf 1080987063388209210))) (node (node (node (lf 172037) (lf 1026943868665102432) (lf 172037) (lf 172037)) (node (lf 9076653868811560468630) (lf 7010555464011580047382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 136905372803273) (lf 3506559)) (node (node (lf 9731956877) (lf 1022413882771505178) (lf 9731956877) (lf 9731956877)) (node (lf 5436416069) (lf 855771895499833376) (lf 5436416069) (lf 5436416069)) (lf 132506990739632) (lf 1117019160485757030)) (node (node (lf 2214813717) (lf 990869992742436876) (lf 2214813717) (lf 2214813717)) (lf 52232775721031) (lf 1121531563521933496) (lf 131948912263220)) (node (node (lf 3825606697) (lf 7010591488410552565774) (lf 3825606697) (lf 3825606697)) (lf 15034212558) (lf 3473723) (lf 1080976068271833164))) (node (node (node (lf 598021) (lf 1022421578413490188) (lf 598021) (lf 598021)) (node (lf 1414162721943142426) (lf 7231844337501482516506) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 811051) (lf 113258757996602)) (node (node (lf 7748434236364146507923) (lf 1022435873407041568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13758980291) (lf 120957419782182) (lf 13758980291) (lf 13758980291)) (lf 2007219) (lf 113254932627502)) (node (node (lf 4228079639) (lf 7010591487311040937996) (lf 4228079639) (lf 4228079639)) (lf 9076798002144061571270) (lf 8389599345) (lf 8855446061760190873654)) (node (node (lf 11879620749) (lf 990874391325884436) (lf 11879620749) (lf 11879620749)) (lf 123709890961569) (lf 3424597) (lf 963883578277150798))) (node (node (node (lf 1138699) (lf 1022435872199081998) (lf 1138699) (lf 1138699)) (node (lf 12819243169) (lf 8560081968405024210970) (lf 12819243169) (lf 12819243169)) (lf 9224444023323630321834) (lf 1008918475777507404)) (node (node (lf 963870385950048390) (lf 124806381568048) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 52232238784583) (lf 8191327250706466537534) (lf 52232238784583) (lf 52232238784583)) (lf 8389566549) (lf 8322187310)) (node (node (lf 794657) (lf 7010429358823966933006) (lf 794657) (lf 794657)) (lf 136904298930377) (lf 3293463) (lf 6040485946)) (node (node (lf 1450153) (lf 990893083023835156) (lf 1450153) (lf 1450153)) (lf 134705812644037) (lf 3539291) (lf 123151745499220)))) (node (node (node (node (lf 1204357) (lf 1035951066443415642) (lf 1204357) (lf 1204357)) (node (lf 93696104730989123407855654) (lf 990876590483390486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 66528037642343) (lf 3375485)) (node (node (lf 113259295359110) (lf 1022407285433204758) (lf 113259295359110) (lf 113259295359110)) (node (lf 98531217821732469624815622) (lf 6493992592248802672672) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175194343) (lf 136347495645191)) (node (node (lf 14564139161) (lf 15235514448) (lf 14564139161) (lf 14564139161)) (lf 5839167571) (lf 16577650871) (lf 1008918473160097844)) (node (node (lf 819747502366670982) (lf 8191048001141289992206) (lf 819747502366670982) (lf 819747502366670982)) (lf 52232909938767) (lf 3375413) (lf 1080989262411497530))) (node (node (node (lf 1220741) (lf 1080989263216902244) (lf 1220741) (lf 1220741)) (node (lf 94300641405253634983526424) (lf 855766397941694486) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 8855486620552901755048) (lf 136348502523950)) (node (node (lf 11879456909) (lf 1022435873004388378) (lf 11879456909) (lf 11879456909)) (node (lf 7047094345) (lf 8560145022098342395936) (lf 7047094345) (lf 7047094345)) (lf 958515) (lf 131950456045680)) (node (node (lf 156132798840852) (lf 8191020978444014092300) (lf 156132798840852) (lf 156132798840852)) (lf 103367511432038939215151174) (lf 1121530463204868280) (lf 125352647884852)) (node (node (lf 11879653543) (lf 7969849201842958352398) (lf 11879653543) (lf 11879653543)) (lf 6510338137) (lf 3547567) (lf 1026932871938129996))) (node (node (node (lf 79791760605869320014184452) (lf 1022435872064864268) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 4228341815) (lf 8191075029336124031002) (lf 4228341815) (lf 4228341815)) (lf 1941731) (lf 123154362794042)) (node (node (lf 83572884127876) (lf 1044959918857977888) (lf 83572884127876) (lf 83572884127876)) (node (lf 1679437) (lf 999920075367235632) (lf 1679437) (lf 1679437)) (lf 2023603) (lf 123151745237038)) (node (node (lf 6375858203) (lf 7969849200743446724620) (lf 6375858203) (lf 6375858203)) (lf 9076798002144061472918) (lf 3383707) (lf 1035927978175676470)) (node (node (lf 1941645) (lf 8191048004439824875540) (lf 1941645) (lf 1941645)) (lf 123709958062240) (lf 3408215) (lf 113258019897422))) (node (node (node (lf 10403029131) (lf 1044959917650018318) (lf 10403029131) (lf 10403029131)) (node (lf 12416589985) (lf 7231979445490303877146) (lf 12416589985) (lf 12416589985)) (lf 7315693645) (lf 963883579015348302)) (node (node (lf 5972893719) (lf 1022439173552586808) (lf 5972893719) (lf 5972893719)) (node (lf 100949364644900102929465358) (lf 120959567265862) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16712114405) (lf 136347495645230)) (node (node (lf 1335331) (lf 5903633721598635327502) (lf 1335331) (lf 1335331)) (lf 1117015867454570648) (lf 3522845) (lf 8322187322)) (node (node (lf 16174686377) (lf 990896381558767636) (lf 16174686377) (lf 16174686377)) (lf 8707908163813707907236) (lf 3457381) (lf 8322236500)))) (node (node (node (node (lf 1204363) (lf 1035953265466703962) (lf 1204363) (lf 1204363)) (node (lf 100617327796375) (lf 6789122477532624715798) (lf 100617327796375) (lf 100617327796375)) (lf 136905372803303) (lf 3473789)) (node (node (lf 3288473615) (lf 124804636737558) (lf 3288473615) (lf 3288473615)) (node (lf 127008023109831) (lf 6789194540624220913696) (lf 127008023109831) (lf 127008023109831)) (lf 7584161873) (lf 9060712538)) (node (node (lf 6107389979) (lf 1022439175700070488) (lf 6107389979) (lf 6107389979)) (lf 14430134419) (lf 8121032761) (lf 6040485940)) (node (node (lf 1384489) (lf 7231844330904412749838) (lf 1384489) (lf 1384489)) (lf 6376087631) (lf 3211577) (lf 126452159529018))) (node (node (node (lf 188423) (lf 1117024657305698416) (lf 188423) (lf 188423)) (node (lf 16711622839) (lf 8560145016600784257046) (lf 16711622839) (lf 16711622839)) (lf 909421) (lf 131950321729588)) (node (node (lf 10403094675) (lf 1130525562596212762) (lf 10403094675) (lf 10403094675)) (node (lf 15638012103) (lf 1044923081460154400) (lf 15638012103) (lf 15638012103)) (lf 811091) (lf 8321925166)) (node (node (lf 6375612443) (lf 7010456379322219577356) (lf 6375612443) (lf 6375612443)) (lf 119311441748167) (lf 778303) (lf 1035927976698921014)) (node (node (lf 15637749925) (lf 120955809169422) (lf 15637749925) (lf 15637749925)) (lf 6510338081) (lf 3490125) (lf 1008919572671791182))) (node (node (node (lf 1253509) (lf 1022398488803180558) (lf 1253509) (lf 1253509)) (node (lf 4228309039) (lf 8191093043734633545754) (lf 4228309039) (lf 4228309039)) (lf 1958115) (lf 131950321729594)) (node (node (lf 5838921751) (lf 124809335046180) (lf 5838921751) (lf 5838921751)) (node (lf 121509793800333) (lf 990900782021263416) (lf 121509793800333) (lf 121509793800333)) (lf 1859763) (lf 136347495383086)) (node (node (lf 6375858191) (lf 120955674951692) (lf 6375858191) (lf 6375858191)) (lf 66526963769429) (lf 3293449) (lf 112155823800378)) (node (node (lf 34637904994319) (lf 6789140490831622602772) (lf 34637904994319) (lf 34637904994319)) (lf 1876195) (lf 3227993) (lf 1026933973060452430))) (node (node (node (lf 7453250302387237781643) (lf 1022408384810631188) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 13624713411) (lf 8191210137324945391642) (lf 13624713411) (lf 13624713411)) (lf 1974509) (lf 9060434004)) (node (node (lf 3825475609) (lf 138003474792510) (lf 3825475609) (lf 3825475609)) (node (lf 999912930287337614) (lf 122060555403344) (lf 999912930287337614) (lf 999912930287337614)) (lf 8121147447) (lf 123153624596526)) (node (node (lf 11476983971) (lf 675618014800035854) (lf 11476983971) (lf 11476983971)) (lf 1558297154224275482) (lf 3178789) (lf 123151745499194)) (node (node (lf 3959873587) (lf 120956211822612) (lf 3959873587) (lf 3959873587)) (lf 108203214782563847118798918) (lf 3457387) (lf 1117015860944044116)))) (node (node (node (node (lf 1597587) (lf 1117024657037197402) (lf 1597587) (lf 1597587)) (node (lf 9076653869361651925158) (lf 990879889018322966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 132506789388489) (lf 3383707)) (node (node (lf 5435957261) (lf 1044959918186889238) (lf 5435957261) (lf 5435957261)) (node (lf 1646665) (lf 8560081971703559094304) (lf 1646665) (lf 1646665)) (lf 132507124990184) (lf 1035953267681312868)) (node (node (lf 1269906) (lf 127558584336488) (lf 1269906) (lf 1269906)) (lf 12544308436063486623764) (lf 136905641238745) (lf 8322187316)) (node (node (lf 7046766631) (lf 8191075022739054264334) (lf 7046766631) (lf 7046766631)) (lf 778327) (lf 3326265) (lf 927853681746493516))) (node (node (node (lf 1237127) (lf 1022405085738827788) (lf 1237127) (lf 1237127)) (node (lf 1116994424628641944) (lf 999920073622405142) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 909411) (lf 918834388602028086)) (node (node (lf 12013723795) (lf 1130507970812559392) (lf 12013723795) (lf 12013723795)) (node (lf 5302231115) (lf 120957285564452) (lf 5302231115) (lf 5302231115)) (lf 2023669) (lf 1080963973643681838)) (node (node (lf 4228128783) (lf 990879888347234316) (lf 4228128783) (lf 4228128783)) (lf 135804250415303) (lf 1024097) (lf 1080963973643927606)) (node (node (lf 3959808043) (lf 999920073085534222) (lf 3959808043) (lf 3959808043)) (lf 6510223393) (lf 3260753) (lf 8265105228598277226574))) (node (node (node (lf 1384601) (lf 1022408384407977998) (lf 1384601) (lf 1384601)) (node (lf 1564857) (lf 7010555466210603302938) (lf 1564857) (lf 1564857)) (lf 1859787) (lf 8926494778)) (node (node (lf 118209782145171) (lf 1022425978204897318) (lf 118209782145171) (lf 118209782145171)) (node (lf 1062962225558880396) (lf 972881979022901310) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8389599349) (lf 112158508154926)) (node (node (lf 10551960982613441822734) (lf 5534689832924518449166) (lf 10551960982613441822734) (lf 10551960982613441822734)) (lf 136904298930391) (lf 3162383) (lf 113255335444538)) (node (node (lf 1450033) (lf 792714903646765076) (lf 1450033) (lf 1450033)) (lf 1876069) (lf 3391835) (lf 1117005965608026190))) (node (node (node (lf 13758505101) (lf 1022425976996937748) (lf 13758505101) (lf 13758505101)) (node (lf 55531042086981) (lf 8191246166121964421146) (lf 55531042086981) (lf 55531042086981)) (lf 925807) (lf 8926494804)) (node (node (lf 10805780631) (lf 124809335308356) (lf 10805780631) (lf 10805780631)) (lf 53331750412365) (lf 7986798679) (lf 136347764326446)) (node (node (lf 10773348921001831055364) (lf 6125012664882062114830) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1835229) (lf 3309861) (lf 136347495645242)) (node (node (lf 31339638464533) (lf 999920073488187412) (lf 31339638464533) (lf 31339638464533)) (lf 9076870068535266394310) (lf 3359091) (lf 1117024657037197396))))) (node (node (node (node (node (lf 548899) (lf 117656066408534) (lf 548899) (lf 548899)) (node (lf 34638441930775) (lf 7010456384819777716246) (lf 34638441930775) (lf 34638441930775)) (lf 62129454243941) (lf 3449251)) (node (node (lf 79174434898054) (lf 1044959918052671508) (lf 79174434898054) (lf 79174434898054)) (node (lf 1630279) (lf 8191327230915257237530) (lf 1630279) (lf 1630279)) (lf 909391) (lf 125353386082394)) (node (node (lf 14563877013) (lf 124809335324742) (lf 14563877013) (lf 14563877013)) (lf 101553901350691461298454544) (lf 16712130743) (lf 123151745237044)) (node (node (lf 88858040197222780681601030) (lf 693632413309550606) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6510338135) (lf 3244337) (lf 1117015860944044090))) (node (node (node (lf 303109) (lf 9150666047623862812768) (lf 303109) (lf 303109)) (node (lf 1515577) (lf 990888685111476246) (lf 1515577) (lf 1515577)) (lf 136905372803241) (lf 3539327)) (node (node (lf 10805715087) (lf 1022424877887946778) (lf 10805715087) (lf 10805715087)) (node (lf 5973286981) (lf 7969849211738563002400) (lf 5973286981) (lf 5973286981)) (lf 974965) (lf 126452763689062)) (node (node (lf 2214813709) (lf 8190993956846249820172) (lf 2214813709) (lf 2214813709)) (lf 52232775720983) (lf 1121531563521802424) (lf 8322236468)) (node (node (lf 7046832169) (lf 990893082621181966) (lf 7046832169) (lf 7046832169)) (lf 14967029966) (lf 3506491) (lf 1117004865827668044))) (node (node (node (lf 598033) (lf 1022424876948422668) (lf 598033) (lf 598033)) (node (lf 11584834533905444192282) (lf 720660608143589402) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 614443) (lf 9060384826)) (node (node (lf 1220629) (lf 124809335013408) (lf 1220629) (lf 1220629)) (node (lf 13758980235) (lf 8191210149419573297200) (lf 13758980235) (lf 13758980235)) (lf 2056439) (lf 5637619758)) (node (node (lf 6375563287) (lf 990893082486964236) (lf 6375563287) (lf 6375563287)) (lf 8191327264458147414166) (lf 3162371) (lf 1008906380411404342)) (node (node (lf 1450125) (lf 5903651739295679725588) (lf 1450125) (lf 1450125)) (lf 123709958095064) (lf 3473749) (lf 1008919572671840334))) (node (node (node (lf 1006739467) (lf 124809334865934) (lf 1006739467) (lf 1006739467)) (node (lf 1515697) (lf 7010591495007622332442) (lf 1515697) (lf 1515697)) (lf 1941613) (lf 1035940073541779532)) (node (node (lf 1253401) (lf 1044959919931719728) (lf 1253401) (lf 1253401)) (node (lf 44535523106831) (lf 999920076306759742) (lf 44535523106831) (lf 44535523106831)) (lf 8389566517) (lf 117656066375726)) (node (node (lf 15100813465) (lf 990873291411587086) (lf 15100813465) (lf 15100813465)) (lf 136904298930329) (lf 3375389) (lf 123151745450042)) (node (node (lf 1450129) (lf 7231979442191768993812) (lf 1450129) (lf 1450129)) (lf 128108474179749) (lf 3318163) (lf 125351037190228)))) (node (node (node (node (lf 1138823) (lf 1080987063388209242) (lf 1138823) (lf 1138823)) (node (lf 105015777091735) (lf 8191048005539336503318) (lf 105015777091735) (lf 105015777091735)) (lf 66528037642341) (lf 3391869)) (node (node (lf 1187857) (lf 1022408384944848918) (lf 1187857) (lf 1187857)) (node (lf 118211393167559) (lf 6789140497428692369440) (lf 118211393167559) (lf 118211393167559)) (lf 16175194319) (lf 8322236421)) (node (node (lf 1269787) (lf 124809468690512) (lf 1269787) (lf 1269787)) (lf 6107603027) (lf 2039929) (lf 112158508154932)) (node (node (lf 1035920284480454790) (lf 6493974567954688507918) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 6376087639) (lf 3424565) (lf 125352647884858))) (node (node (node (lf 1351813) (lf 1117018060235931748) (lf 1351813) (lf 1351813)) (node (lf 11511308765289750265880) (lf 7969849206241004863510) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 9150634525732254580904) (lf 8926494766)) (node (node (lf 11879587985) (lf 124809334964250) (lf 11879587985) (lf 11879587985)) (node (lf 7047159881) (lf 990900780410650656) (lf 7047159881) (lf 7047159881)) (lf 974947) (lf 136348368339064)) (node (node (lf 2214813719) (lf 7010438364923710062604) (lf 2214813719) (lf 2214813719)) (lf 103367511432038939215151126) (lf 208915598835820) (lf 131949717749812)) (node (node (lf 12416524455) (lf 990896381156114446) (lf 12416524455) (lf 12416524455)) (lf 53332690018337) (lf 3162439) (lf 8412724216084984234060))) (node (node (node (lf 1187975) (lf 124809334849548) (lf 1187975) (lf 1187975)) (node (lf 4228341807) (lf 8560009910810986151962) (lf 4228341807) (lf 4228341807)) (lf 2056429) (lf 125353386082362)) (node (node (lf 10000416900) (lf 1022408385884373028) (lf 10000416900) (lf 10000416900)) (node (lf 44535388872717) (lf 1044956071641022512) (lf 44535388872717) (lf 44535388872717)) (lf 2056419) (lf 125351036928046)) (node (node (lf 4228046863) (lf 990896381021896716) (lf 4228046863) (lf 4228046863)) (lf 9076798001593970114710) (lf 3178761) (lf 9150666024534118629430)) (node (node (lf 1062946280492531852) (lf 7010483405318030360596) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 123709823844512) (lf 3424599) (lf 8412724217184495861838))) (node (node (node (lf 10403045515) (lf 1022399588717477908) (lf 10403045515) (lf 10403045515)) (node (lf 104465954111648) (lf 855768596964950042) (lf 104465954111648) (lf 104465954111648)) (lf 8389501005) (lf 113258758094926)) (node (node (lf 2214797333) (lf 1044959920468590648) (lf 2214797333) (lf 2214797333)) (node (lf 100949364644899552838074382) (lf 990910678565584966) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16645005540) (lf 8322236462)) (node (node (lf 2617548835) (lf 6493929531958414721038) (lf 2617548835) (lf 2617548835)) (lf 1117012018962432152) (lf 3408159) (lf 1035945568885194810)) (node (node (lf 16174686353) (lf 8191210134026410508308) (lf 16174686353) (lf 16174686353)) (lf 9003074083391570215076) (lf 3506533) (lf 1026943867054456916)))) (node (node (node (node (lf 1335435) (lf 1080989262411497562) (lf 1335435) (lf 1335435)) (node (lf 105015642742935) (lf 7010483406417541988374) (lf 105015642742935) (lf 105015642742935)) (lf 136904835915977) (lf 3506557)) (node (node (lf 5435957263) (lf 1022435872735952918) (lf 5435957263) (lf 5435957263)) (node (lf 7896134315035445444742) (lf 7010555469509138186272) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7584161841) (lf 1026943869269082208)) (node (node (lf 6107389979) (lf 1044959922616074328) (lf 6107389979) (lf 6107389979)) (lf 48933972254741) (lf 8120901689) (lf 123151745450036)) (node (node (lf 2751782949) (lf 720654011073822734) (lf 2751782949) (lf 2751782949)) (lf 778331) (lf 3227961) (lf 1117024657037197370))) (node (node (node (lf 319495) (lf 1022398488668962828) (lf 319495) (lf 319495)) (node (lf 136901614297257) (lf 990900779739562006) (lf 136901614297257) (lf 136901614297257)) (lf 893027) (lf 8926494772)) (node (node (lf 12013707411) (lf 1044959918455324698) (lf 12013707411) (lf 12013707411)) (node (lf 14564270277) (lf 990910676015448096) (lf 14564270277) (lf 14564270277)) (lf 811059) (lf 100059450884142)) (node (node (lf 2214780943) (lf 990876589812301836) (lf 2214780943) (lf 2214780943)) (lf 119311441748119) (lf 1720439936224313406) (lf 8855355989767643299894)) (node (node (lf 12416589993) (lf 999877188910710798) (lf 12416589993) (lf 12416589993)) (lf 6510288977) (lf 3408207) (lf 1117005965339295822))) (node (node (node (lf 1253521) (lf 1022399588314824718) (lf 1253521) (lf 1253521)) (node (lf 516151) (lf 7010510430214329516058) (lf 516151) (lf 516151)) (lf 2056431) (lf 131950455947322)) (node (node (lf 84023517546404981246148614) (lf 1044959919126413348) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 130306960629901) (lf 120958627741752) (lf 130306960629901) (lf 130306960629901)) (lf 1728691) (lf 8321974318)) (node (node (lf 10551960966120767406094) (lf 990910674673270796) (lf 10551960966120767406094) (lf 10551960966120767406094)) (lf 103971162662587912732344344) (lf 3326217) (lf 1008918473160097850)) (node (node (lf 91277957943850287122169894) (lf 7010510426915794632724) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1892579) (lf 3277145) (lf 8855473096552094679118))) (node (node (node (lf 1155085) (lf 1022413882368851988) (lf 1155085) (lf 1155085)) (node (lf 14161584323) (lf 8560145018799807512602) (lf 14161584323) (lf 14161584323)) (lf 15906676941) (lf 123154362794068)) (node (node (lf 5972959257) (lf 1022439173955239998) (lf 5972959257) (lf 5972959257)) (node (lf 1071970524325265550) (lf 127558113624144) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 974951) (lf 125352647884846)) (node (node (lf 12013887651) (lf 990874390923231246) (lf 12013887651) (lf 12013887651)) (lf 1558297154224209946) (lf 3195173) (lf 125351037190202)) (node (node (lf 12282388643) (lf 1044916484390387732) (lf 12282388643) (lf 12282388643)) (lf 108203214782563847118798886) (lf 3506539) (lf 123153624596564)))) (node (node (node (node (lf 1597603) (lf 131949717749850) (lf 1597603) (lf 1597603)) (node (lf 9076653869361651925142) (lf 8191075027137100775446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 132506789388457) (lf 3408255)) (node (node (lf 3288604689) (lf 1022405086678351898) (lf 3288604689) (lf 3288604689)) (node (lf 4899528773) (lf 7010591498306157215776) (lf 4899528773) (lf 4899528773)) (lf 1085498367919587504) (lf 1080989263820882020)) (node (node (lf 1269898) (lf 1044959923018727518) (lf 1269898) (lf 1269898)) (lf 12544308434414017740820) (lf 136905641238713) (lf 1080981565829988404)) (node (node (lf 3288670245) (lf 7010555459613533536270) (lf 3288670245) (lf 3288670245)) (lf 778319) (lf 3359035) (lf 963882476215369804))) (node (node (node (lf 1368199) (lf 1022407284762116108) (lf 1368199) (lf 1368199)) (node (lf 1414164371814629418) (lf 6493974574551758274586) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 909387) (lf 1080963975053443126)) (node (node (lf 14161207443) (lf 1022424878290599968) (lf 14161207443) (lf 14161207443)) (node (lf 6107537483) (lf 999920074561929252) (lf 6107537483) (lf 6107537483)) (lf 2056437) (lf 1116992771199516718)) (node (node (lf 6375612431) (lf 8191075021639542636556) (lf 6375612431) (lf 6375612431)) (lf 119311441649815) (lf 991345) (lf 8855401025763917086774)) (node (node (lf 11879669901) (lf 5682272796012252938260) (lf 11879669901) (lf 11879669901)) (lf 123710025212121) (lf 3293521) (lf 8412679181188222074958))) (node (node (node (lf 1646745) (lf 1022413881966198798) (lf 1646745) (lf 1646745)) (node (lf 1564849) (lf 792718202181648410) (lf 1564849) (lf 1564849)) (lf 1859755) (lf 9060712506)) (node (node (lf 819738705199775878) (lf 1044959919260631078) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1062970472097464460) (lf 120959030394942) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8121131093) (lf 113258019799086)) (node (node (lf 1318945) (lf 5682263785514463297550) (lf 1318945) (lf 1318945)) (lf 123709622509721) (lf 3244303) (lf 1035941170838618170)) (node (node (lf 1369121227842846736) (lf 990888684977258516) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 57731139018789) (lf 3440987) (lf 117653784674388))) (node (node (node (lf 918813498284261508) (lf 124804502519828) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 918844288368394372) (lf 120956614475802) (lf 918844288368394372) (lf 918844288368394372)) (lf 7584210991) (lf 9060712532)) (node (node (lf 12416393367) (lf 1022439174357893188) (lf 12416393367) (lf 12416393367)) (lf 101553901350691461298487368) (lf 7986798647) (lf 100061598367796)) (node (node (lf 88255274414891845003001860) (lf 6493947546356924235790) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1810636) (lf 3162407) (lf 8322236474)) (node (node (lf 11363716797751741530132) (lf 1044956069761974292) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 9076870068535266394278) (lf 3391859) (lf 131949717749844))))))
set_option maxRecDepth 524288 in
private def p16262 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x117a0fcc1f9044917de1258b5687d30f541f445f585562cca1fbc3d307ed17a62658b8687eb0f4c1fa45e78a0a2e3a2e5c03d16750f861e883e082fb009c0be417f804e05fa0bdc02702f501e6011807881af00d406b4085806602120c4c0370311061e01b8186851b00e4146428b80720a2a2b4c6110ad1155e30e85568b7b18742e5457b8bf215ea2c4c5f90b1116c62fc85bc8b5b18142d845738b5a15ca2b6c5ad0ad917462f485d08b9317a42e445718bd215c22b5c5e90ad517662fd85f48b1f181c2c745c58c0e17122d5c5ab0bb117062d585c08b17179c2c5457d8bce15f2004c609001115fe304857e8977180c25d45578bfa12ea224c5f7089101362ab804c8aab1554026454f8a9e01322eec39704a6045c12084b90486111c25984410a6e187c30885dd06f52afe23a8abe968300f45a04b5180762d425d4c47316ed2e9e0d5818c96930f545a4429980820a62596c02d16592cbe0168b2e831f00fc0c74191807e064214dc04105350a5e0208296832700fc0c9407f805601fa067c02d019d023601d808c88070f5c2014b19805a2c62070c03d01c1039601e80e481c700f4071408b8076022a043c03b010d022601d8088819b00b406640df807a037a1f5c3d507d510061eb840087fb0f5c1fe4181805e060213fc03104fd0a0e0188282850300c4140428580620a121f6c3d507d90fbe1ea83ee96cf11c45b345f3807e17ca57fc03115fd166e2cd822e8a8f09641ce8b9a8013151c0044ba581460a845ae445f810e01c4039846480eb1364062807486270c4c18a802080eb117c22e807516790fde24083f6974713042648522974313b420d8522973f0e2c1cb881296a7141424783d7082a2d4a5cec041068d2e6e2428b0b89ee14da57dc3d107a620aa55fc1eb16ed1f4657d8abf07be2baa1f4c4ed16160fa2296c7d10a592e6628283490986149a5cbc48909021be23e8c389070a1f32296c7d10726204a295c52b097a14b25cacb63079d2e4e4a789ed02562aa25b1c36516c52e46092812b126d2e3e1b1834a971b123c16182f8844b25a400d80bb031e08924b4c03d007e0892493c98d12d204a44934b8b949628740a1899a9713003c008811a92a327c453c812912a12ca60788b3690f306f408888790485167e581859f0c3a2ca25c3c4c3066e149a5c2c4e70a5d2ca6271846b16512e0e2718b8188d614ba1ffc3d707fd2dfe20a8b6a96fb0b045804b7b8252227a5bcc48f05f52c0e0de8b0287ff105428183fe83af2dd40c181dd03ad2dde24784a096eb1054246849e93cf0c441c783748b7317ec2dc4949805a00ac01889e7154204ac4a44b73837a08fa595c23f10f32cac2cf484590f2211409588ba83f707ec26c4b71805600bc0f481cf16df116c2504b43837a07cc5a1823e96372c6c25d4b6d87420f320cbc19711bd2dae246849c87ff12341ff4b69846a141c2924b6787aa13b420d83e88bdb17ec2f64b6589c611ac1e8827d0bd60f821fac48107e91546302855100992d76183869996ba01322f5c5eb0c0e184c29740af8d3202bc29345618c1215825b1c36700c502be08480ae8bff18442ff84ba8d0319b41c98680870f0e1c1c2838f07261ef21c3c3870f8e0e644014387870e0e243dd4b6188ae07a4250459783c208bc2c3c5970b0d2d7e1cb85368c03181c30084ba8abb18242ae4b5b96be2d6c4034b5f871e0e643e64699821602be0578062895b045c25646978d2e1a640314b5d96ba15422eac3090baa2d7630285ba8abf157c2bcc6050af1047e0868062823b047c00a811c96b70e4c3e24b5983de07b40314b5783ea045c58483750b5316a42d685e48b9f181c2e74b558b5a16a22f8c5fb0be12d0e2248b430b492d4e14a83fc96a302a40444b4f8572018a2a9c5530099165e30285968b37179c2cd460f88e612722fac5f5089115262a4860e969b2d342e745db8c3a176a1b6c05b00be05aa1b4c48f09390d361b4805f06d90d1e1a684cb068d2d36303862085930b2c164802096970f5c24882950a12100a5a4c1b103560faa2f9c3d707b6063a2a6c54d0be611222f1c52f0892183430e85f28857178c2158b208a97152c2f14b478c221772588cb110bb92cf61ec83db004116ce2fd85b28c372cf430d4b45837a075a5a1c5fb0be92d0608080de967f176c59ec61d0c19160e2fd858296770234045801500ae038259cc0a7015209ba0c6c03f03192cde117804d0b32154e2fc8552853309cc14c4b35805e06ac0b88180819700b40fc80ca81a300b40684b33876e126c1834279808209e41618296966311dc239842c965f02d40654b2d816a04140654ab580820ad4031460b892e126c55a45778c1615da2d7c6090b5d16862d086110add12b659383770482176c2568b2b8a9a2ca6306852e964f167c2d3854d0a9618342f1837506ee12ac21c852e964b093c041815a964708e411d8062964313ec12b8536963f139427c830d163b2c74297860d0a9a167c2fe823f088a12ea58ec437087612ec11f8b1b8c02181c2d14b198166033a58bcb070a6d2c5602b836a8b6b16d4224854b0bed2c4e30e859e9623152430f4b0f81920c72586c3d507d12c2e15b85229613045c1234b078c3e2c1630885a0960707cc11f4b01861e0dca57fc273056213b41404afd8c3a186a215c54b0c4910a621480610855) (ReplayFast.packedGroup 6 0xf9c54881fd02de05fc0c4857f0ae9002602480450086158400480d702de080c0c88a92886301c45528177853a0a841528aa30bfa2a82038c29d00e22a9415082a515462a84139827e80e32a942b282c317ea2a841b18101142e014402a805d053a22ec45e82a1055a2a8c5568335067a0ce4139829515562fcc598843109b2123c5c6846500e205dc01080c1028e290a2b2cbf515420c8c0808a17020e273c058810d153e0124025829d154a0a841568aa3155a09cc14c828107f60f741f38a93152208240b781fd01ae05fc2be856497fb05444c94bfb80ce02125fcc33f02a2285a5fbc52104dd2fd61528aa480e70a7417188bb117a0a8415582ad15462a9c556829904e60a5c1fc833915560ba44c9808d00e601c423283e387c60a025f9c3e505012fc603580a501112d3e283821c860b00c45a742ff85fe011c1824bef85562442592c313069117ee15885fa8b43093c0de8b250b42090a5f6c10701a12fae085836b00b605aa5f4c0fd01c52f9e053808a97cb12440c5840297c701b408d4be180de046a5efc25917bb122429b4bdb8286264a5ecc58f03fd2f5e06481fe863f032418f4bd5817603825e9c3b705a12f462488509052a0ff2219c2bb08652f3e29e87f2979b12cc29b4bcb8a7a1e125e3c46b0bba1e325e2c117048107de0fb818e9783093c5dfc1bd16112ef621d8244976f10ec2974baf822e09125d5c11317030c3c1ba4b578a9214ba5a6c2c109160bba5a4cb1106ed2cee29e87288e9712443a54a2f88860dca413c06b004113fe24084ff0c422c8211cc4ed04711d3e59385dc8e9311bc297469983ea1a6239fc4e7097610dc29745f781f6037a215c1170bee0dd4220842a8bff0c3c27d81f109d61cf41b9843f088617fc590473d89f6177c2a586010c4a10f459044ff87a613fc30047398a7214f441347378106122c0ec46bd825e04cc51745578aae183234cc1f10e111906188830f0fc118fe160808309160bb230ec1f50481173608080e28b8706bc0c9458780b201740b544838b0e078a1f5c11104810cc607e80de865b11e41f7431988ee0a02181c69906050a3e084806284772cec11d828f06621d0c3a885390e9e0c6439c86bd0b850c6639e84ed0e9211ac26d8b5684772cec3a885390e9e1d0c1478bb706622e0439c823b0e7e1cf427c84910a06120c18783eb0e9211ac196873706320d445a6432d8c8218fc16182f3050e0cb41a88b48865b0cb42e68549176508ee281835d052a149c11d861c97031cf45be854b0c2e2d341ae873f09f20fac3a4846b17652d3628184830c8218fc5a4cbcd0a4d1d2e14a82f28d7b124426184bd052a0ff428e83448b8f09dc13f433186620e0c5d5874507421d0c2e1c73f0b8613e45e28bbc8b87122435e45bd89d61802197cb4d065d16b62d685ba863309f423684e9061a0c642e385c30bda16f41f0832d080a0a1c1fe46118a960dd2200c54b0c2e2eca1f5c5030622104c1f582390a460a1c2e68bc70a9210e45d943eb87fa10042258b4907d508e628184130a4614941a88239065a0a1c1fe840108960fae0c6817107d517f6139829689e704bc197433186620e9a241c365082e148a198c7430e720e0c24183310e9d120e24384f1177d0cc639c874305820e0c19884db09da1cf43a88749160211ac59f43e98b521772198c28f074a0d74284852308261d243a187510e720b041c1846b09c60cc21c8c01501190cc639e8b3f16010a3e30883910e860cc45e0874b051e2eba198c74b0e720cc43a784f3072a120c5df433185820e543a5848307d21cfc27e8289062217f42f085df0a9616e42e7862505de0cc40a7853687d32edc1c88365072a2f0402f85050c3a1cf415a852309b62df43a8854b07d22e02147c05f0a0a0d84147861c88430acc15a852287d3119c235874908420fa25c7c52f0c1a176c2fe45ff8bfe187a587c27d171d1c0e037808687230e4430845e3857a178a2a3c0ff01bd0e465db8bc107221d2c5e7873f0ea2190431f8bcb0e06151c27383cd0c420d442e2873d061a2c3a5e7cbb717820e44320863f06ba2f361e68bcb82d22c8a5e4c1bb08592f1e1888351065a1cf42e68b4716012f063a58bb717822eba5e2c61f168e17f25e1c58b0aa92f061c1874b07421ce43a1848309ee2efe39e8b7d0a9618945dec53704b21af25ddc253162e17725dcc1f304812ede5d58744976b01bc04641e18aaa162c0f0460788da181a5c7cb8f0bf12ece272852e9763187c5a385f8975f1cfc5d78742967f2cfc2974baf8bfa152c31285478a8e1af25a8c06f16a12eb603780888bdf0b0c17943f589fa188c31085f10b9e0fd4196840506a214aa2e4c3e1063217242f74bab8a7a1d425d2c2bf06e5178e0de85e2966f069459b4b9b837210b20f3c2c106e507960f381e500c52e3e18c8b878b8a177a5c0c6170a5d2d5e29782c10c1a176c580439187222cee1cb87428c0b02ec06f43918c0a0e42599c5550b16078a30ec347068a0c5406f46058c0a18463a785390ea1181635e82590e962e6c30f85490c0a1d42304c4ed0859181e13e83e08c0b1cf4282853d09ca1d141ae852709da2e043a44603837a091a1c8c73f07221af412c874b17361cfc30f8b470e8617f608989e685eb116417a439187221d0a2fdc273053517e615f8b0088bf00e45d242258076)) (q (ReplayFast.packedGroup 6 0x2cc211ec1bb047902fe23880be97cb142c5f24bfb81222fea1fbc4f707ed0ac60818b2e85270ac41494c23856e10825b0c44f16c12e9e0b88ba685330ac414c463f872a18fa610cb13047d307e08a8376983b0e4c1bb4c198fee11a43f981e918321fbc29c87f51837106c0bf4c1988d61fda60bcb110a6d2da620d84ed16d10dc62858402836f0aec1b8411f836e047a1f3c2b907cd305605487029827042c0b54c1180260a02607c48f058611cc2324c0d81520892168c2bd05a1155e5c281f10aad17a626184cb0a4d11fe1a385050bd20d120ecc47f03b1302e29f882898132f7c37a4c07882a14aa18cc47b05b109d618c82de82b709d40ad4c0587b20f545d6c05f050115c60538bac84eb15c431242738aa6175c1ac40c384fe09cc13a82f28013030c004418782de061a601c2b300c530061e2816a97ff00540434bfd85762fe22b0c56101ad2fe6085859487cf0f9c217423d821a148411e4bf785720a0216bc2d703012fd624a830897e70b5403f4bc3821a148415d836e84e709cc158827e971b0a841454219883611c424f42138426086426c4b6b80d6029403f4b3181660382592c0b5020d2c8e02b805b06e12c560dd842e886311d42184595805602ac031436988e20da20cdc19b0b292c361e0816a9527016c02c8281003e0602488c0190111041e08380cc852f0bc414b48f780b62c52479c8ad077222aa1d7c8f7075e23ca049c09310c5240643980f311891656102822a85530aa448082a51221065e2ca819711ad252607b80ef110123660358086917b041c1b845fd8146025443145c9856e0a022cac1a3033a233a154c2ad055223e22bec0990142212a2bcc2d505050fce22a845d05e60fcc44245778aee239c0cc88de8aef069c0ce88d887670ecc46288cb0756230a1d9c3b312160ebc48743b387720ecc48a457591020ee443f43f387ae221c43f887710ea126443e82e507e61f5a2b2c8bf024a229a2afc8c3024a22aa2adc10301a11566120812d0ad6169a17fc3d507b60bfa252c09f1665128e01c80351125104e20985130a2a23aa209c8ef0a2e245a1fdc3fb082511e61ea83db036a060222fc46d04fa1722218c1eb0941108e1de88f888430f541ec82808827230c1db88c487f70eec1de890a87f3235c44381fd11dd0fc608280d087cb187c582824087c7213c095888287bb2f0c0ef433d9222126c47343358992130421042ff8366060217dc909122a0ca444d42f585ce117a170c5e516aa090216dc5ad06010b5e23c8b0c852709cc1404191835e0642118c3cd02ce05a4118842504f305fc136852a84632c8c03184270a55088e20a849c8437141c10f42158a560d941b3818996b205fe252844b094505f607e80e082ef0a545e88173069e100c5a081b10036063207fc0ff01c505ce14a8509068905b620a8b6881b3063c10e40bf88222daa042c26d0a4d01e603c810101c22d0419b821300e501e605e80bf00e7147428d84d880e3006c00a80d9164901a605f80bd09b1019e03580a5010d005e00b80a7010d0196225845905b9012e170845105b5012616b82d308c9011e08180cc808b0bd417d40438896116416f40058342009c01a80eb0aa5000e11184cd0435000614e8aa505420a945518aa104e609fc0008a9700062a94054899305422a8c0228aa70086011c1df8004808f0a740228aa700022a5c0018aa5054a2a841568aad05422a8c139804307c602b416f827906720f2a021caa505422a8c0228aa700860a74023833906d5011e0008a9700062a94054899305422a8c0228aa7000b2aac0028bf902ed00165558001152e000c55282a5154202a44c982ad155a0a845518045154e0b0c17c83f917f217ea001c00300022a5c0218031154a0a841568aa3155a06e455a4001842a000449d8045154e012c19c833f1556285c024800112760014021802b008d012e00281dd008a2a9c021829d17ee0dba024c0a517f9011e55a81bb03ba09ba000c00500022a4414e8bf5154208c4038400981821362003c1730301000600089cf00860342000c0050002010c0948a43000e2a4c0b78bf515422524004899300ce074c0238ab50429011e023804b03762a7c55281fd00e605ec2af80848013010c14e803b00de0c1455282a1154609cc5f9828108460022003c043053a00fc0d8806317ea2522000c001000b2ab41568aa480030004001cbf51541000602c804300960a7400280650002000c0348a43154a0a84551827305020f740be85750aee15842ca8b2f053a0114553827317e6012402589cf000e05fc004c29d008a2a9c02188bb117a0dbc19a833d09b203040914007808a2a9c0218049053a07f454f8521047a0dbc1018323067e035c50b4005800a0a741188280800b0164023804b07ba0f9414982cd00f215642ad85790b8205f40b68005000e05bc549800907522a94039849b05fd00260228aa700860a7445d88bd00120dac50b833703110a4e14e827f046309cc10acaa305422a920c4c36b06e20d0420984d9042a06420bfc50f0a4208c454f4009808a2a9c021804900960a741b583710646143c290841300122a7c0c88593040608ba038c3e70501010e0218aa7008b0aac552404380960a74080810d020e285c54f89cf00e210c455282a1054a0ab45518aa1155a17ec14983fb07e22a4c104828107ba) (ReplayFast.packedGroup 6 0x26f41738af08247197c29c865b0076010409180450c8a192c32481e70bbe1714188838d0cbe00fc1a8864709ca0c74321828908020ffc27e464389e6193409180410022003c57883c5156204840928a7c89fb14ec32b44f38a7a197a091c4f30246195a279c4fd0c9e13cc32285cf0c860e0c1a88647161e192a2e7c48f008200ec40844fd89e61914009805309fa048c32b841b16ce07fc13f41238246150c32644fd8cb6048c2a0864c89e70b8c1d2812387860efc028805306a2048c32283a10c92192c18884f308021244201850306dd048e1df84fd07860104008800f00760d442e78783025e048c4c545cf826e2abc1738ab289fb010401d803d146e28e4173897689e713f41c18011001e00ec01e81230c962e2c24087df0a6e17e431085cf09e51f7e09c813314190ff620a83fc8c13182429547c3873a0e7c3e1460384fa1f7a2fbc25317be2c1c301415b84b2056a059c0b30bed1ff60208c028d7f095c12c86be8b2f06942cb479783e62f12379c7970de620743fe830f072e0fa41ba481185860bda3facbbd17091f7e06489f08f0f04c44d8476f8a7a12da379c1131039188e3b786228bb707cc2738b2a896f12dc40845bd83160dc225bc7f50bb6152c3c38117072e2e0225ac30f0b7912a625a84a9095e12dc58e442f87ae0f5421745db8de618942d387870912094440887df0bb6180a3efc4b316bd1e5627c839d0a6d176e08a878688930b0422443778bb62bf41bb8375087e12c429b479385823072100c4eb019208023c8c46f17091e3e036802085a30f4416847518ea207ec3cc415d82ba0dea328cbc109720dea0aec5e50ae60572127c083185a0e5432842438222093c0de82428f17092410e4231891a08c23c1c99b078626e23bcc397073a1f7a1aac35509151dbe2f6849e8ed3121c24486c48eb312240de82510a6e187c58287588ebf2f7c37d475b8a7e1ffa2eccae7027a26f206ec229052a1d2c5f280dd05910b4613e846d05a10af617b8c0d175108fe24382bd0bb216943118bcd047d0b4617e82d08eb30444121457b8af6166239acb3f18591b4612788788ca72c142a48bb7048505de24881768ca317842dc8b4c8c0f14fc41645f9871e305c4f3440d881a101c41745eb8f1e2c3c3ad44018f2a17e4118c79516021da4200876f04621e2c3ca84e50a721e4c20d879116d20da439a875f04ae0e645ab861e880308c43c587950c0e14e43c98505174108c63ca8bd304621e54235876909ca100429742318f2a14f43c186510ca60e0c1ce823106ba1dba200c4010e6a13ec36844018f2a14f43c1846b0ed213943288653046a100410a84050bd61da424f875903d22ea43bc8b7d0ebd1b46368860d15fa2f7a200c79508d610043b44bd38a721e4a580c53d0f051e463ca846b0f1607a460d45f98a761e422d9c5f90bc216cc15f827d08da2f4c587473985e60a6e159829a8c1f08d428385268c0f0d743c985390f29180607180df0a0a01a20f3c311071a079a2abc473094101560288054873313e41cc42b788e60ada24fc4e90c0d10de2738556882311cc24f42c5861e1ce42978437087218042ef8b0080870b7c0258043058a2fdc30743ed88220fb2168c2bd05a10fae0fa824b07d508a62848228986f07a427ac47516ed0e4e30e8393187d137e1ce880683f707ec29c853f0ffe07ec27a81f503d211d45bb83e50f7108a614a834e83ff123c30741fb83f614e427a82290a7e07fc39742298a7214fc40f41fb8a7209340f4847516ee137c2d185a70b1e152c114872703f61c4a30ec487072614da26fc1110c390e6624383990a6d08a626f81f50451302e24484870dbd3026041839f13612f660de8b2a97632c4c0384b1b88ea127a39ec3970e7a0dd22a2c5451815184e3098b84962f04240b5461397b2184a517c2570e651ce6309860d0c02176c5174247962e091a2a2c50f0a8a1ce21bcc1bd06f108a61148bd688870e5c12581f5061e045c5d8837b088e110c58d8b089763092c0fa8117186d2eae1cb8374973f07a45d44813820605aa1f2c4870222094c1cf83e50a6d13ce1ce84f28a9b0e5c5d88bde8a2318945ef4373863a2e1c1b9448b8a7213c45cf85110a961894604437989160af42a641ff861e032426f81f3022a07fc1bc844708862c6c122451190262e7c5d54445837a09120ffc1f309be177c2f2854b0b8a163c5aa831d03fe0914288844509752ebe5898bae98830e744014c3f9622079a3e3c39f072e1f1a619c2b5068d168608885a08b6b11cc61942b785860b72142c2b705090b462da82d0961f0c3c587417182e2073a49ec129127930f6153827287fb140c1fe4c3b828626f22f1c46f0916178a201c03f0082100a61cc463039d30b61ca8b7c83f7045c616401f803a007c0fd4c378bbe17943008b55088a091a61ac2b704fd30ce16182de801300240914c3193b229740948940985f266c50e8151157130b6187839505820dea41ac835105a1024418440f881e20ca615c9df1287298409489428897112c22c82d8953701342e0830093cb2a6c4ef812514c1251e4f28a690252251a614c10101c1309e1878378984b07a45ddc4750941075e0eb83fe82b712241cf808302b614da038c1f307d5015602a807088570e5c2154b31872e2eea587c4e9161d17d605185f487cf06d41f340fb81f6))) (q (q (ReplayFast.packedGroup 6 0xb54424884d1096210c01c8519077202843248b19106e009430a4649909200e442684c909a60d2c41c83290d0609ca0d4c649034e06a40d188e103862342324c8ef034a068447381c311ad15d62ba80b580ea00840958127110e02d445b45758aea01d407a82ad0b7601d404c802300420f54093829307aa0f64210828300be0b3430386150072128c58c887c8c2b01342e08bf48c0f21fc59788aa8b7704ac03a457580ea16ec09585748ac3158401045bb80ea0084210805f165e049c479457b907e0bfc421409f8142027c0e388e48acb22bc09288828817102c2b280208aa300e401b88dc81eb03dc07a88ea812702840494303916e04bc44e4081859a0a0a03ac07500420c0c0404325892e14543794303804216ec01083031846132422a845d09a60f5422683c10aca2e8c24e8293068a0bcc192430398460f541ec855117ee0c0a2a8c0a711b2193a289c4950679102e2268455093a2e8c486891d0aa2244a1f0c53b0e8d0cae07e816a864b0f541eb86070ad22d6c48a891f0a261924419430390da113422a849d174621942a8886285f708440c84181894210a203ac02100ea0206611840a80eb0c0c040802108aa11740c0864f1846158417b861500ea108458c836d07820bec0cd832a80eb0084040864f0ac20f8430a845d08aa0bdc01884c909a6135426784c10af60c941e087bd00ea014c21043258042308c3df8129109a212c19288508f7f0084611887f110a2204192c2e706491ef6327861501fa132426a858701c609a413085f3043918562b08c230992134c1a283c10b7515ee424812910f915861ea829287c3008432788ab010222a4173842111521174010845505ee308c45684c909a6016c02f8b0d068a22cc192c32506550606040802108aa11741eb80ab03020a642fd82f9074230140b541818042158401083d507b215e461183d507b22fdc2bd83e10c2a244c1508097059a00cc1ea83db123a1ef40c088d5004e068c210855b06da220c1d480f315351ef603084208d730084326c3d507b215e22bdc3d507b215ec141861585aa24322bdc3d705c60a64173856187c20b5448343e187aa0f64141430386060f842b0440982a222621f0c0810042115422e83d705f20a641f0819b8336243c173890887c3008461183d70532134c2648345080e0bec195c02118460f8217dc2fb06560c941938892865724141958896880f03f45ea43e188aa0f5422683d70f7e1f043e2846b09c614bc30a85ed07c210142038409093a2e8c37945618606020401084c908aa117426983d711960be4461829905d2230461188c507660d1419283cd0f790d5601e80bb04590c0e1aa802107aa1584149857b060616ee1b684208607117422a808105ee00cc1ea844d07b20f041e1842105062fdc029829d0c9e0b3424e822d017621bc44e8893112a225c01280f3092a0b9c04b83028af7117422a808105ee132426980d318460d2c1d345618042308c2b0456587aa0f645fb45618042102e2b0842086070f541eb87d30fae102c18145618572233446288c30992115422684c10ac10d5601080b5816a108402f80cc83370ba41758902804323f40cd887b163215944538355004222fc1e088ff028e22422b2c021117e066c158887a8ac3148c24e85518a26125437944238076209a1abc0ab02d500860cd887b163222440cd887b025e04dc453802110c10d561be88fc804300ec0104353814e05aa0d7c35706aa0d620cdc19b023a15920cdc19b0aa2238c0d788e90992115422684c10af623f20cdc5bb108e02ac211855111c606bc47480f10992135413088f10b0e05ac2f980fd0216236c10e889111f60744102819b01621ae435d859306a615822ddc12b117e09840d78551025622fc2dd864d11b6238c47484c909aa23c410e81d1040a1aec3c7c53d0d8119362c385f28b7723f409588bf0aa2238c0d788e90992115422684c10af70f1447c88fb0a4e128424d85170de515460e38847025609ac45f4423835e23a40fe81cb11a508b61ed83d900561e3a0d7c025035e236c01b857b04ce238c0cc8269117e03bc41781d310c2019c11682690c9908b613388e3035e236c01280370af6066413488bf01de23e4116882f03a6218424d85510b762ed41718423060d20be47c849b045a07822bdc8f90146027447181c7108d08b614e822c835f06bc2f9422d87aa0f5c47c82ab055223ec2908b1482f708b42bd817a8c0f15a4303882e905b08d40c846498812101c379406f80de04bc0988856855f13241ea83d709821924292406f9116050c42d4021805a0f6c1ec806f016a0082156c82d055e0ab4485482d97de245a0c8c3d707b6064240ec877117204944524811837613241ea83d709822f24057875a8f071e0c400c12b024e21c2217c1b9085d1f7e4448859026e227a3c1cb7b10e51d6e22a844d09410f7e46783df11b5195e26484d503da17cc12f821c885b0b741bf405987aa0f5c02d80590859193e22e83d5089a0f6416f82828c9b22fc4238127114d192629382bb1735191e20986f28c8b124414a83708c87190c1de83bb15e5190e55b83b7156515a629c853b0de515163ad880089fb13f425b85430de513f62a085448917150424585390fed13ce2b4812c81870ae4061438d884a109c031412389e6193432f812306ba14e432d41e795ea) (ReplayFast.packedGroup 6 0x34c5c5812f026e262a266ca6b139a07f452a44cb8252049c4e744bb8152018a257c145143d119e08881130ee90e2e1c5846689572564544812913f9000e01e803f0005128e01f81b100c512061f8852688e32d245904467872e3102231c4630936125c541446394be125453244498a0a30cc2914443945e094412686ba887b095c35b423f871208fa208c11102590ffe54f8a9103fa273a1dec11503b90ce619c83bb077a2b7219ccaa7076e2a92189c0f101f227ea188ca0f026e2632143caab146604bc53a42818e0a07c4398411f8a0e047a13cc16902ce09e41c68365031109e60b48167071a09e213bc397043304543a740a1857209dc140401781fa005c03180a101150836011809b0aa506be07682a3065206ba0ffc3d509da13620eec16d070a18420ebc25117b905b61c286250a8614f40b681d70a6e122437d41d78966150c29e816d0b4e1bec5df879882db075c0b686d683af05b423883850c4a0b2c244853709f210040eb877316a61d8a0ebc2e1050e093c3b6416d88e20e1431282cb0b0a05b40ee8489037a14dc25784fb09f21d343a081d716a6119c224873a83bb05b4312838503ba14dc27d86c083bb121c21e847103ba0ffc0c184150a0605b42a185910a62110c360831103ea083425d822709b614920eec16d070a189416585a70e9a13ec29b844108c505b62388313070a189416581dd0732128c37c82e1082a0ffc373816d16d208d457f86f7180e2cd419c87d083bb07fc23883850c4a0b2c2c287d9091a10541ff81830dbe302c5a281dd043210443ea879d0b661ee20ffc6250b4e0e142408471070a12ac20a81ff0dba2da437b85b30dc912ae1c2862505961be2251c3850c4a169c240c4890a6e12cc5df447788ee1e6a238c3850c4a150429e879b08e214dc25985a708ef2f0437e447189121bf2231c1f51611117e29e87fe88871bec36f8b530dcd0c4e1d4837c84471234239822285971204585418b8a16124420186450316037418982cb0e950376285849108060372211c50506ba2e82197c39d01aa0cbc211436988360da2211c39d1641002e0058810871b002c1c6442180161ff206ec00b01b906260058188842b002c10a431380160c4a0f2c00b03c9102e0058b9487fb002c5b140af801602ba1fdc00b16b10b2600582c887db002c59e437580162ad2031c00b00c50c8624482fe8637133429341938326170c0d8852a801b07cc00643038ad2151217fc4f90bf10b762728442857f1394368429f84ce195a147c4eb051d009e14f8026808711cc02141778a1205da148c25918110a3e0f98bd6851713ac5eb4283826225da13ec53f096d08de13e8ae88457095c129863a843f03c40fe822a830f067c0e881868423008c048854e83ef08dc5a741218016132c29185e903760a3a08fc00303ee087a082c4dd09ca1faa018cadb135e0b9c56f402f864212ac18d402d8016018c08f81b90a4900ae2728b3f184d00362738bd880170a0c006866b0cfa002c15f869080170a0c00586ab00560034335862f091200b4236828b0cba2d0c31b402d8506002c108869105061abc278800d0cd61534317402b87a20f4c35182910d4d0036141800b0d5611cc5b8400b850618bc015828b05061974016800d0016097c31b867d0d2204840648115139100ae141802b005e00c4082866b08f6073c0c8c46305b9041614186370a7e1abc016803103220a2c351865d160616942f6867d019209f4082849e85170a0c128865c850714ec141828b0cf50b8624683fc85070a2c14142ad89ca1cd2148c47105210a0e141860d162618ac31a865504a22c0a141c4e50e9215a431a828308d618ac32a81bd04a2176a148c02f00620fb2145c47516e10a0e34f866909da00bc018847707dd064601780310321084601886a316ce1aaa0e2c14b0286287a0d4c99d028e25b20d1ca4317b6285a0cec2e106e9065e4e8893d14950646276832c820b125c4ed40f789d2117a07ac39d0d0102d61cb839f0cdd02860308291031d027e2fe885f012e2392049c02b07b60f642114081828e22ba03ac09f0af9009e138828a80430084611802107aa0f645fb802108160f541ec8579004d01ae2bb81c5032d009e01380b5033a01ac05080750102009c0ca85f2810302042bb888f025e228c09b8c1510b9020617d887502562102035c027014201d417f8105032e2cbc0c8821106060bfc0cb81910422068c446812f1141009e0508021081601d41ea83d9004e01ac2bc8105109a2cbc09388ac80d7009c010840b07aa0f64440828305aa16ec426402780ea057c1fd802107aa0f640408021081601d4035840b055a028405a85610126023c03a80f7044e06a435c802701ea01342e08127084221f459688a8884310840828bf50c0d1086171887f10e20c24173849910aa2d4443b40f5811e01d407b8227004e01342e080f48353102c01082ad014202d42b0808f00ea03dc1ea83d9004a01342e085bb0af203d65fa884a8127023c03a80f7044e00841ea83d908420a0c02f82d50afa009c02685c10602212c093812b0c0d009e01380230af5023e2a882fb094501ae04780930afa01ac5f940b581ea02d442940f58042193420540a18042102c1ea83d9035215d4050857910a50286010840b035215d426484c10a5201d407a82ad07aa0f641418293059a)) (q (ReplayFast.packedGroup 6 0x77601781dd02fd0a2e23582be840b186c16541dd840a00bc5f6836303ba00f401d804f1826047429e8633019215e2102c02f08e62dd45d48363040a07740bf424d84a2075c5838b72840b19cc31c86a9024607de0f984f707c9077623a841b071a01f4612806508b606e654981ce82cb00b408881dd103d00be0048165005e2f3c0af8bcb16760324088812c805f05940048bcf0012059459d800902ca2f2c0f9802f04de089c11a853d0e8a0324145824d0c26163421d8c20805f0974124800902ca2f2c282853d005e1494276882302f306e45c1402f86a200240b28bcb049214f406481f30a3a01c42d18b550b8a163c30c802f04022e0c13d8179065a208a0b2c00910521cbc3ff816502be03243cc81f70b4e15ac20841f78f3200b403841658e5e1e645f687ff019204740b28111138d04b60f9812d0ace15b458986190fe906e65d8860c835b096436941778efe0e142f5877e80e7106c608838c805b1e6412886fa801305dc004849304ce0abc13e400982ee01cc12f826b04ce00240e3802d070209f41b181b906760b7c207400982ee097c1358267001200b659c827d005a0d841b181ac801305dc039825f04d609f41b0850506fa06e4199833b0012068a0dcc045067e1532016cb39007609f41b0850506c600b40dc84bb098a1c0c04381f7002a037c1f08205092a0b1a16fcb2f034501ce0bb825f04ce01cc060cb39011501ce1d2857c801305dc0e3827d06fa2c9416f85c3092a0bac039851d018200222bec17704be09ac1be85d90f8e193c1d88ab28a9b30bc3268a3d026e26f224cc14b1325024e049862a862330c424d81c594de252c09489e8835316cc32b413b838a06a4188813b0a9905de1be8176833b045c0ce417782ee09f21f6c0bb17c505de0bb83ed007a1264290826f0b0e2c645fe811d0bf90fb60bb84990a4209bc1b1816b014e04742be849b07d905de1308bed023a157a06ec0dd02ed071608781c481db0a8c076421f8342087a1abc10306ad19a624785ee82f706840bd461389ce184a32eca3114e6051c5734657933e25bc0a2897e8cab150c29d87f68c9f04fc0a089ae87c3150c1f0443d84b2094c21e464d827604fc4bb45d98bb22ae2324c127109d191609a813f131518ee01c8033136500664f98a7b0252254a004c27517c6006416f80088c6f0aec28d836e8bfb17f4305849b128518d657a8959059e2baa26cc4d9151a068454a440d881a27ca30ac3d907ae117422a87388c232a244fe81251571170e55989f5025625522c8c025165116164b389250252262a23dc47b0b8604d409d8a0c88f7292c50e81471571119608881130efd07060e08aec87db164453f42eb8c222aea0cec30f0339070617589b480f701ec1f6847b0382119224cc37d0aed118e2c284630c2a049424c42c589ca0b12315c06f0fbd17f64fa849b13bd17e62c88a09130e053c53745918b2218ac4ba45918292050c516457d9342289c0a18a608abf279424d855e815b02b401642c7858e2ab451081450b2115de2fe85f88ac3146431a85610afa15da2fec49b0bf918d624d85188c5f126c4cf45fd892a2b3a2fccacb092e2bda0fecabd03fa27d22bec131025e126c4ba45618936158228cc5190afa04c4097896e8afb263c0a18a128ac328644cb8143148d12662be84990ac1065e2fc81968abf29fc4fa8125156513762af887e850717f426e82831715185623185850c2a049424b89f68c5705144d544198832018a19ec33d0a26125c472461594be27740928a988c1727d44aa812914fd161630585848b872a240978a3c881f2e4c2078b930272170a207ca1d029e266a163c40f14ee04bc51a419188a6064213acc2305b100660258019058e09d2308c9ff0256256a16cc44d08ba0b621f6c4d509a60fb2303c05b00ae0dba2fec4dd141917e65c889cb024e24aa2f9c783107a200441b8125107506e60dc84ba8b8724c409589c48a9f287455481451495103e0998139142110360958952839306fc0e4846486330c6403f43db88a230e216bca6f15c2052c4d541fd83fa2b5a105c40d081e20aa003c2d7000e0f6a103c1a5033e2752102c20515a228b41048ac2840b081c51482051445081e103820b1581068e2a781a287db03141f6401f87b2007a2a6c13f12d5068e0d1854d12f6053c500455d825e04e409d8a7489b3067c0d28a8e87b70f6c26c4211842215745fd41ad807e06b403145b38b6629740a78a028b6705240a18a248af316cc2bc45bb941604e453840e981e203bc0748a14897700ec25d45b38b6604c4097895c8b6727040a189608a9f15342a7813d027225aa2c8ca4f092a291a052c03b014a018a2c2ca99092a2a722bec9e1092a27722bdc57b0a7e1ac22bdc4930ad10b7e227846105bd15e64af89c7026e26fa2bbc987026e28222bac1d103aa258a13ec54304f9158624d89f6865f13e419741dd861e07722a9c5090695153e5038a43026e260a2a6c54d029204cc0a2896c8a9b068c098812f12e507160d481c5025e04d44bc41a98a9a07140d4454d92f628040a88a4c8a8b0d745b6431f89d60c7a076c0ed06520d62298c0a70a530a5c178891082fb01a40be436b82160daa0e2c131038914664bf8a3f026e280a07bc351080a03da285c071160e1e52281c9c9148604ac49a44e9955227b40928a7289bb) (ReplayFast.packedGroup 6 0x2464203840910cd067e04f819b804209ec22e844d0859027e010827b08ba023c1b3809f019a00540cd819f0336023c04f806f164a09d458c8b6b0275066e037808f013e2c9458c835d078a0cd204fc09f03360474128419b88ba01bc04f808f06ba008413d80ab05b20c645b5801510ce24646148408813f047404f4137826e226a04fc4c9011e11541ae806f0c2a0f1422684c117e2137404f849d0a4a099c28987c30665027e037808f06ba0f5c1ec829b099213041d4837f0c2a2fc40cd8021078a137415282cd06ca0d9c29083dd007a02b440e809f0396081c18085bf0b16126c0f143dd811e0f14037835d066b18545f8813a8337066c1cf886a833f02ac18c408f899213042938269079a01be260806f09920efc29383f1098201bc26483bf0a4e099c260806f09920efc29383d50a460f5c22a844d09422f2419a808f053a16ec08e881d09020ea40108029105a11e412e8067013e067c1ee88c310e6216c46088c5093603cc17a43dd804200a44a482df07b9067e0cf8199119d01be08e84810b76008413d82d916d609444578b1900dd12062dd811d0b1a0efc2f984c1099212022c6c58d118d16ee1e184c1099209a429345ad915e213c09488828b1b19244574139963204e21f1c9570b1a2a12156c2ab1665050e15683e31322050c50a43e3826204bc4b8430787c6231a175c5ad060d0b7e175812505bd16d607e80bc82eb05d455b45b39646304a26cc03d0426036c2d9420789b20694103819f024a2942236c46d09f90ade15b82c30bf60af2236c1e908d906a60d4849b0bf1154e02b80d089eb0984157446d874a13d427e40e1822604443bd40d9802a033a05ec0e101c6006c05e80d888930df41574349852a154a174c46d13350486282834705d20d2402084490241116615585d5037d0d8e1b18459096d16ce20e84ee8b4f11fc1ba852a8a831bcc2b4875088a714142f4834a839f155c24681ce88330d745cc441780122e620e7c1cf07cf114c5b743638a8214f437e41cf82fe11d403283e7039d05d6093895682e305d40b841e1806607540f042e9897a130c1a442e585560a8457741c183820b9417489b286c30d8c1b0806286b3105c20c4185830a275a02ac0d1019e2fb402a41bf85560d62024c1bf0091163609489f88afb1bbc0eb877e8aeb14f4397456d8c2e1cfa2b5c0c90499082e10588348acf1bec29f86fc8acb14e43f5454f8a7e202a2a6c7db0a7e1f72280c2b70bf619a221bc501086d14b658882ca881b103455742518aca231a0ebc25103ae2c0a281c53b0f0911a62348bb28257232c442812b10a1132e28184cb12760494494421180660842207cae109362b1a1b5c2bb06d50a1e207828689cf122c52181531401138e0f48b1a897712ec4e742af855e26bc518814314e50abe157898b028a25da25dc9610292271a22fc45f14922a9c0a28a1a883f12ec257814512f1107620f841d00c5116e22d8aa708b629240a489988977052425744b5896a02540488932896b25fc04d892088db04f40a48a4a881f11b420744af936229d40a18a3289532a2451e81450cb908862838527098a088224ac49502661e1a24aca75027a2632236c46d0aba283c0a08a068917051c0a68a1688db04cc0978a3288bf1af42dd445b88b629c409889ac88b704cc09e89888503122c25b401f803e0a0222cc5390de91046395853b0e51103e2578a4c87c3095c11d43bb89ca138c2738718876b08d4295438984a6096436b437386e60eb41da8ab686f3303c2da845b037e2eea1b9caf907762ae2039c42500e50cce45988cb026221aa15ec48f05790cb64f68a730252253a17ec07d00c90b4616889d3127e04a452641ad84a606b2175c2eb03a207544be42eb9306074c52b42df8aea275c0e9896485a30b444e6812712590b46095812512710b1e51e8c3b15110abe0a4814f14190ab65028981026e290209cc54f055a04e40978a72855b28340998a30846f0aec0bf406588e601920f2c011001e00ec01e811b0c5505965bb83a4801308dc004400d8076010402240098012059434d800d06c60d840f2428597120a0a126c30f06e508fe4de8131151105960b28237801a0d8c1b0826b04be0fec0fbc03d0076003c008811903450596004845f001214f40b2879883bb11ac156419d83e606720bbc45108b21282032c065094100be0f984b4803f07d40f986fe801b0774282802f06c60d8400f800d02ee07dc3d087170ece19dc60c87ef02fe1e441c683d10c1a2afc37183790f6907de29e817786c2141400f847516ea0d8c3fb87a90eda19fc3fc8afb02fe0e342368abf0dca1ee412881bd047d0036017800d02fd007e5b084ed16ce2da42e3801f18690036017847516ea07741b18361080a106c0bb853d03ee08dc55f800d0db62d94378400d89ca0944254800d0f5e178c3e7400d88d62d94006870c846f106c2138405071a1a5c5b2866483ef1d5c5b2878082ef106c142838117da05dc3d8872b0c0620920bbcb9708360a141c08bed06a205dc612848f0a5a09340fb86dd0dee0bf411b424d8f3a1c4c30187d483ef06f412881f70596187c5828b030e1e0b4439641f78f660b4441541dd805e07742398b751752093429e87170ece1fc40fb87b4849b11cc5ba8ba90fee1c743b687b90ff607cc1c484f7049a1b920ebcb0703ad)))) (q (q (q (ReplayFast.packedGroup 6 0x4fe0f980c90ab104de0d28483045d03161cf80c4826b2a1c28b8a6a800f001c26c4105800e0ada076c007042503060038378817f001c0e4409f800e05f203cc0070c0101a6003806880e3001c03c4049800e089200fc00708e60e9c00f82c3181e123c5d482bd017e01241498190803f001c23983a7056e123c0248ba8801701c400f800b104213c41e683830afa1c9a005c071003e002c1e6839702260e8406085e50a962d54312839718160e2429b84b309e211da038c00b0a1e007c19183a90a8a027c3f6868f0d261c9c3e680c909d611943bf825303e601c42ac83e50b4605840b184b10b8a163c18f831d051e08040d08c3c813f002c00f83cd0a8a0e0c28783230752119406085df0bca152c2e28b550c4a03b408284b1094e12cc27b8533058204d43cb876d0dae032418f809f049904d635a84450e1504161c4861c81db17743b140c18f262e043dc409f854e0b04127808304e20a340ae85af0ba603b2047c09f0de5007e00f800b0a7615a429c83cd07060e84095808f020a1a3434587eb0f961df43768487022206f42d082bf0106194c0b084390b0216dc17682ef0e6e076c15081990949023e0898219011e152c31282cb04623092047c79317021eda00fc37f003e002a035c1131755007e28283230a8a04741e68383003e08d4295805b0a4e101426d84ed00d611cc5bf808f018204d412981110ca6187c16586e90516205209ac7770d9610045c182590409030638a87650fce1b84129859e811f044c10c8401011e2e042f0854b0be218941fb82cb03061e2a047c6c708021d7412c813480d701ac29d87250ef6205c129817880d7044c29d8b270bba1d843b581dd0f19007e1e683830a1e0b341d4801f092611cc5bf825b087a064c035811302221c143b287310d96100406080c9030901ae5218a7114de05840b18458803f01ac00f853b047613ec04740938a761fa2035c1130a7608ec59384fb07d61a6409b400b86fe002c1e683a7027e01ac410853f173e207a035c3cd027e0e9c03583830226024c3f1880b170213c42a585110dcd024e08989e7173e152c312838301261bca035c1130a9e11f4249806b05fd04fe1d3853b0a722e7c379400b800e0dfc1e683a7001611cc5b08ba9091e2dfc02482b680170f341c1813f02e2201c40f87270efe11f40054171871205c4244847d0df505c608982ff0fc61dcc0ce8720827f0f3409f853b0e4a20143bd800b04a6110421a85da827f0e0c29d813f0a0e08d429384db09da05c43f087710e3e094c0ce417182262e3c5938bc6827f190411d84fb0d3210ac09bc2c50ed504d629687928257094c12c86d481df2a5c4cf813114b9030658c81a307e20302062c39d0f75027e3a181fb0ef5024e278875e811f1dec1f287c881030e5c26f407b82e2063a01bc287006e139c2ae8a0680eb0504273406d80da01d40a6814102aa25ea03ac06d092a29340a4899c80db01b403a8499148501d609a813f130501b624a8aaa80d715a412c856680b7131418d40598832105a026c10f083d005e0538016806f04d4245402983d60bf200bc03f002d002e129850a800f001c00583d707aa10a40f4875a804314e43d4400788aa113424e800b07ae0f542148007006e2472003c021009e01440148c01000e00a403a802080530794010c06b04d601ac133804d00520164010800b082612dc02d825f053e1afc036404d88ba01ac02c8455001610bc15a82f3099200a42698345004209ac13383b3096e0e1c026402980520164010800b0992134c1a688bd05662c641a74029805209ac035406d875e22ea014c06b00b200a40e3806b8042115422684a100b7002c27e40598042002c236404d922a145c4764021800e2fb401040378ad2082a014c25f005100860108007078a04742f94029825614d44224021800e2fb40e38455089a128401b833d0042002c1ea83d7039615a410583f90e5d008601b833d08aa1134250800b004208b42a0825d09920f5c11981f88043001c1df810d006e0cf4010827b0552115422684a1078a0ea4005845d099e15041bf8233059a01ec03e842100c60bec179855106b601ac1f980290f8603bc4654037801611541ea844d07ae0602003c00704d209ac01b40078336001c1f881c7006f002c22a83d5089a0f5c2508429067a191a003c37f023a071c166805900b60ea4005802104f611541ea844d07ae1284214833d0de6104c003808105f601ac01480370d420f7c46f402980160f5c1ea8455089a1284214833d00da0084014804d0b820c2426e408189a61354062809280eb0144027816a80df0f14609400986ba0022003c02104f6132426984cf07aa13040d9800680db01d446180a31171016e01082a5054e242a02cc9491201002e02c800b00de002426484c104d20dac292405980b6002c02c806f00da04ac0048615070d01b6005805900de002430a8bf1070e21ac4658885024a22cc1aa813680b72fb40054059801601bc00483a280171324260852707e21324260852700b201b402d804f00162e8a036c06f0992130458b852680b302041838251004209ec036845d0632132422a84c10a4610c402c408186fa01be037819f011e2c9458c809f078a24640408898813f067c0478b25013e008413d845d089a10b42c6419f813e01bc0cf8307011e0d7430a85ad0ae2) (ReplayFast.packedGroup 6 0xc00f876506fe04743bc825302222a2453983a704be2dda006c3a1001a0312022c0c30fd900361d082950089001e006800680c700340bc4053801a0d62028c00d06c1013e006841c8083003413c403d801a0e3201dc00d0b2900c60068214802700341824011801a0ff2007c063001b00341be8051009e00340b5803b007a0a12006c031001a0044007803b007a004c1df81190505004e0188011001e00ec01e8013010a046c0664031801a0f04046400d801a00c201fca810936298a018c041007a00c41a380f5007a00ec0078011023601040188347007e2a1c5078a7d131a0ca433680830c5100fe08981110c9500c6020800f009e014401e803b0022046c09d816b02fa0f1405a803d007601f2009c0130ad215ec3564013809e010400780130076014c01f80e90062000c03f80a907860f145bc807904fe198431a80e90062007c07a40a9808203a401d803f01520f045bc8031003e0214008800f007a046412d843d01ea12ba054c03f011b003c008803b007a046c27a40318062098401f4031815203a401f808d07820f0c0188101008200f412c85390d0a2b8c56d8329146102a60548100811b0404020803b16f20234054c5390c590236007808d015100c60808041001e00ec29c862d00622de40468670806300fc080853901ba03a4020803b07420f04018867081d30144027816b007f2e2401f803b007a033612d81a2807f0414066803b007a068c09d8383007e14e4080403f849200fc35282cb0c3e2c14121862c819b00f401d81050222080c24980510022143c0668579046a07a407481430a3204dc0b1809512f5041608081230a72021432d4101820218c402082e10d52121427b865f16621a52080c65f0c6218e435884f1008200ec0f981d707ca0e0c5bc867281bb096431640c38a7a00a2054c5390ce100fe020803f091a0dc203cc1c103cd0116284849116962f4420181b1057601141af80c300c62de417980a902ed0116022822902022f440db849117a20114114810103161474179846100f101165e88045001206da022c4d10922015c179804508a20122061c18b17a22d2c0d8849106ba17bc21982f30186114406e8ba709860fba062c19302b9030619f8044811b0b8c0468290817f07d427d85f6815f29d41308a4c80d301a41a085cc815b02ec19840a1855603e42aa4073822a0ef40b684b10972152c60f8447087e091a00fc01f02fe01cc1ae801f00160672039c35d003e14ac136801f02fd01961cb815880870eec297401f86ba007c13c81a0803f000c1ae8193007a1414020834b09ae0c2c1d08415003e1984333866309ee0e4c124825712d218f200fc35d084610140c98383007a1414020834b0616105400f824900862e942f0854b0bda18941658679093e1a72021c6870d1219d431182ca803f07dc1ae8193007a010422983c1007600f41318b89055d000e021819f16c2007c282851b00ca000c1d383cc8007000c13c40658586123c05f8ba88007010c00f850500ce000c2e78be9074e03145c480ae803f01940d0801f0086067c11180ab015a0f041d08073089607a42ab407388360a6403980a101fa179a056c01f00ca064c13c401f80ca2d84056801f079a03045c482788183000c03280ad16c2007c1e6804305a6067c0b38be900ce060c0628425084e1654057c261045612ba056cb61018201941d383c680cb010c0cf8427084a0d9c05280030a3a2d84034835d00ca2fe40568ba9074e0602032c043033e109c2128367014a0d742e783a7018a01941e2807d97120b1a032c5cf074e02945c4813a8087010c0d08279033e106c02181a100262fdc13580648087067c20d804304460d741e28bed077e1404057400380fa067c20d822308e62d8400181a106ba2fb40828043077e02be062811d05a101f603e808500fa0044009803b007a000c0cf841b0b922f8c05783bf027502be22581c70aad01f60cf8003084e01f405741a180160f3a057c40b07fa002a001c2790006155c0cf841b002602141e28bf70895021611a81a08007141c0cf8425084e06cc057808506ba2f0c1328002810b141c04281b3833e147428f8279034300f401f8220833f07a40bf419d8a5609b41e7406980d22d020cdc117072a0b04328419980160f22013c2a1059e0b6c0134185878206120c9c03d1739064628283a2805300a43b3418f970a0ddc306402980521c5a0c4c5050012149a014c0290fe219543f9848d0502105427140298fca13dc0f98117072e17dc371400782f2001c005835b06be0fea003c00b005205e40c483bf06fe05fc08e855708ae073c033807d00da04ec19b80068313002c0bc835f06b60fec1df837f1752047412d826f006e01b41c88546830b0efc0054183891e0be20bec087008905e60148569001600a430383bf06fe05e40be8181823a04ea0bec10106de07a411b4179973e022a014c53b0052002c1ae8179035a05f43b88173043105f61c7811305fe0c8421a843f095a1b4a0bcc02900160d743bd88050dd613e41ce875882e70e5c1ce880480eb131410e4037850e01d401b40c5872e0312014c00b06ca0d9c1fd818906ce0e3460d83e708ea0dfc03e81b9005105c6237846b0f59058604185830b7218fc24d81d882bb12443a58173052a16f418a82c88057045c27281f30a5e00ac3068447175d)) (q (ReplayFast.packedGroup 6 0x14dc30f8b4717020c0a04dcbb5000902660c28004811b02342d285e1033502360de816081170bac5c64089828e052c4bb4087800a266a041c111027d01fe1ae8198807b00f40bf407b855609cc1cd8b5c80ef02a40a98155029a25aa03ac98b02a22832039cae702a226ba030c5690a99017e0f4826e8007000c1bf405d80c60f2a027c16702d209ac027817e80b311d45bb83a680af298424d8a7e8003110c00040498116123c0244051846a07a423a8b7500a2015c0208261023e03f428380bd02d60624055807b0045015e0f4823504de014423a819f00ae007c0018b7706fe0e9c1e54057823a11d45b0837d00ae01740b2850700b2015423f837301b60dd455f87c70c21017608e83a307162a241b9846680af002403883a308f501460f4842702fd012e0258ae1075a2b72025c3b707622b92023c0050b0900de1c28072806b01442d34031887a0ce2013c24b04aa00c2011c4bd00e9008608981110ef9003e0078464803b00141574019800a22c443480190262232200cc46510d2006400e814b1235007623284c708ae113c25f801d029223d200ec3c304c6099429384a10ad1006629e8466801f14ec070400580ce001400d800501b20014067800f000a22c400e80b9016e012c011801914f20f3c236804701a207fc5d64019801e012c53f8a4b00462a141dc8005126e026458c8a0d0032154c044401985c60bc453d8329004d003e007825d003200d402e846d0046001458c845305e20e9200cc035004201740118175000a2c6400c80d100be015c03083290a5200da030c6430226200a02ec0210097001458c847a808f06442364037955e049c4a9403580420f3c011cbed00090086002801b814e2ffc023400f800a003c4a781270ab62aa2007c00f0272001200cc931024e287200bc2bb0945003e002800f002e05141348a2a802f029c4098535044e040c00b80cb04360514089811109521df41e185171475005e089811104ae1cc2007cb19000b065c053800504c20cb40a2800f01fa005c1018bff01bd005e0cb8005014e09ac6158269128e09841968145001e03f40b583a9034a005c1f1851701f208bc2cc859d0b6216ac30585f5037e0b8c19185ca802f065c00280a704c20cb40a2800f01fa05ac1e1814d0955003e4e281291261001601b89cb126e00540cb80a704d609a41308c2b128e0cb4007800515160aec15c83e312a2012c3058317059e0082002c197014e24dc4e58015006e09ac6158269128e0984196800f053a01840028a0d01e2026c01184970a2a165c59b81d10072296400b8018801f03c40d2809b001e00d4529821f0b2616642bf8589030e078c52c8497003500d60d581b514b22a2c0e884970a2a165a002c19704c20cb401a800502a612aa002c9cb032e24dc134894701e209ac615809b00ba005401183c30c1600141f1405d806e0d4c0cb4037939624dc00a819701ce03f40848a0d128e00d4058803701ae158c02e826b00fe30aa02ec19702160f8c1558a7e806f065c08583e301fa283402f8323064e0ca454485310031006e2518a8a802b031c03b819704c2095c1964005834a028428b859a800300041be8a728003006c02e84cb0166023400083f1153d000602e801b099600dc059808d1276027400082810a1e020c05a80050bae285c0d1808b010e0bc400a8aa3020e06bc22f409d813a2a9205aca1701d624ec01181a309962fb422f80c3018a026c05a40c5800200d41398323065203440678aa300be007414b40c3834a02d60e18a96811b04bc093892e800b285c0028a908107006c02e85530995017600d828100ba2c645f480fd02d6029c04680c306fa2b9a02ec50f0892029c409816b162e304c07381c500ba00d405a8929128a253401282ab04d625040d280a30106164205ac035004604a404e89eb13c609ac15589d9166e0694041c0d504e501764e18129125d006e088801b00ce161c1b6803b01fa02d406280830745006e03380c500da068c04180ff01c6039402e801b038e072c077818d00621c1c16f83fe818b02cc1ab81a28187052c4b28129124500de05980371026029c05ac4af015302a40a5814712e502a64c18151140d024e0d282728107020c0d1833b08b6023404980a9026604f44af898b00520e0418b82d5130902a60d1833b08b612ec014831705d20e0416a8a4502922652049c083011a068c19d845b09d2024c25d802907020c5c16a8aa08127024c092813112c9024e04184e9011a068c19d845b139200a41c0831705aa29b2046c083010b0df40cb408385020024134826b08920d0c19580ab06fa0cb4615858500320f8c305894705ca07540a482e7034a03e4108893680ff0694106407d872e17fa018c6d70a721b5436b80850d8e024c369801f0006010436480630d860c34018836900fa020c07b86ce80631b1c04986d3003e1b24186839d0dae0104362876901521adc11a803108020a241fa83990492023403f826e81530cbc1a8808c812714ec36b408d803e010403e40858dae14f4366407d80c60f3a010c0210a761ea2010c7a9010a1d5403e87a5003e1e7c01087a304a60e74165861f160a090c36c407d81861ea2010c7a500fa00843d340858a721e9a041c04102fe0f3c03fc1ef03da004203ec415091a138a018c415046a00c2022c0450fda024c3f6856508ea) (ReplayFast.packedGroup 6 0x640288701017e1aca006c069001a00a41cf8710805304441408029019204b40af81411772168c5aa858f0c320a3c234822700a2096c02f400d8222008c39180b10a7600645aa800d00c218640178171008501a63ba80238a7a09dc1cb853b0a72044c25b870700a21ccc2218023031d019603f808c808f124c023400d83d20032031cb7f001901861b4800c80bf017c006403d807a0032001c0030019016661b800c80930124006405180a2003202ac0590019003e249800e808b124c0434007800e003201bc237001900d65bb800c805f2ea4006402d88ea0032015c4730019005e250800c802b05fc006c017001a09dc00a876a80470e5c21a843908e1005e0228015802a00b4011823b005613e400b802b004608ec27c830d005e05cc00684e500fa07c427f881b0ada174411c8035102d008e015800d006e1dec0118253163d00de006802b061a00bc0b984e50ad22e3c054843908d61c242b5878d06a20182015c02f001a20143b8802b0e3d00d61e8846b086d00be01a830f072e00dc286802f0026044c03585e516aa018c0648055023a2732031c0350bba1c2201ac02d005e1c943bd80c9006900ae08b802b03e610ec21c82450b52309a030c4ed0c1d00de017823b006e095c009808f0ef601fc0af80830e4900de187800d0476139434c80e10e7900d6006835d002606640af80e1025900be407830f101e02a43c2402d8ad2003200ac53d001b00b40068014805b0034414881f04a600da006c00d0de61cbc270881f005a0d443ff830f01920c745c38060805b018c00686f300d2207c0098199022609a408e8134801b01a440f872f001a20c41e984f7005a0b2c31087ff005e1e62006c02d006a018c00687db00c60d74034881f00260664089815f04d201940698418806b018c009806300de0d74397850500d2207c0cc816902ce04841348055006a18142958113036a1332037c7510de501a61cb881e80c71bec2448809073a13e412c85370c3e2d1c3ff830d00c301ac40f404f80c60202023c00904d20db42c3860903110106020825304b20d8c00a80510885010612c836304a6095c12c801500a21e3a01cc03902d603f41be800500dd00e613080a701560df401c8b1900dd00e61be804709560554196401d897e06241d14015802a150c29e8798803314e43b740158a061e22008c015002200242d940178e361c9439782dd0e1100565f58011802a00440208039078a006400e83c304d2143c0b98af515b227f405180f104c22b9c1f08203026d005613583c500320f0c5668011007205ca008c1690082004428783c50032005400e83c304d609a40858577002e18dc28e81b5013e013c5668a27028e0474530404f893628e455e8ac515ae07f4075820902de05ea020c3c504d209ac00c803902160dbc15d8577023a03845308a69064a2a2a01cc01904d6042c020823706dd006600c83c3078a00e408e8005018201ba01cc35d011a0f141e1803900c201e40d6833f04c201ca00cc3c5023a0d741e1804f09de001400a806f066e01a400c80ed00ea2a22043c087082101ce0398a30810f150c2ba407580ea262c0a689ae80eb05540a58a7280df0b1c044807480af015c525899b02962ae202bc645047d008e3bd81f30e49008611a83b50c1e016c10d8023036216d200ec01d02d223da00ec0fb00de0ac4130801c802f042c00b401988ca14e40104015823a0062009c3a1002a004c0c2809b023a0aba00ac26100260e840c28014807315c4002401f800a0a0a00ac09b023a0a0a009cb1906860cec0c283230752007c08780050c76004c4d989671372009409280f30546021c4da826b134209a40518093134d004e00f8013002a0d0c19d81850646043c002863b07520f3c135803915de27cc5768ac9004a03cc1728097093609a41308ad515b606940f0403985ce02d4579401f86860cec0c2801f14f62bbc4f983ed01760094079840d06622f8413482030c7626cc56a8aed04d6025c28b82e5166e2b2200fc33b0742061401c801f00ae0f3c53f8af313ea0fb405682a3004a03cc135895504062b2c134809115ae145c59b4057830a0f3c53f85711369007e009801506760e840c282e7079e09ac00f8057093615c44d0401f830a0cec1e78013002a007c29c815f09e2056c377401f8026022c40f801f1041022e0c2833b079e057c00980d30706022c0ab856f0a9215a40278b831031022e0698383003e01140ab87250ade0324279401587421f3429d85390f92007c3e5401386860cec1d08185075200545f883ed016603f4055826b0116044c542898b14f6272c53f8a6100ae009407982f5032a069c0098a8a816b27d456582a3012a0094079826915ae024e28b8092811702cc135801507da0e845f883430676061419183a902262a144c58a7b14fe015c53c82a3012e0b9c04540b386760682032c2c100ca15bc2b98b470c4e0dec258861c802b0cec0d08269023a0d0c19d81850226251c13580050c1618ec1f18c2b126e272c25a82e50a2e069400a8590816307cc1298240811709c404540a987d201aa04ec39f072e1f32046c53f04fa14ec04687dd013a1e6c1298111104202a400686fd0642202a054c53f0a7620cc27b879b08fa2cc2046c53f0a7620843cd8253011a1bf204ec53f092614ec3a9825709f611f44108113072e))) (q (q (ReplayFast.packedGroup 4 0x5344d5400381f2069403b8b1901460eac0138111029a00344b2862f0006145c012865900f5009e05180f91306145c24d8027026d008e019814b02aa299c52e8a710096272416b81a5012a145c07c8025093601ea010c01b000a09a40af802114d62634019826b002202bc5318a87029e07540d28095141e077c58c858b139a00940508a808043006c002826904c209ac008804d163203f40108149124e26a44d189bb136e02ac28b849b007a04aa010c9b1081e2b4c5638ae513de0b5c0198313034a025401282ac8037006c1358021089e115c00b40218036029c016804880370014007801b04d600fa00dc261001e09ac00d80670a6a30c424d8a6e803b0044002801d02d200e200ec005003a059c01c401d800a0f1c0b54005800a0f0c0c2801304c209ac0b48167003a008c0d48be90aee00a40298507004100a6002808d0039008e04c8004803b09ac0098054800b09ac002802d006a008a002c26106da161c135800517ce06a42ad80fd00760104188400584d20044236805b0bd200741b6858704d60e8c282804703fe12445a5829506920df459a80fd000a00ec1ed82f680470e9400983a6801b00343c4401980a2096a006c00d004600a43ba846704a602c429d8b5500321864313879105961eac406802b00c500a63838111008a) (ReplayFast.packedGroup 3 0xc0048005038e019c000813b04de002c5f6846300e20232004c0030002001403380568003001403381c70002004c02a8001030a00140e380030abe2c642b04001800a000c0008b1908da071c03381a30ac20062000c46d000600341d180510002002412d8030801b00140e3800306fa157a002c003001a065c0028003001a065c168837d0706065c008806500ba0202008c059000e0272002c185000900360018b19003e000c5f6800b06f9001600180848003014400c80008007008400d801d000a09a4130826b002201dc58c8023001a00940138003130205344d24027933e05344bf4025935a05344c4400d930e)) (q (ReplayFast.packedGroup 2 0x540dd823d014a04ec107806c801b003c004800300162fb40068462801f099c003400d800e0024001800b0a420232003c0030002001400481c7039a001c22b8017001e019402788b4800f000c0048005038e09bc0e5800b17da0004033813b001a001c008825b08ca085c531898d099a296c0e986b4801b) (ReplayFast.packedGroup 0 0x8e800106fa0022000c001000a000c004800700160434007800d006e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16262 : (runProg 6 (evenMask 217) (s16262,get4 s16262 0) p16262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h63 h64 h78 h79 h86 h87 h94 h96 h104 h106 h109 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u86 Z1528 86) 94) 96)
  have u90 := (R u96 (R u94 (R u86 Z1537 86) 94) 96)
  have u126 := (R u96 (R u94 (R u86 Z1541 86) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s16262 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5786 u106 106) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1313 u30 30),Z7173,(R Z1313 u30 30),(R Z1313 u30 30)⟩,Z2663,Z3837⟩,⟨⟨Z281,Z6150,Z281,Z281⟩,⟨(R Z1762 u106 106),(R Z7385 u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u63 (R u53 Z2817 53) 63),(R Z4592 u109 109)⟩,⟨⟨(R u68 Z581 68),Z6622,(R u68 Z581 68),(R u68 Z581 68)⟩,Z2052,(R u57 Z3015 57),(R Z5320 u90 90)⟩,⟨⟨(R Z914 u90 90),Z6921,(R Z914 u90 90),(R Z914 u90 90)⟩,(R (R (R Z2400 u78 78) u106 106) u126 126),Z3538,(R Z5566 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5835 u109 109) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1391,Z7200,Z1391,Z1391⟩,Z2706,Z3883⟩,⟨⟨(R u4 Z352 4),Z6238,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u4 Z1825 4),Z7453,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R (R Z2909 u104 104) u128 128),Z4679⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),Z6715,(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,(R Z2162 u46 46),Z3098,(R (R Z5388 u90 90) u126 126)⟩,⟨⟨(R u4 Z984 4),(R Z6978 u46 46),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2432,Z3591,(R Z5665 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5978,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7296,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u53 Z2729 53),Z4356⟩,⟨⟨(R u65 Z430 65),Z6322,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u53 Z1885 53),(R Z7582 u104 104),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2932 121),(R (R Z5220 u87 87) u126 126)⟩,⟨⟨(R u15 Z715 15),Z6820,(R u15 Z715 15),(R u15 Z715 15)⟩,Z2225,(R u64 (R u63 Z3270 63) 64),(R Z5479 u126 126)⟩,⟨⟨(R u94 (R u86 Z1110 86) 94),Z7038,(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,Z2484,Z3696,Z5720⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6070,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z7339 u46 46),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,(R u117 Z2749 117),Z4472⟩,⟨⟨(R Z541 u79 79),Z6450,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1976 u104 104),(R Z7784 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u57 Z2950 57),(R (R (R Z5269 u87 87) u106 106) u109 109)⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z6886,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,Z2276,Z3422,(R Z5538 u93 93)⟩,⟨⟨(R Z1207 u32 32),Z7116,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2581,Z3738,(R Z5757 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5812 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1349,(R Z7182 u104 104),Z1349,Z1349⟩,Z2668,Z3866⟩,⟨⟨(R Z329 u79 79),Z6170,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1782,(R Z7392 u46 46),Z1782,Z1782⟩,(R u63 (R u53 Z2821 53) 63),(R Z4632 u109 109)⟩,⟨⟨(R u68 Z589 68),Z6642,(R u68 Z589 68),(R u68 Z589 68)⟩,Z2056,(R u121 Z3039 121),(R (R Z5336 u90 90) u93 93)⟩,⟨⟨Z941,Z6927,Z941,Z941⟩,(R u63 Z2409 63),Z3548,(R (R Z5570 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5848 u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1398,(R Z7242 u104 104),Z1398,Z1398⟩,Z2713,(R Z4220 u87 87)⟩,⟨⟨(R u68 Z366 68),Z6266,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u4 Z1834 4),(R Z7457 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2916 57),(R Z4704 u126 126)⟩,⟨⟨(R u14 Z657 14),Z6739,(R u14 Z657 14),(R u14 Z657 14)⟩,Z2198,Z3102,(R Z5399 u90 90)⟩,⟨⟨(R u4 Z990 4),Z6989,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2454,Z3596,(R (R Z5670 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z6002,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1553,Z7302,Z1553,Z1553⟩,(R (R u53 Z2736 53) u61 61),(R Z4388 u93 93)⟩,⟨⟨(R u14 Z459 14),(R Z6336 u46 46),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u117 Z1909 117),(R Z7669 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2936 121),(R (R Z5226 u87 87) u93 93)⟩,⟨⟨(R u15 Z719 15),Z6848,(R u15 Z719 15),(R u15 Z719 15)⟩,Z2238,Z3331,Z5495⟩,⟨⟨(R u86 Z1118 86),Z7059,(R u86 Z1118 86),(R u86 Z1118 86)⟩,(R Z2502 u104 104),Z3713,(R Z5728 u109 109)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z6088 u46 46),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z7349 u46 46),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,(R u53 Z2755 53),Z4498⟩,⟨⟨(R u4 Z548 4),Z6502,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1986,(R (R Z7804 u46 46) u104 104),Z1986,Z1986⟩,(R u57 Z2954 57),(R (R Z5287 u87 87) u109 109)⟩,⟨⟨(R u96 Z804 96),Z6898,(R u96 Z804 96),(R u96 Z804 96)⟩,(R Z2289 u106 106),Z3452,(R (R Z5546 u93 93) u106 106)⟩,⟨⟨(R u96 (R u86 Z1223 86) 96),(R Z7139 u104 104),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,Z2607,Z3763,(R (R Z5764 u106 106) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5820 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1375,Z7186,Z1375,Z1375⟩,Z2693,Z3875⟩,⟨⟨(R u4 Z335 4),Z6202,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1797,Z7402,Z1797,Z1797⟩,(R u117 Z2844 117),(R (R Z4642 u109 109) u126 126)⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z6666 u104 104),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,(R u57 Z2095 57),Z3062,(R Z5366 u90 90)⟩,⟨⟨Z967,Z6935,Z967,Z967⟩,(R u15 Z2414 15),Z3578,(R Z5577 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5864 u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1420 u32 32),(R Z7261 u46 46),(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2717,(R (R Z4248 u87 87) u126 126)⟩,⟨⟨(R u1 Z389 1),(R Z6280 u46 46),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u68 Z1848 68),Z7471,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2921 57),(R Z4724 u126 126)⟩,⟨⟨(R u15 Z707 15),(R Z6760 u46 46),(R u15 Z707 15),(R u15 Z707 15)⟩,Z2215,(R u64 (R u63 Z3216 63) 64),(R (R Z5423 u93 93) u109 109)⟩,⟨⟨(R u68 Z1006 68),Z7006,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u64 Z2462 64),Z3645,(R Z5691 u126 126)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z6018,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u63 Z1568 63),Z7309,(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u117 Z2740 117),(R Z4402 u93 93)⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z6358,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R Z1945 u46 46),(R Z7699 u104 104),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2940 121),(R (R Z5230 u87 87) u93 93)⟩,⟨⟨(R u15 Z723 15),(R Z6859 u46 46),(R u15 Z723 15),(R u15 Z723 15)⟩,Z2242,Z3353,(R Z5504 u126 126)⟩,⟨⟨Z1134,(R Z7078 u46 46),Z1134,Z1134⟩,(R u57 (R u53 Z2512 53) 57),Z3722,(R Z5736 u126 126)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6106,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u1 Z1663 1),Z7365,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2780 117),Z4544⟩,⟨⟨(R u4 Z560 4),Z6570,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z2021,(R Z7827 u46 46),Z2021,Z2021⟩,(R u63 (R u57 Z3000 57) 63),(R Z5292 u87 87)⟩,⟨⟨(R u65 Z840 65),Z6906,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2294 u106 106),Z3465,(R Z5555 u93 93)⟩,⟨⟨(R u57 Z1239 57),(R Z7148 u46 46),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2613,Z3789,(R Z5769 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5825 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1386,(R Z7196 u104 104),Z1386,Z1386⟩,Z2701,Z3879⟩,⟨⟨(R u4 Z345 4),(R Z6218 u46 46),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1814,(R Z7428 u104 104),Z1814,Z1814⟩,Z2878,Z4652⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z6690 u46 46),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,(R Z2157 u46 46),Z3072,(R (R Z5376 u90 90) u106 106)⟩,⟨⟨(R u4 Z976 4),Z6941,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u63 Z2418 63),Z3585,(R (R Z5582 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5962,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 Z1438 96),(R (R Z7279 u46 46) u104 104),(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R u53 Z2724 53),(R (R Z4308 u90 90) u126 126)⟩,⟨⟨(R u65 Z422 65),Z6302,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u68 Z1860 68),(R Z7483 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2928 57),(R (R Z5212 u87 87) u106 106)⟩,⟨⟨(R u15 Z711 15),Z6776,(R u15 Z711 15),(R u15 Z711 15)⟩,Z2220,(R u64 (R u63 Z3265 63) 64),Z5460⟩,⟨⟨(R u68 Z1015 68),(R Z7027 u46 46),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2472,Z3684,(R (R Z5715 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6038,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7328 u46 46),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u117 Z2744 117),(R Z4411 u93 93)⟩,⟨⟨Z523,Z6402,Z523,Z523⟩,⟨(R Z1971 u104 104),(R Z7727 u46 46),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 Z2945 121),(R (R Z5248 u87 87) u106 106)⟩,⟨⟨(R u15 Z728 15),(R Z6878 u46 46),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2267,Z3375,(R Z5527 u93 93)⟩,⟨⟨Z1153,Z7109,Z1153,Z1153⟩,(R u121 (R u117 Z2550 117) 121),Z3732,(R Z5745 u126 126)⟩⟩,⟨⟨⟨(R Z251 u22 22),Z6134,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u65 Z1698 65),(R Z7373 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 (R u86 Z2786 86) 117),(R Z4572 u106 106)⟩,⟨⟨(R u4 Z566 4),(R Z6606 u104 104),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z2027 u104 104),(R Z7843 u46 46),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 (R u57 Z3011 57) 63),(R (R Z5305 u87 87) u126 126)⟩,⟨⟨Z864,Z6914,Z864,Z864⟩,(R (R Z2320 u46 46) u61 61),Z3491,(R (R Z5561 u93 93) u109 109)⟩,⟨⟨(R u121 Z1277 121),(R Z7163 u46 46),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2645,Z3823,(R (R Z5777 u106 106) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5789 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1341,Z7176,Z1341,Z1341⟩,Z2665,Z3840⟩,⟨⟨(R u15 Z301 15),(R Z6154 u46 46),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1763 u106 106),(R Z7386 u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u53 Z2818 53),Z4609⟩,⟨⟨(R u68 Z583 68),(R Z6630 u104 104),(R u68 Z583 68),(R u68 Z583 68)⟩,Z2053,(R u121 Z3027 121),(R Z5323 u90 90)⟩,⟨⟨Z917,Z6923,Z917,Z917⟩,Z2401,Z3540,(R Z5567 u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5839,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1392,(R Z7221 u104 104),Z1392,Z1392⟩,Z2707,Z3884⟩,⟨⟨(R u4 Z353 4),Z6242,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u4 Z1827 4),Z7454,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R (R Z2910 u104 104) u128 128),(R Z4686 u126 126)⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z6722,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,Z2189,(R Z3099 u128 128),(R (R Z5390 u90 90) u109 109)⟩,⟨⟨(R u4 Z986 4),Z6979,(R u4 Z986 4),(R u4 Z986 4)⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),Z3593,(R Z5667 u106 106)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z5986,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R (R Z1471 u30 30) u61 61),Z7298,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u53 Z2731 53),(R Z4376 u93 93)⟩,⟨⟨(R u65 Z431 65),(R Z6326 u104 104),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u117 Z1900 117),(R Z7599 u104 104),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2933 121),(R (R Z5223 u87 87) u93 93)⟩,⟨⟨(R u15 Z716 15),(R Z6825 u46 46),(R u15 Z716 15),(R u15 Z716 15)⟩,Z2233,(R u64 (R u63 Z3272 63) 64),(R Z5484 u109 109)⟩,⟨⟨(R u94 (R u86 Z1113 86) 94),Z7044,(R u94 (R u86 Z1113 86) 94),(R u94 (R u86 Z1113 86) 94)⟩,Z2487,Z3707,Z5721⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z6078 u104 104),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1638 96),Z7340,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u117 Z2751 117),(R Z4484 u109 109)⟩,⟨⟨(R Z544 u79 79),Z6462,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1977,(R Z7787 u46 46),Z1977,Z1977⟩,(R u57 Z2951 57),(R (R Z5270 u87 87) u106 106)⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z6888,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,Z2278,Z3427,(R (R Z5540 u93 93) u126 126)⟩,⟨⟨(R (R Z1208 u22 22) u32 32),Z7119,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,Z2598,Z3739,(R (R Z5759 u106 106) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5814 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1358,Z7183,Z1358,Z1358⟩,Z2670,Z3868⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z6174,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1787,(R Z7393 u46 46),Z1787,Z1787⟩,(R u53 Z2822 53),(R Z4637 u109 109)⟩,⟨⟨(R u68 Z590 68),(R Z6654 u104 104),(R u68 Z590 68),(R u68 Z590 68)⟩,Z2083,(R u121 Z3040 121),(R (R (R Z5338 u90 90) u93 93) u126 126)⟩,⟨⟨Z958,(R Z6928 u46 46),Z958,Z958⟩,(R u63 (R u15 Z2411 15) 63),Z3550,(R Z5572 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5855 u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1415 u32 32),(R Z7244 u46 46),(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2714,(R Z4238 u87 87)⟩,⟨⟨(R u68 Z371 68),(R Z6270 u104 104),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u4 Z1836 4),Z7458,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2917 57),(R Z4714 u126 126)⟩,⟨⟨(R u14 Z663 14),(R Z6744 u46 46),(R u14 Z663 14),(R u14 Z663 14)⟩,Z2207,(R Z3103 u128 128),(R (R Z5401 u90 90) u126 126)⟩,⟨⟨(R u68 Z999 68),(R Z7003 u104 104),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2459,Z3613,(R Z5680 u109 109)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z6006 u104 104),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u15 Z1565 15),(R Z7303 u46 46),(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u117 Z2737 117),(R (R Z4392 u93 93) u109 109)⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z6338,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u117 Z1913 117),(R (R Z7674 u46 46) u104 104),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2937 121),(R (R (R Z5227 u87 87) u93 93) u109 109)⟩,⟨⟨(R u15 Z720 15),(R Z6850 u104 104),(R u15 Z720 15),(R u15 Z720 15)⟩,Z2239,Z3337,Z5499⟩,⟨⟨(R u94 (R u86 Z1119 86) 94),(R Z7064 u46 46),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,(R (R Z2504 u104 104) u128 128),Z3716,(R Z5729 u109 109)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6090,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z7350,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,(R u53 Z2758 53),(R Z4506 u126 126)⟩,⟨⟨(R u4 Z554 4),Z6514,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1995,(R Z7812 u46 46),Z1995,Z1995⟩,(R u57 Z2956 57),(R (R Z5288 u87 87) u109 109)⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z6901,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,(R Z2290 u106 106),Z3456,(R (R Z5547 u93 93) u106 106)⟩,⟨⟨(R u86 Z1224 86),Z7140,(R u86 Z1224 86),(R u86 Z1224 86)⟩,Z2608,Z3778,(R (R Z5765 u106 106) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5821 u109 109) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1379,Z7190,Z1379,Z1379⟩,Z2694,Z3876⟩,⟨⟨(R u4 Z339 4),Z6206,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1803,Z7414,Z1803,Z1803⟩,Z2859,(R (R Z4643 u109 109) u126 126)⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R Z6674 u46 46),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,(R u121 Z2123 121),(R u64 Z3069 64),(R (R Z5371 u90 90) u126 126)⟩,⟨⟨(R Z968 u87 87),Z6937,(R Z968 u87 87),(R Z968 u87 87)⟩,(R u63 Z2415 63),Z3581,(R Z5578 u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5866 u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 Z1425 96),Z7262,(R u96 Z1425 96),(R u96 Z1425 96)⟩,Z2718,(R Z4288 u90 90)⟩,⟨⟨(R u65 Z415 65),Z6282,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u68 Z1853 68),(R (R Z7475 u46 46) u104 104),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2922 57),(R (R Z5201 u87 87) u90 90)⟩,⟨⟨(R u15 Z708 15),Z6767,(R u15 Z708 15),(R u15 Z708 15)⟩,Z2216,(R u64 (R u63 Z3218 63) 64),(R Z5424 u93 93)⟩,⟨⟨(R u68 Z1010 68),(R Z7018 u46 46),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2463,Z3675,(R Z5700 u126 126)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z6022,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7316 u46 46),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u117 Z2741 117),(R Z4404 u93 93)⟩,⟨⟨Z493,Z6370,Z493,Z493⟩,⟨Z1959,Z7702,Z1959,Z1959⟩,(R u121 Z2942 121),(R (R Z5231 u87 87) u93 93)⟩,⟨⟨(R u15 Z724 15),(R Z6865 u46 46),(R u15 Z724 15),(R u15 Z724 15)⟩,Z2243,Z3355,(R Z5506 u126 126)⟩,⟨⟨Z1135,Z7079,Z1135,Z1135⟩,(R u57 (R u53 Z2518 53) 57),Z3725,Z5739⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6110,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u65 Z1689 65),(R Z7366 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2782 117),(R Z4548 u126 126)⟩,⟨⟨(R u4 Z561 4),Z6582,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z2024 u104 104),(R (R Z7833 u46 46) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u57 Z3001 57),(R Z5295 u87 87)⟩,⟨⟨(R u65 Z845 65),Z6908,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z2316 u46 46) u61 61),Z3467,(R (R Z5557 u93 93) u126 126)⟩,⟨⟨(R u57 Z1242 57),(R Z7154 u46 46),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2623,Z3801,(R Z5770 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5828 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1388,Z7197,Z1388,Z1388⟩,Z2703,Z3880⟩,⟨⟨(R u4 Z346 4),Z6222,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1815,(R Z7430 u46 46),Z1815,Z1815⟩,(R u64 Z2879 64),Z4660⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z6692 u46 46),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,(R Z2158 u46 46),Z3086,(R (R Z5378 u90 90) u106 106)⟩,⟨⟨(R u4 Z978 4),(R Z6942 u46 46),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u15 Z2419 15),Z3586,(R (R Z5584 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5966,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1439 96),(R Z7283 u46 46),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R u53 Z2725 53),(R Z4316 u93 93)⟩,⟨⟨(R u65 Z424 65),Z6314,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u68 Z1864 68),(R Z7484 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R u57 Z2929 57) u61 61),(R Z5215 u87 87)⟩,⟨⟨(R u15 Z712 15),Z6784,(R u15 Z712 15),(R u15 Z712 15)⟩,Z2222,(R u64 (R u63 Z3266 63) 64),(R Z5462 u126 126)⟩,⟨⟨(R u68 Z1016 68),Z7028,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u64 Z2473 64),Z3691,(R Z5717 u109 109)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6042,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),Z7329,(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,(R u117 Z2745 117),(R Z4412 u93 93)⟩,⟨⟨Z529,Z6418,Z529,Z529⟩,⟨(R Z1972 u104 104),(R Z7778 u46 46),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2946,(R Z5251 u87 87)⟩,⟨⟨(R u15 Z729 15),(R Z6879 u46 46),(R u15 Z729 15),(R u15 Z729 15)⟩,Z2273,Z3380,(R (R Z5530 u93 93) u126 126)⟩,⟨⟨Z1155,Z7110,Z1155,Z1155⟩,(R u121 (R u117 Z2551 117) 121),Z3733,(R Z5748 u126 126)⟩⟩,⟨⟨⟨(R u86 Z264 86),Z6138,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1712,(R Z7379 u46 46),Z1712,Z1712⟩,(R u117 (R u86 Z2789 86) 117),(R Z4574 u106 106)⟩,⟨⟨(R u68 Z574 68),Z6610,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z2028 u104 104),(R Z7849 u46 46),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 (R u57 Z3012 57) 63),(R (R Z5308 u87 87) u126 126)⟩,⟨⟨(R Z885 u22 22),Z6917,(R Z885 u22 22),(R Z885 u22 22)⟩,(R Z2321 u61 61),Z3493,(R (R Z5562 u93 93) u109 109)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),Z7164,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2649,Z3830,(R (R Z5781 u106 106) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5792 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1346,Z7177,Z1346,Z1346⟩,Z2666,Z3854⟩,⟨⟨Z304,Z6158,Z304,Z304⟩,⟨(R Z1764 u106 106),(R Z7388 u46 46),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2819 53),Z4612⟩,⟨⟨(R u68 Z586 68),Z6634,(R u68 Z586 68),(R u68 Z586 68)⟩,Z2054,(R u121 Z3028 121),(R (R (R Z5332 u90 90) u93 93) u109 109)⟩,⟨⟨Z935,Z6924,Z935,Z935⟩,(R u63 Z2404 63),Z3542,(R Z5568 u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5841 u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1393,Z7229,Z1393,Z1393⟩,Z2709,Z3885⟩,⟨⟨(R u68 Z361 68),Z6246,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u4 Z1831 4),(R Z7455 u104 104),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R (R Z2911 u104 104) u128 128),Z4700⟩,⟨⟨(R u14 Z653 14),(R Z6727 u46 46),(R u14 Z653 14),(R u14 Z653 14)⟩,Z2194,(R Z3100 u128 128),(R (R Z5393 u90 90) u109 109)⟩,⟨⟨(R u4 Z987 4),Z6983,(R u4 Z987 4),(R u4 Z987 4)⟩,(R (R (R Z2451 u79 79) u109 109) u127 127),Z3594,(R Z5668 u106 106)⟩⟩,⟨⟨⟨(R u4 Z151 4),Z5994,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7299,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u53 Z2732 53),(R Z4380 u93 93)⟩,⟨⟨Z436,Z6330,Z436,Z436⟩,⟨(R u117 Z1903 117),(R (R Z7619 u46 46) u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2934 121),(R (R Z5224 u87 87) u93 93)⟩,⟨⟨(R u15 Z717 15),Z6830,(R u15 Z717 15),(R u15 Z717 15)⟩,Z2236,(R u64 Z3275 64),Z5490⟩,⟨⟨(R u86 Z1114 86),(R Z7049 u46 46),(R u86 Z1114 86),(R u86 Z1114 86)⟩,Z2493,Z3710,(R Z5723 u126 126)⟩⟩,⟨⟨⟨Z175,Z6082,Z175,Z175⟩,⟨(R u96 Z1640 96),Z7341,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u117 Z2752 117),Z4488⟩,⟨⟨(R Z545 u79 79),(R Z6470 u104 104),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1982,Z7788,Z1982,Z1982⟩,(R u57 Z2952 57),(R (R (R Z5275 u87 87) u106 106) u126 126)⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z6892,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,Z2285,Z3428,(R (R (R Z5543 u93 93) u106 106) u109 109)⟩,⟨⟨(R u96 (R u86 Z1219 86) 96),(R Z7124 u46 46),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,Z2600,Z3741,(R (R Z5761 u106 106) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5818 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1363,(R Z7184 u46 46),Z1363,Z1363⟩,Z2671,Z3873⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z6178,(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1789,Z7399,Z1789,Z1789⟩,(R u117 Z2833 117),(R Z4639 u109 109)⟩,⟨⟨(R u68 Z592 68),(R (R Z6658 u46 46) u104 104),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u57 Z2086 57),(R u121 Z3041 121),(R Z5356 u90 90)⟩,⟨⟨(R Z964 u87 87),Z6929,(R Z964 u87 87),(R Z964 u87 87)⟩,Z2412,Z3563,(R Z5573 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5858 u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1418,(R Z7259 u104 104),Z1418,Z1418⟩,Z2715,(R Z4244 u87 87)⟩,⟨⟨(R u68 Z372 68),Z6274,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u4 Z1837 4),Z7459,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2918 57),(R Z4716 u126 126)⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z6745,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,Z2210,(R Z3104 u128 128),(R (R Z5406 u90 90) u126 126)⟩,⟨⟨(R u68 Z1002 68),Z7004,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u64 Z2460 64),Z3620,(R Z5681 u109 109)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6010,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u63 Z1566 63),Z7304,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u117 Z2738 117),(R Z4396 u93 93)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z6342,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1924,(R Z7682 u46 46),Z1924,Z1924⟩,(R u121 Z2938 121),(R (R Z5228 u87 87) u93 93)⟩,⟨⟨(R u15 Z721 15),Z6851,(R u15 Z721 15),(R u15 Z721 15)⟩,Z2240,Z3341,(R Z5501 u126 126)⟩,⟨⟨(R u94 (R u86 Z1122 86) 94),Z7065,(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,(R (R Z2505 u104 104) u128 128),Z3718,(R (R Z5730 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6094,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1649 96),Z7362,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u53 Z2759 53),Z4520⟩,⟨⟨(R u4 Z555 4),Z6522,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z2001,(R (R Z7819 u46 46) u104 104),Z2001,Z2001⟩,(R u121 Z2974 121),(R (R Z5289 u87 87) u109 109)⟩,⟨⟨Z811,Z6902,Z811,Z811⟩,(R Z2291 u106 106),Z3458,(R (R (R Z5549 u93 93) u106 106) u126 126)⟩,⟨⟨(R u96 Z1226 96),(R Z7141 u46 46),(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2609,Z3780,(R (R (R Z5766 u106 106) u109 109) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5823 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1381,Z7191,Z1381,Z1381⟩,Z2697,Z3877⟩,⟨⟨(R u4 Z340 4),(R Z6210 u104 104),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1808,Z7423,Z1808,Z1808⟩,(R u64 Z2876 64),(R (R Z4644 u109 109) u126 126)⟩,⟨⟨(R u14 Z609 14),Z6678,(R u14 Z609 14),(R u14 Z609 14)⟩,(R u121 Z2125 121),(R u64 Z3070 64),(R (R (R Z5374 u90 90) u106 106) u109 109)⟩,⟨⟨Z970,Z6938,Z970,Z970⟩,(R u15 Z2416 15),Z3582,(R (R Z5579 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5869 u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 Z1427 96),Z7263,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u53 Z2721 53),(R Z4298 u90 90)⟩,⟨⟨(R u65 Z418 65),Z6284,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u68 Z1854 68),(R Z7477 u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2926 57),(R (R (R Z5206 u87 87) u90 90) u126 126)⟩,⟨⟨(R u15 Z709 15),Z6770,(R u15 Z709 15),(R u15 Z709 15)⟩,Z2217,(R u64 (R u63 Z3221 63) 64),(R Z5426 u93 93)⟩,⟨⟨(R u68 Z1012 68),(R (R Z7023 u46 46) u104 104),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u64 Z2464 64),Z3677,(R Z5710 u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z6030,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u15 Z1570 15),Z7317,(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R u117 Z2742 117),(R Z4406 u93 93)⟩,⟨⟨(R u15 Z512 15),(R Z6386 u46 46),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1968,(R Z7714 u46 46),Z1968,Z1968⟩,(R u121 Z2943 121),(R (R Z5232 u87 87) u93 93)⟩,⟨⟨(R u15 Z725 15),(R (R Z6870 u46 46) u104 104),(R u15 Z725 15),(R u15 Z725 15)⟩,Z2254,Z3357,(R (R Z5522 u93 93) u106 106)⟩,⟨⟨Z1137,Z7084,Z1137,Z1137⟩,(R u121 (R u117 Z2538 117) 121),Z3727,(R Z5741 u126 126)⟩⟩,⟨⟨⟨Z225,Z6118,Z225,Z225⟩,⟨(R u65 Z1692 65),Z7367,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 (R u86 Z2783 86) 117),(R (R Z4560 u106 106) u109 109)⟩,⟨⟨(R u4 Z563 4),(R Z6588 u46 46),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z2025 u104 104),(R (R Z7837 u46 46) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u57 Z3003 57),(R (R Z5296 u87 87) u126 126)⟩,⟨⟨(R u65 Z849 65),(R Z6911 u104 104),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2318 u46 46) u61 61),Z3488,(R (R Z5559 u93 93) u109 109)⟩,⟨⟨(R u57 Z1248 57),(R (R Z7159 u46 46) u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2634,Z3806,(R Z5771 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5832 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1389,(R Z7198 u46 46),Z1389,Z1389⟩,Z2704,Z3881⟩,⟨⟨(R u4 Z347 4),Z6226,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1818,Z7432,Z1818,Z1818⟩,(R (R Z2906 u104 104) u128 128),Z4676⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R Z6694 u46 46),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,(R Z2159 u46 46),Z3092,(R (R (R Z5380 u90 90) u106 106) u126 126)⟩,⟨⟨(R u4 Z980 4),Z6943,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u63 (R u15 Z2420 15) 63),Z3587,(R Z5661 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5970,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1444 u90 90),(R Z7287 u46 46),(R Z1444 u90 90),(R Z1444 u90 90)⟩,(R u53 Z2726 53),Z4324⟩,⟨⟨(R u65 Z427 65),Z6316,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u53 Z1874 53),(R (R Z7553 u46 46) u104 104),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2930 121),(R Z5218 u87 87)⟩,⟨⟨(R u15 Z713 15),(R Z6789 u46 46),(R u15 Z713 15),(R u15 Z713 15)⟩,Z2223,(R u64 (R u63 Z3267 63) 64),(R Z5469 u106 106)⟩,⟨⟨(R u53 Z1038 53),(R Z7031 u46 46),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u64 Z2474 64),Z3692,Z5718⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6050,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z7334,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,(R u117 Z2747 117),(R (R Z4414 u93 93) u126 126)⟩,⟨⟨Z535,Z6422,Z535,Z535⟩,⟨(R Z1973 u104 104),(R Z7782 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z2947 57),(R (R Z5256 u87 87) u126 126)⟩,⟨⟨(R u15 Z731 15),Z6884,(R u15 Z731 15),(R u15 Z731 15)⟩,Z2274,Z3382,(R (R Z5532 u93 93) u106 106)⟩,⟨⟨Z1182,(R Z7112 u104 104),Z1182,Z1182⟩,Z2560,Z3735,(R Z5750 u126 126)⟩⟩,⟨⟨⟨(R u86 Z270 86),Z6142,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1729,Z7380,Z1729,Z1729⟩,(R u63 (R u53 Z2808 53) 63),(R (R Z4582 u106 106) u126 126)⟩,⟨⟨(R u68 Z577 68),(R Z6614 u46 46),(R u68 Z577 68),(R u68 Z577 68)⟩,Z2032,(R u57 Z3013 57),(R (R Z5310 u87 87) u126 126)⟩,⟨⟨(R Z887 u22 22),Z6919,(R Z887 u22 22),(R Z887 u22 22)⟩,(R (R (R (R Z2397 u78 78) u106 106) u109 109) u126 126),Z3495,(R (R Z5563 u93 93) u109 109)⟩,⟨⟨Z1302,(R Z7167 u46 46),Z1302,Z1302⟩,Z2660,Z3833,(R Z5783 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5794 u109 109) u126 126),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1347,Z7179,Z1347,Z1347⟩,Z2667,Z3861⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z6162,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1765,Z7389,Z1765,Z1765⟩,(R u63 (R u53 Z2820 53) 63),(R Z4628 u109 109)⟩,⟨⟨(R u68 Z587 68),(R Z6638 u46 46),(R u68 Z587 68),(R u68 Z587 68)⟩,Z2055,(R u121 Z3029 121),(R (R Z5333 u90 90) u93 93)⟩,⟨⟨Z938,(R Z6926 u104 104),Z938,Z938⟩,(R u63 Z2407 63),Z3547,(R Z5569 u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5847,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1394,(R Z7234 u46 46),Z1394,Z1394⟩,Z2710,Z3886⟩,⟨⟨(R u68 Z365 68),Z6262,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u4 Z1833 4),Z7456,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2914 57),(R Z4702 u126 126)⟩,⟨⟨(R u14 Z654 14),Z6728,(R u14 Z654 14),(R u14 Z654 14)⟩,Z2196,(R Z3101 u128 128),(R (R (R Z5395 u90 90) u109 109) u126 126)⟩,⟨⟨(R u4 Z989 4),(R Z6988 u46 46),(R u4 Z989 4),(R u4 Z989 4)⟩,(R (R (R Z2453 u79 79) u109 109) u127 127),Z3595,(R Z5669 u106 106)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5998,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1473 u61 61),(R Z7301 u104 104),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u53 Z2735 53),(R (R Z4384 u93 93) u106 106)⟩,⟨⟨Z440,(R Z6334 u46 46),Z440,Z440⟩,⟨(R u117 Z1907 117),Z7657,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2935 121),(R (R (R Z5225 u87 87) u93 93) u106 106)⟩,⟨⟨(R u15 Z718 15),(R Z6835 u46 46),(R u15 Z718 15),(R u15 Z718 15)⟩,Z2237,Z3317,(R Z5492 u126 126)⟩,⟨⟨(R u94 (R u86 Z1116 86) 94),Z7053,(R u94 (R u86 Z1116 86) 94),(R u94 (R u86 Z1116 86) 94)⟩,(R (R Z2501 u104 104) u128 128),Z3712,(R Z5725 u109 109)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6086 u46 46),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z7344,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,Z2753,Z4496⟩,⟨⟨Z546,Z6486,Z546,Z546⟩,⟨Z1984,(R Z7791 u46 46),Z1984,Z1984⟩,(R u57 Z2953 57),(R (R Z5283 u87 87) u126 126)⟩,⟨⟨(R u96 Z803 96),(R Z6897 u46 46),(R u96 Z803 96),(R u96 Z803 96)⟩,Z2287,Z3451,(R (R Z5544 u93 93) u106 106)⟩,⟨⟨(R u96 (R u86 Z1222 86) 96),Z7137,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,Z2602,Z3756,(R (R Z5762 u106 106) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5819 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1373,Z7185,Z1373,Z1373⟩,Z2677,Z3874⟩,⟨⟨Z334,Z6182,Z334,Z334⟩,⟨Z1796,Z7400,Z1796,Z1796⟩,(R u117 Z2835 117),(R (R Z4641 u109 109) u126 126)⟩,⟨⟨Z599,(R Z6662 u104 104),Z599,Z599⟩,(R u57 Z2089 57),Z3052,(R (R Z5361 u90 90) u126 126)⟩,⟨⟨(R Z966 u87 87),Z6934,(R Z966 u87 87),(R Z966 u87 87)⟩,(R u63 Z2413 63),Z3566,(R (R Z5575 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5860 u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1419 u32 32),Z7260,(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2716,(R (R Z4246 u87 87) u126 126)⟩,⟨⟨(R u68 Z377 68),(R Z6278 u46 46),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u4 Z1838 4),(R Z7470 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2920 57),(R Z4722 u126 126)⟩,⟨⟨(R u15 Z706 15),Z6755,(R u15 Z706 15),(R u15 Z706 15)⟩,Z2212,(R (R (R Z3183 u30 30) u46 46) u61 61),(R (R Z5413 u90 90) u126 126)⟩,⟨⟨(R u68 Z1004 68),(R Z7005 u46 46),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2461,Z3642,Z5687⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z6014 u46 46),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u15 Z1567 15),Z7305,(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R u117 Z2739 117),(R Z4400 u93 93)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z6350,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1937,(R Z7683 u46 46),Z1937,Z1937⟩,(R u121 Z2939 121),(R (R Z5229 u87 87) u93 93)⟩,⟨⟨(R u15 Z722 15),(R Z6852 u46 46),(R u15 Z722 15),(R u15 Z722 15)⟩,Z2241,Z3351,Z5503⟩,⟨⟨(R u86 Z1125 86),Z7073,(R u86 Z1125 86),(R u86 Z1125 86)⟩,(R (R Z2506 u104 104) u128 128),Z3719,Z5732⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6102,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z7364 u104 104),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,(R u53 Z2761 53),(R Z4524 u109 109)⟩,⟨⟨(R u4 Z557 4),Z6526,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z2003,(R Z7823 u46 46),Z2003,Z2003⟩,(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R (R Z5290 u87 87) u109 109) u126 126)⟩,⟨⟨(R u1 Z814 1),Z6905,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2292 u106 106),Z3462,(R Z5554 u93 93)⟩,⟨⟨(R u96 Z1228 96),Z7142,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2611,Z3782,(R Z5768 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5824 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1384,Z7193,Z1384,Z1384⟩,Z2700,Z3878⟩,⟨⟨(R u4 Z341 4),Z6214,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1813,Z7425,Z1813,Z1813⟩,(R u64 Z2877 64),Z4650⟩,⟨⟨(R u15 Z615 15),Z6682,(R u15 Z615 15),(R u15 Z615 15)⟩,Z2151,(R u64 Z3071 64),(R (R Z5375 u90 90) u106 106)⟩,⟨⟨(R u4 Z973 4),(R Z6940 u104 104),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u63 (R u15 Z2417 15) 63),Z3583,(R Z5581 u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5958,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1429,(R Z7274 u46 46),Z1429,Z1429⟩,(R u53 Z2722 53),(R (R Z4306 u90 90) u126 126)⟩,⟨⟨(R u65 Z421 65),Z6286,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u68 Z1859 68),(R Z7479 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2927 57),(R (R Z5208 u87 87) u93 93)⟩,⟨⟨(R u15 Z710 15),(R Z6775 u46 46),(R u15 Z710 15),(R u15 Z710 15)⟩,Z2219,(R u63 (R Z3237 u61 61) 63),Z5450⟩,⟨⟨(R u68 Z1013 68),(R Z7024 u104 104),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u64 Z2471 64),Z3682,(R Z5714 u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6034,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7323,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u117 Z2743 117),(R Z4408 u93 93)⟩,⟨⟨Z517,Z6394,Z517,Z517⟩,⟨Z1970,(R (R Z7719 u46 46) u104 104),Z1970,Z1970⟩,(R u121 Z2944 121),(R (R (R Z5233 u87 87) u93 93) u126 126)⟩,⟨⟨(R u15 Z727 15),(R Z6874 u46 46),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2264,Z3359,(R Z5525 u93 93)⟩,⟨⟨Z1151,Z7098,Z1151,Z1151⟩,(R u121 (R u117 Z2544 117) 121),Z3729,Z5743⟩⟩,⟨⟨⟨Z228,Z6122,Z228,Z228⟩,⟨(R u65 Z1694 65),Z7368,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2785 117),(R Z4564 u106 106)⟩,⟨⟨(R u4 Z564 4),Z6590,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z2026 u104 104),(R (R Z7838 u46 46) u104 104),(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u63 (R u57 Z3010 57) 63),(R (R Z5301 u87 87) u126 126)⟩,⟨⟨(R u65 Z854 65),(R Z6913 u46 46),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2319 u46 46) u61 61),Z3489,(R (R Z5560 u93 93) u109 109)⟩,⟨⟨(R u121 Z1276 121),(R Z7161 u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2635,Z3808,(R (R Z5772 u106 106) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5833 u109 109) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1390,Z7199,Z1390,Z1390⟩,Z2705,Z3882⟩,⟨⟨(R u4 Z351 4),Z6234,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u4 Z1822 4),Z7435,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z2907 u128 128),Z4678⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),Z6702,(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,(R Z2161 u46 46),Z3093,(R Z5386 u90 90)⟩,⟨⟨(R u4 Z982 4),Z6973,(R u4 Z982 4),(R u4 Z982 4)⟩,(R u63 (R u15 Z2421 15) 63),Z3589,(R Z5663 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5974,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7295,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u53 Z2728 53),Z4354⟩,⟨⟨(R u65 Z428 65),Z6318,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u53 Z1879 53),(R Z7561 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2931 121),(R Z5219 u87 87)⟩,⟨⟨(R u15 Z714 15),Z6790,(R u15 Z714 15),(R u15 Z714 15)⟩,Z2224,(R u64 (R u63 Z3269 63) 64),Z5477⟩,⟨⟨(R u86 Z1105 86),Z7037,(R u86 Z1105 86),(R u86 Z1105 86)⟩,Z2481,Z3694,Z5719⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6054,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z7337 u104 104),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,(R u117 Z2748 117),(R (R Z4416 u93 93) u126 126)⟩,⟨⟨(R Z540 u79 79),Z6442,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1974 u104 104),(R (R Z7783 u46 46) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u57 Z2949 57),(R (R Z5266 u87 87) u126 126)⟩,⟨⟨Z758,Z6885,Z758,Z758⟩,Z2275,Z3385,(R Z5537 u93 93)⟩,⟨⟨(R (R Z1203 u22 22) u32 32),(R Z7114 u46 46),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,Z2576,Z3737,(R (R Z5753 u106 106) u109 109)⟩⟩,⟨⟨⟨(R Z276 u78 78),(R Z6146 u104 104),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1760 u106 106),(R (R Z7384 u46 46) u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2810 53),(R (R Z4584 u106 106) u126 126)⟩,⟨⟨(R u68 Z580 68),Z6618,(R u68 Z580 68),(R u68 Z580 68)⟩,Z2051,(R u57 Z3014 57),(R (R Z5319 u90 90) u109 109)⟩,⟨⟨Z888,Z6920,Z888,Z888⟩,(R (R (R (R Z2399 u78 78) u106 106) u109 109) u126 126),Z3498,(R (R (R Z5564 u93 93) u109 109) u126 126)⟩,⟨⟨(R Z1311 u30 30),(R Z7168 u46 46),(R Z1311 u30 30),(R Z1311 u30 30)⟩,Z2661,Z3835,(R (R Z5784 u106 106) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16262 ok16262)
