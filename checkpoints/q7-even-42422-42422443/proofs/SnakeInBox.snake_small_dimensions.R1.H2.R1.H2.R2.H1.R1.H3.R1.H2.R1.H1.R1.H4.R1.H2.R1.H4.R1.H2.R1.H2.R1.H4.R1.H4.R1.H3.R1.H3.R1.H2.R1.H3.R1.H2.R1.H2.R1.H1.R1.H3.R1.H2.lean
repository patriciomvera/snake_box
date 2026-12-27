import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s37860 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178801) (lf 8191327224318187470862) (lf 90117)) (node (lf 11208532131) (lf 1144016568389681157) (lf 972891874627551294) (lf 11208532131)) (node (lf 47834058006599) (lf 8043744282121173909550) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870067985174806694) (lf 1022431474957811738) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1384593) (lf 3408225) (lf 8117504223624242528278) (lf 1384593)) (node (lf 11611234443) (lf 1135026961187028999) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 1035930175722340410) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735143) (lf 1022439172344627238) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027071633) (lf 94568604278828) (lf 6936723459416915230756) (lf 14027071633)) (node (lf 8781442908838841073806) (lf 100066162147382) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 120960776290452) (lf 8855419057754612645974) (lf 120960776290452) (lf 120960776290452)) (node (lf 8523800679) (lf 138003608223806) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550660251) (lf 837765197128482862) (lf 8191201142220318539824) (lf 12550660251)) (node (lf 1531963) (lf 837764093925867564) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 124804099670030) (lf 14832853197) (lf 14832853197)) (node (lf 17249050865) (lf 8191102043237306908684) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597575) (lf 3391803) (lf 8191102047635353419796) (lf 1597575)) (node (lf 94569275629700) (lf 1135019265344110668) (lf 8191345268403510935620) (lf 94569275629700)) (node (lf 5436416071) (lf 837769591484006454) (lf 5436416071) (lf 5436416071)) (node (lf 16175145129) (lf 1022420480244023328) (lf 16175145129) (lf 16175145129))) (node (node (lf 11476787339) (lf 3228009) (lf 140747823579162) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 1080990361923141639) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 1144016568390025274) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992464) (lf 1130525564072607792) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268876947) (lf 119857371734106) (lf 7674692301558441803812) (lf 10268876947)) (node (lf 16174686383) (lf 112160790052940) (lf 16174686383) (lf 16174686383)) (node (lf 122610110881991) (lf 8855473103149164445786) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249001689) (lf 1022439174492110918) (lf 17249001689) (lf 17249001689))) (node (node (lf 12684845205) (lf 1080959577006932014) (lf 8191345257408394657840) (lf 12684845205)) (node (lf 8389107771) (lf 1135001672419491884) (lf 8389107771) (lf 8389107771)) (node (lf 69825364418639) (lf 140754333843470) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195149) (lf 8191327223218675843084) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1613957) (lf 3227975) (lf 7674737328758622568468) (lf 1613957)) (node (lf 127005875364007) (lf 131950455947342) (lf 1153043564356943952) (lf 127005875364007)) (node (lf 14564335817) (lf 1035927976699084854) (lf 14564335817) (lf 14564335817)) (node (lf 2056431) (lf 1022439171941974048) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 3391859) (lf 1153018272367902752) (lf 1171471)) (node (lf 130304812884109) (lf 1144046255808168048) (lf 130304812884109) (lf 130304812884109)) (node (lf 7583965257) (lf 9298122895628379537484) (lf 7583965257) (lf 7583965257)) (node (lf 141303419117745) (lf 124809334456376) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 118209782210711) (lf 139648581034110) (lf 1153042461892509732) (lf 118209782210711)) (node (lf 837769598262853778) (lf 119857371447386) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5973401625) (lf 124805710831654) (lf 5973401625) (lf 5973401625)) (node (lf 2056379) (lf 140751447810128) (lf 2056379) (lf 2056379))) (node (node (lf 990879889287708812) (lf 963870384875814966) (lf 140751447654456) (lf 990879889287708812)) (node (lf 1432179320012849198) (lf 8855473077860397006892) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 6241853521) (lf 1130517865612050452) (lf 6241853521) (lf 6241853521)) (node (lf 3326229) (lf 6125057700878335901710) (lf 3326229) (lf 3326229)))) (node (node (node (lf 335889) (lf 3424599) (lf 8117315072439892623382) (lf 335889)) (node (lf 7046897705) (lf 1035945571099918422) (lf 7046897705) (lf 7046897705)) (node (lf 44535388921869) (lf 8855473083357955145782) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 936838890701586468) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473615) (lf 3359103) (lf 8191237162221244547104) (lf 3288473615)) (node (lf 25841409253391) (lf 819750800296689710) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728707) (lf 1144031961552699470) (lf 1728707) (lf 1728707)) (node (lf 811059) (lf 990895278759051324) (lf 811059) (lf 811059))) (node (node (lf 5973155865) (lf 94564711235591) (lf 999890383050096678) (lf 5973155865)) (node (lf 65425170178103) (lf 6862972516317008347180) (lf 65425170178103) (lf 65425170178103)) (node (lf 104576584825607806998102042) (lf 1022424876948422668) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902398014) (lf 140754334498910) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8191075032088930599054) (lf 918836587491065914) (lf 7969930291925018607676) (lf 8191075032088930599054)) (node (lf 5570650179) (lf 7896044228741662457902) (lf 5570650179) (lf 5570650179)) (node (lf 107598678076773038304280612) (lf 1022425977131155478) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178789) (lf 891790796243058702) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 8560289127390813863950) (lf 155659)) (node (lf 12013854883) (lf 112159246368844) (lf 990910671452045374) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 9298140893534214635566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 1022438072027676698) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1646761) (lf 3514795) (lf 8191345243114743496726) (lf 1646761)) (node (lf 12550758563) (lf 1144034160575987719) (lf 12550758563) (lf 12550758563)) (node (lf 130306960662733) (lf 8043744288718243676218) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523735087) (lf 124806381371440) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812111379) (lf 95668115922990) (lf 8191102056431446442020) (lf 1812111379)) (node (lf 1450033) (lf 1144014371514466358) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1135024762163855446) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 1022431477776384068) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627467) (lf 95666437734446) (lf 140749300023344) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 8855274919476792344620) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2072797) (lf 1022425976594284558) (lf 2072797) (lf 2072797)) (node (lf 3260675) (lf 999876089398886412) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3162431) (lf 1153018271562596372) (lf 1335443)) (node (lf 56628540203047) (lf 117656670355534) (lf 8191327255104513048646) (lf 56628540203047)) (node (lf 5973286981) (lf 8855274924974350483510) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 1022424878290599968) (lf 892971) (lf 892971))) (node (node (lf 7453250302387237781643) (lf 3391851) (lf 8117504225823265783834) (lf 7453250302387237781643)) (node (lf 90673421238059478307602444) (lf 1135033558995271782) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644900102929465414) (lf 9298239979323086733370) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312604388730732592) (lf 140749300523056) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1237015) (lf 126454441230343) (lf 936838887815757860) (lf 1237015)) (node (lf 16174686377) (lf 1144026466142371916) (lf 16174686377) (lf 16174686377)) (node (lf 122609976631447) (lf 9372026973210245202010) (lf 122609976631447) (lf 122609976631447)) (node (lf 17181884648) (lf 972891875365814352) (lf 17181884648) (lf 17181884648))) (node (node (lf 14832607387) (lf 1135002771930857479) (lf 936852081955274808) (lf 14832607387)) (node (lf 1548475) (lf 8855401020266358947884) (lf 1548475) (lf 1548475)) (node (lf 140202699579551) (lf 1022407285298987028) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326221) (lf 7674512145478718750734) (lf 3326221) (lf 3326221)))) (node (node (node (lf 319495) (lf 3375437) (lf 1153035863748902932) (lf 319495)) (node (lf 8486322024707362447494) (lf 138547525812302) (lf 8560289168072744091736) (lf 8486322024707362447494)) (node (lf 5302231115) (lf 963870382527004726) (lf 5302231115) (lf 5302231115)) (node (lf 1859755) (lf 140752723378208) (lf 1859755) (lf 1859755))) (node (node (lf 9961593105863934074886) (lf 3539315) (lf 846764695037116448) (lf 9961593105863934074886)) (node (lf 8707709976289488486540) (lf 1144052852877934716) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912656949392) (lf 1135019264605716556) (lf 114912656949392) (lf 114912656949392)) (node (lf 9445818464107209818288) (lf 17181728824) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7896026205551489900678) (lf 819749693805658117) (lf 8191147093527231856678) (lf 7896026205551489900678)) (node (lf 3422855189) (lf 1144034162723766362) (lf 3422855189) (lf 3422855189)) (node (lf 14564384921) (lf 1022398488668962828) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675347516) (lf 1022439175700070488) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 990895282853150860) (lf 1035927976698888197) (lf 140752253059128) (lf 990895282853150860)) (node (lf 12685025441) (lf 9372026947921477763116) (lf 12685025441) (lf 12685025441)) (node (lf 1585318752055656528) (lf 1130525562193559572) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3277079) (lf 7674593210272011567118) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598057) (lf 3227993) (lf 1153018271696814102) (lf 598057)) (node (lf 11879653541) (lf 1135024762902249558) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140421) (lf 9372026953419035902006) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980517101) (lf 1130525563267301412) (lf 16980517101) (lf 16980517101))) (node (node (lf 5435957261) (lf 3473791) (lf 1153030366995988512) (lf 5435957261)) (node (lf 91277957943850287122169894) (lf 963865988372807726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 1144034160575987790) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 1130525564877914172) (lf 2023635) (lf 2023635))) (node (node (lf 10805780629) (lf 1035922479140667399) (lf 1153030367398641702) (lf 10805780629)) (node (lf 93696104730988573316399126) (lf 9297942734051098345516) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675162) (lf 1022435872064864268) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153061709118619886) (lf 6051198665889813790732) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 999886538786652302) (lf 102263641718842) (lf 8117540273311982485564) (lf 999886538786652302)) (node (lf 14161600707) (lf 8855274920576303972398) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 1022439171270885398) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260711) (lf 140747018321934) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548883) (lf 3522869) (lf 8191029990041315360788) (lf 548883)) (node (lf 3020234789) (lf 112159112331340) (lf 140752253059134) (lf 3020234789)) (node (lf 127008023044291) (lf 1135002771931299886) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282160193960348811304) (lf 1022407286104293408) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1812045835) (lf 3457381) (lf 8191075029336124031002) (lf 1812045835)) (node (lf 26941055131661) (lf 131950321729636) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 9371909862027747311674) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194287) (lf 1022424879364341808) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 102265185689658) (lf 7674638258362913259556) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 102265185402938) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775720983) (lf 9371981935014948159574) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023639) (lf 1022439174357893188) (lf 2023639) (lf 2023639))) (node (node (lf 102815008776331) (lf 963865983540641799) (lf 1153030368069730352) (lf 102815008776331)) (node (lf 94905178124557991190806554) (lf 8043699245025388494892) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6376087631) (lf 1022435872199081998) (lf 6376087631) (lf 6376087631)) (node (lf 3383707) (lf 936825693676224524) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3178821) (lf 7674692292762348781588) (lf 1089541)) (node (lf 96218610196643) (lf 119855827861582) (lf 8560289158177139441734) (lf 96218610196643)) (node (lf 7047159881) (lf 7896125297933001785398) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 936836690067718176) (lf 614443) (lf 614443))) (node (node (lf 9887797121270128132100) (lf 3539307) (lf 1153043560733065242) (lf 9887797121270128132100)) (node (lf 103915728511141) (lf 1144040758250029158) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644899552838074382) (lf 981896874993238092) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057856721) (lf 15234220088) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84023517546404981246148614) (lf 131951999639664) (lf 1153029267752779812) (lf 84023517546404981246148614)) (node (lf 450611) (lf 126454441230414) (lf 450611) (lf 450611)) (node (lf 9076798002144061571270) (lf 1144040757645852772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17181769944) (lf 1022438075651555408) (lf 17181769944) (lf 17181769944))) (node (node (lf 12684894349) (lf 1144009971319816199) (lf 122052099424312) (lf 12684894349)) (node (lf 1548461) (lf 8486484153190006341676) (lf 1548461) (lf 1548461)) (node (lf 139652943790238) (lf 846758100450377748) (lf 139652943790238) (lf 139652943790238)) (node (lf 3260687) (lf 8117243010447808053262) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1368199) (lf 3359055) (lf 8560289130689348747284) (lf 1368199)) (node (lf 3288670247) (lf 139647037456462) (lf 1153049062854688862) (lf 3288670247)) (node (lf 6107521035) (lf 8486484158687564480566) (lf 6107521035) (lf 6107521035)) (node (lf 9224444023323630321834) (lf 124805576065060) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 6420178585566483398790) (lf 3219847) (lf 8191201133424225517600) (lf 6420178585566483398790)) (node (lf 26941189349415) (lf 918828892587393068) (lf 26941189349415) (lf 26941189349415)) (node (lf 1080978823225868432) (lf 9371981929517390020684) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1007733) (lf 1022424880169648188) (lf 1007733) (lf 1007733))) (node (node (lf 2214797335) (lf 837764092583575559) (lf 999890383050047526) (lf 2214797335)) (node (lf 7852204069) (lf 139648580960356) (lf 7852204069) (lf 7852204069)) (node (lf 1777817) (lf 1130491476795719692) (lf 1777817) (lf 1777817)) (node (lf 1153060609606910172) (lf 1022439175968505948) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 88521357582479) (lf 1080963973643681799) (lf 936852081955291196) (lf 88521357582479)) (node (lf 12617908384) (lf 7896026214343152943150) (lf 12617908384) (lf 12617908384)) (node (lf 843875) (lf 1022405086409916438) (lf 843875) (lf 843875)) (node (lf 3195163) (lf 8117360104038119899150) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1253511) (lf 3359067) (lf 8191201127926667378710) (lf 1253511)) (node (lf 1400875) (lf 119855827943514) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 8043699252721969889338) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484269) (lf 124805710282790) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731956877) (lf 100064618266629) (lf 1153035864554209312) (lf 9731956877)) (node (lf 91277957943849737030778894) (lf 1080959578684653614) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564352197) (lf 1080990361923141710) (lf 14564352197) (lf 14564352197)) (node (lf 2056371) (lf 140754334220348) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 1144008871808172037) (lf 8191327237512327004198) (lf 1269787)) (node (lf 135252212596902) (lf 819749695416352812) (lf 135252212596902) (lf 135252212596902)) (node (lf 1810525) (lf 1044959917515800588) (lf 1810525) (lf 1810525)) (node (lf 17249067261) (lf 8191048000041778364428) (lf 17249067261) (lf 17249067261))) (node (node (lf 1319071) (lf 981886982408585274) (lf 1153042463503122492) (lf 1319071)) (node (lf 11953832472922519257092) (lf 8043699246124900122670) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777095) (lf 1022405086678351898) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391789) (lf 1153029266276384782) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3227961) (lf 7674584206371291693076) (lf 1597573)) (node (lf 95119098552483) (lf 1035940073541779532) (lf 7674737355146901635140) (lf 95119098552483)) (node (lf 1035945575462789254) (lf 9298239972726016966702) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789404841) (lf 1130500274231050272) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9597722763) (lf 3424615) (lf 8191102050933888303130) (lf 9597722763)) (node (lf 59926672416781) (lf 139646903238756) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132620) (lf 9371927876426256826426) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144046262788341934) (lf 1130517867491098672) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12013756563) (lf 10603839495) (lf 936838887815708708) (lf 12013756563)) (node (lf 11879702701) (lf 1144016570537721914) (lf 11879702701) (lf 11879702701)) (node (lf 65426780905495) (lf 1035947767908565082) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783927) (lf 1022431477910601798) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805797005) (lf 95666437914670) (lf 1153035865627951152) (lf 10805797005)) (node (lf 9224218816401005428890) (lf 981879282807193644) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523604047) (lf 1044959917650018318) (lf 8523604047) (lf 8523604047)) (node (lf 3260681) (lf 7674737324360576057356) (lf 3260681) (lf 3260681)))) (node (node (node (lf 565253) (lf 3293509) (lf 999880487445446676) (lf 565253)) (node (lf 127005875314855) (lf 126450682937351) (lf 1153040265822011472) (lf 127005875314855)) (node (lf 15638012103) (lf 8855355989767643299894) (lf 15638012103) (lf 15638012103)) (node (lf 2056429) (lf 1022435873407041568) (lf 2056429) (lf 2056429))) (node (node (lf 11611021453) (lf 3441009) (lf 7674638256163890004000) (lf 11611021453)) (node (lf 130304812916909) (lf 1135039056553410672) (lf 130304812916909) (lf 130304812916909)) (node (lf 7583965263) (lf 1144026463994495052) (lf 7583965263) (lf 7583965263)) (node (lf 132507057660081) (lf 124808529051704) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118209782161559) (lf 138549069406332) (lf 8191291207615796346916) (lf 118209782161559)) (node (lf 12282388643) (lf 981902377114878038) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061472918) (lf 9298240003512342544486) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007675) (lf 999913474740699216) (lf 1007675) (lf 1007675))) (node (node (lf 14832279693) (lf 100064484245558) (lf 999907975236206648) (lf 14832279693)) (node (lf 34638576148527) (lf 1035922479141126188) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376103969) (lf 1022425976996937748) (lf 6376103969) (lf 6376103969)) (node (lf 3195157) (lf 7674566188674247294990) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335879) (lf 3490127) (lf 8117288050842128351254) (lf 335879)) (node (lf 3825541157) (lf 117656670470230) (lf 3825541157) (lf 3825541157)) (node (lf 14698504387) (lf 1035927976699265078) (lf 14698504387) (lf 14698504387)) (node (lf 7584194637) (lf 1022424878559035428) (lf 7584194637) (lf 7584194637))) (node (node (lf 783713206178758790) (lf 3441021) (lf 990879885126254624) (lf 783713206178758790)) (node (lf 26941189316623) (lf 1035922482899238956) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107586627) (lf 981902372551442510) (lf 6107586627) (lf 6107586627)) (node (lf 974947) (lf 1022431477239513148) (lf 974947) (lf 974947))) (node (node (lf 3825410069) (lf 963864887183458348) (lf 8191201136722760400934) (lf 3825410069)) (node (lf 11363716799950563344404) (lf 1135039058096914544) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 50033349713947) (lf 124803965452300) (lf 50033349713947) (lf 50033349713947)) (node (lf 1139548160517701820) (lf 140754334482524) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 122606218076311) (lf 1144014369366392837) (lf 140750105329724) (lf 122606218076311)) (node (lf 17181311136) (lf 9297978763947629002798) (lf 17181311136) (lf 17181311136)) (node (lf 1859779) (lf 1022413882503069718) (lf 1859779) (lf 1859779)) (node (lf 3211553) (lf 999877188910514190) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1253509) (lf 3490139) (lf 140747555192854) (lf 1253509)) (node (lf 3959775243) (lf 1080983764853276679) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939107644646129676) (lf 9298077849736501100602) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211047) (lf 1022424878693253158) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715085) (lf 131950455947269) (lf 8191345248612301635616) (lf 10805715085)) (node (lf 96218744414351) (lf 918834390145531958) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832836757) (lf 1144046255204073550) (lf 14832836757) (lf 14832836757)) (node (lf 1126035161941164210) (lf 124808529051710) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1270064576834265106) (lf 819750798618968110) (lf 1153049059096592422) (lf 1270064576834265106)) (node (lf 1107986125593821334) (lf 8855256905078282829868) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8389369933) (lf 1022405085873045518) (lf 8389369933) (lf 8389369933)) (node (lf 2105599) (lf 6936714439023520940044) (lf 2105599) (lf 2105599))) (node (node (lf 1319057) (lf 1080966172666970119) (lf 140750642249790) (lf 1319057)) (node (lf 13758931139) (lf 95664223141934) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394310) (lf 846761398985261082) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359023) (lf 8117504219226196017166) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90119) (lf 3211569) (lf 1153040261392826382) (lf 90119)) (node (lf 11476967587) (lf 1144016568860000314) (lf 990906273405468734) (lf 11476967587)) (node (lf 47834057990211) (lf 9298122879135705120814) (lf 47834057990211) (lf 47834057990211)) (node (lf 1908841) (lf 1130517866014703642) (lf 1908841) (lf 1908841))) (node (node (lf 1646737) (lf 3440993) (lf 8191291199919214952470) (lf 1646737)) (node (lf 11745452195) (lf 1135026961925505114) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301381) (lf 1080966172667134010) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927759) (lf 1130525563401519142) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 94568604295212) (lf 747687702258040868) (lf 14027202705)) (node (lf 1071953480082866318) (lf 1035927980457377846) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 118761350267028) (lf 9298140915524447191126) (lf 118761350267028) (lf 118761350267028)) (node (lf 8523800663) (lf 127558583386174) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698143899) (lf 837765192095219719) (lf 1153024870511509552) (lf 14698143899)) (node (lf 34638710399003) (lf 7896044227642150830124) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980353243) (lf 846754801915494414) (lf 16980353243) (lf 16980353243)) (node (lf 2105585) (lf 7674638245168773726220) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1204363) (lf 3440955) (lf 1153012774004375572) (lf 1204363)) (node (lf 1368103) (lf 1144026464464650316) (lf 8117504250012521594950) (lf 1368103)) (node (lf 5973286983) (lf 8043618185729653817398) (lf 5973286983) (lf 5973286983)) (node (lf 1080992019110232232) (lf 1130506871300915232) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13624270987) (lf 3309929) (lf 1153024869035114522) (lf 13624270987)) (node (lf 90673421184014633310388236) (lf 1135033558256893957) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 52232238784527) (lf 8855473085556978401338) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510992432) (lf 1044959919931719728) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10268876947) (lf 10604290148) (lf 8117414159328276348964) (lf 10268876947)) (node (lf 11879686313) (lf 1035940075085283404) (lf 11879686313) (lf 11879686313)) (node (lf 122610110881943) (lf 9298194960918998990938) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577798361) (lf 1130525565549002822) (lf 16577798361) (lf 16577798361))) (node (node (lf 14832328853) (lf 1080959575597105159) (lf 1153042462697816112) (lf 14832328853)) (node (lf 68723570860077) (lf 1144008871808450604) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612375) (lf 1022401787740766228) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244301) (lf 1153040261258608652) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3260743) (lf 8191246162823429537812) (lf 1105927)) (node (lf 6715398561535624495238) (lf 138546787237893) (lf 1153049061915164752) (lf 6715398561535624495238)) (node (lf 15638077641) (lf 1080963973643878454) (lf 15638077641) (lf 15638077641)) (node (lf 1958091) (lf 1130525562998865952) (lf 1958091) (lf 1958091))) (node (node (lf 9961448974183116652550) (lf 3424627) (lf 936836688792453152) (lf 9961448974183116652550)) (node (lf 6936768500368374268044) (lf 1144052852273938437) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901283135817486237712) (lf 9371909871923351961676) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9445818464107210014928) (lf 124809468690488) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 6715326495144419672198) (lf 783720902088310828) (lf 1153043561404153892) (lf 6715326495144419672198)) (node (lf 3825623077) (lf 1035947771666677850) (lf 3825623077) (lf 3825623077)) (node (lf 1549287205854838808) (lf 138001326563388) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2072701) (lf 140752723771472) (lf 2072701) (lf 2072701))) (node (node (lf 990895282853200020) (lf 981884783251111990) (lf 990910671452045368) (lf 990895282853200020)) (node (lf 1432213954964701238) (lf 9298194935630231552044) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 6241853473) (lf 1130522263658627092) (lf 6241853473) (lf 6241853473)) (node (lf 3162391) (lf 7674584203072756809742) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598033) (lf 3473751) (lf 8191102048734865047574) (lf 598033)) (node (lf 11342766245) (lf 1080981567239487574) (lf 11342766245) (lf 11342766245)) (node (lf 51132458688581) (lf 9298194941127789690934) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389501005) (lf 1022435873675477028) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957263) (lf 3383707) (lf 8560172043696106668064) (lf 5435957263)) (node (lf 34637770743823) (lf 837765198806204462) (lf 34637770743823) (lf 34637770743823)) (node (lf 1728659) (lf 119853479051342) (lf 1728659) (lf 1728659)) (node (lf 111830139851395718072385586) (lf 1022438074309378108) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893333) (lf 94567060504620) (lf 140748628934694) (lf 10268893333)) (node (lf 31339772698647) (lf 8043564137036567134252) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610379350171) (lf 1022425976460066828) (lf 122610379350171) (lf 122610379350171)) (node (lf 14093884496544365527102) (lf 140753059471464) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 999887088878043286) (lf 918836587625283642) (lf 8117504244514963456060) (lf 999887088878043286)) (node (lf 13356277955) (lf 8043618181331607306286) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 1022431474689376278) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162407) (lf 936826793187852302) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286731) (lf 3326257) (lf 1153043559927758862) (lf 286731)) (node (lf 12013887651) (lf 963882479369502796) (lf 999917870841004094) (lf 12013887651)) (node (lf 98531217821732469624815622) (lf 9371927869829187059758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227497) (lf 1022439171539320858) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7379454317793767374980) (lf 3375461) (lf 1153042460952985622) (lf 7379454317793767374980)) (node (lf 12550758539) (lf 1144034161180262490) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301325) (lf 8486466146488078221370) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449731119) (lf 846773493613166640) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812127763) (lf 100066161770503) (lf 1153012775078117412) (lf 1812127763)) (node (lf 62125695688749) (lf 918836589168787514) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106587207) (lf 1144031961552814166) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 1130517868833275972) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111115) (lf 95662746484743) (lf 7674728336952530599984) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 9297996777246626889772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353229) (lf 936826794463068174) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 846753699920838668) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3309887) (lf 936830091722686484) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 117656804573262) (lf 1153040265150922822) (lf 88858040197222780681601030)) (node (lf 7047028805) (lf 9297996782744185028662) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 1130511269347491872) (lf 909387) (lf 909387))) (node (node (lf 1155085) (lf 3441003) (lf 8191291202118238208026) (lf 1155085)) (node (lf 97318390292645) (lf 1144040757645852677) (lf 97318390292645) (lf 97318390292645)) (node (lf 100948774286038799349235726) (lf 9372026955618059157562) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192074417) (lf 140754334122032) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 47832447000599) (lf 126454441500774) (lf 999889283538468900) (lf 47832447000599)) (node (lf 16174686353) (lf 117658348077134) (lf 16174686353) (lf 16174686353)) (node (lf 118211661586583) (lf 9372081016405773746266) (lf 118211661586583) (lf 118211661586583)) (node (lf 17181884632) (lf 1022435876628267088) (lf 17181884632) (lf 17181884632))) (node (node (lf 10805747853) (lf 1135002772669693998) (lf 999902477677985848) (lf 10805747853)) (node (lf 16980091067) (lf 9298122878036193493036) (lf 16980091067) (lf 16980091067)) (node (lf 139652943790294) (lf 1022408384810631188) (lf 139652943790294) (lf 139652943790294)) (node (lf 3162383) (lf 8191020979543525720078) (lf 3162383) (lf 3162383)))) (node (node (node (lf 581639) (lf 3440973) (lf 8191327227616722354196) (lf 581639)) (node (lf 8486322024707295297670) (lf 139646433083397) (lf 1153043564893814872) (lf 8486322024707295297670)) (node (lf 6107537483) (lf 9298122883533751631926) (lf 6107537483) (lf 6107537483)) (node (lf 2056395) (lf 140754333990944) (lf 2056395) (lf 2056395))) (node (node (lf 96216999387275) (lf 3252619) (lf 7674692299359418548256) (lf 96216999387275)) (node (lf 8707709974640019669132) (lf 783720903766032428) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1080978823225868432) (lf 1144026463994675276) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9445818464106941382832) (lf 103360737296444) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7896026205551422750854) (lf 819749699107340332) (lf 8560081975002093977638) (lf 7896026205551422750854)) (node (lf 4094107685) (lf 126454441230436) (lf 4094107685) (lf 4094107685)) (node (lf 14564384969) (lf 1022399588180606988) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675216444) (lf 1130525566756962392) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88521357615255) (lf 1035927978779656246) (lf 1044957166320730168) (lf 88521357615255)) (node (lf 17248526513) (lf 9372080991117006307372) (lf 17248526513) (lf 17248526513)) (node (lf 1585318752055590944) (lf 1044959918052671508) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3293463) (lf 8117315068041846112270) (lf 3293463) (lf 3293463)))) (node (node (node (lf 79791760605869320014184452) (lf 3277145) (lf 990874387568066582) (lf 79791760605869320014184452)) (node (lf 15637749925) (lf 1144031962022789206) (lf 15637749925) (lf 15637749925)) (node (lf 44535388872717) (lf 9372080996614564446262) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177933) (lf 1044959919126413348) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288604689) (lf 3506559) (lf 7969930276531855818784) (lf 3288604689)) (node (lf 91277957880799342247591950) (lf 981880386882322478) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14698569923) (lf 131948912345166) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 1044938474623098940) (lf 2023603) (lf 2023603))) (node (node (lf 14563877013) (lf 1080958477495304236) (lf 8117504232420335550502) (lf 14563877013)) (node (lf 100617327796375) (lf 9371729710346070769708) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 1022438071088152588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153061709118619870) (lf 7674512144379207122956) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1318945) (lf 963872583764852794) (lf 8191327249606954909756) (lf 1318945)) (node (lf 8338874188302428700867) (lf 9297996778346138517550) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 1130525562327777302) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309863) (lf 7305793436785970806798) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 8191048004439824875540) (lf 77978150488493595035746308)) (node (lf 6778331173) (lf 112156897542151) (lf 1044957166320730174) (lf 6778331173)) (node (lf 963880284776317062) (lf 1144009971320258606) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282160193960214593576) (lf 1130493677161185312) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 2885787659) (lf 3506533) (lf 1153009475872096282) (lf 2885787659)) (node (lf 33538393350181) (lf 131948912345095) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132676) (lf 8486484160886587736122) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718439) (lf 936845486160740400) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403111059) (lf 112160789856263) (lf 8191147092427720228900) (lf 10403111059)) (node (lf 91882494582086001678942224) (lf 1035930179480633402) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106488855) (lf 9298239994716249522262) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023607) (lf 1130525565414785092) (lf 2023607) (lf 2023607))) (node (node (lf 120409073901723) (lf 963865986829303854) (lf 7969930285327948841008) (lf 120409073901723)) (node (lf 1126003273486450858) (lf 918828888695078956) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 8523604059) (lf 1022438071222370318) (lf 8523604059) (lf 8523604059)) (node (lf 3178761) (lf 999876089398935564) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106501) (lf 3195205) (lf 8191201126827155750932) (lf 106501)) (node (lf 127004935774371) (lf 8926298190) (lf 1153043563685855302) (lf 127004935774371)) (node (lf 13490512069) (lf 8043699250522946633782) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 1022431475360464928) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9887797121270329483268) (lf 3285391) (lf 8191093047033168429088) (lf 9887797121270329483268)) (node (lf 97318390243469) (lf 1135039055815114757) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 112156897558604) (lf 1712209) (lf 1712209)) (node (lf 132507057856689) (lf 16844832824) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10256777044238889312262) (lf 138549069316101) (lf 7674737337554715590692) (lf 10256777044238889312262)) (node (lf 483379) (lf 131951999451214) (lf 483379) (lf 483379)) (node (lf 8191327264458147414166) (lf 1135039055815114852) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1024123) (lf 1130524466708447312) (lf 1024123) (lf 1024123))) (node (node (lf 14832377997) (lf 1144009971924451374) (lf 17180377144) (lf 14832377997)) (node (lf 16980091053) (lf 8855419034664868462636) (lf 16980091053) (lf 16980091053)) (node (lf 139652943757470) (lf 1022420479438716948) (lf 139652943757470) (lf 139652943757470)) (node (lf 3293455) (lf 8191029986742780477454) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1630343) (lf 3408207) (lf 1153043560330412052) (lf 1630343)) (node (lf 3825541159) (lf 981902375437156438) (lf 3825541159) (lf 3825541159)) (node (lf 13758980291) (lf 8855419040162426601526) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 846766896543399972) (lf 1941613) (lf 1941613))) (node (node (lf 711647915559436422) (lf 3375485) (lf 1153024869437767712) (lf 711647915559436422)) (node (lf 34637904994347) (lf 94568603828268) (lf 34637904994347) (lf 34637904994347)) (node (lf 1728595) (lf 9298239989218691383372) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 891816086956720188) (lf 958563) (lf 958563))) (node (node (lf 3825410071) (lf 918828890909671468) (lf 1044926379994841126) (lf 3825410071)) (node (lf 4093943829) (lf 1080990365010231398) (lf 4093943829) (lf 4093943829)) (node (lf 1794139) (lf 1022407284762116108) (lf 1794139) (lf 1794139)) (node (lf 1153060609606910140) (lf 1130525567025397852) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 122606352326807) (lf 1080963975187660854) (lf 972880879511126076) (lf 122606352326807)) (node (lf 17181409456) (lf 8043600166933097791534) (lf 17181409456) (lf 17181409456)) (node (lf 811075) (lf 1130491477466808342) (lf 811075) (lf 811075)) (node (lf 3244315) (lf 8191147080333092323342) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1384583) (lf 3391835) (lf 1153024868766679062) (lf 1384583)) (node (lf 3154485291) (lf 1035947767908483077) (lf 3154485291) (lf 3154485291)) (node (lf 100344237589254090412032012) (lf 918836585276473402) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906480301) (lf 846767996055027750) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715087) (lf 100064484048903) (lf 8117540257918819696672) (lf 10805715087)) (node (lf 97318524510351) (lf 1135002774213197870) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564352149) (lf 1135033558256894030) (lf 14564352149) (lf 14564352149)) (node (lf 1859795) (lf 124807723647038) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707979) (lf 1144008872278605868) (lf 8191345251910836518950) (lf 50031738707979)) (node (lf 135252212596886) (lf 7896026213243641315372) (lf 135252212596886) (lf 135252212596886)) (node (lf 6241869901) (lf 140752723214348) (lf 6241869901) (lf 6241869901)) (node (lf 141304359002353) (lf 8117288045344570212364) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10805829785) (lf 102263507681338) (lf 8560289152679581302844) (lf 10805829785)) (node (lf 11953940559313576148996) (lf 9298077843139431333934) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608413863) (lf 1130491477735243802) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440941) (lf 8117459183229922230286) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138823) (lf 3277113) (lf 8191093040436098662420) (lf 1138823)) (node (lf 774711505958748292) (lf 1080976069681348684) (lf 8191246189211708604484) (lf 774711505958748292)) (node (lf 1035945575395639430) (lf 9372026949020989390894) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257865) (lf 124805307629600) (lf 15638257865) (lf 15638257865))) (node (node (lf 10403029131) (lf 3457383) (lf 8191147086930162090010) (lf 10403029131)) (node (lf 33538124849165) (lf 139647037456484) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854107422429315212) (lf 1035930175722520634) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 1022435874480783408) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 10604306510) (lf 1044925280483213348) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 112160789872716) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151174) (lf 1080983764853358682) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 1130517868967493702) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684894363) (lf 1035923578652311557) (lf 8117540266714912718896) (lf 12684894363)) (node (lf 1126002723126591642) (lf 94564711514156) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 52232909938767) (lf 140747018625038) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293449) (lf 8191246158425383026700) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155205) (lf 3342661) (lf 140747420975124) (lf 1155205)) (node (lf 100617059360931) (lf 126452897726542) (lf 8191345275000580702288) (lf 100617059360931)) (node (lf 14027399365) (lf 9298077847537477845046) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 1130522264463933472) (lf 1941707) (lf 1941707))) (node (node (lf 13758505101) (lf 3457393) (lf 7969786161343779700768) (lf 13758505101)) (node (lf 103915460010125) (lf 1144046255204073477) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465169) (lf 8043744298613848326220) (lf 5436465169) (lf 5436465169)) (node (lf 141303419314385) (lf 138002668585016) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 100615985488019) (lf 139648580960261) (lf 1153035864822644772) (lf 100615985488019)) (node (lf 12282388627) (lf 1080981568917209174) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 9372026979807314968678) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 1130525566220091472) (lf 2072827) (lf 2072827))) (node (node (lf 14832607381) (lf 100060793061383) (lf 972891874627551288) (lf 14832607381)) (node (lf 69823216705591) (lf 1080958476085919788) (lf 69823216705591) (lf 69823216705591)) (node (lf 6376071249) (lf 1130512368053829652) (lf 6376071249) (lf 6376071249)) (node (lf 3227925) (lf 7969714093854136991758) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598023) (lf 3178833) (lf 8191075027137100775446) (lf 598023)) (node (lf 7046766629) (lf 117656804687958) (lf 7046766629) (lf 7046766629)) (node (lf 14698504331) (lf 1080963973644058678) (lf 14698504331) (lf 14698504331)) (node (lf 7584194605) (lf 1022425978070679588) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187857) (lf 3473789) (lf 999887084515213344) (lf 1187857)) (node (lf 61026184060967) (lf 1080958479173025836) (lf 61026184060967) (lf 61026184060967)) (node (lf 6107586579) (lf 117654455763022) (lf 6107586579) (lf 6107586579)) (node (lf 974931) (lf 1130517868296405052) (lf 974931) (lf 974931))) (node (node (lf 5972893717) (lf 963864887317676076) (lf 8560136018197622521894) (lf 5972893717)) (node (lf 1499191) (lf 1144046257351671920) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 846753702403866636) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2089087) (lf 1044959923018727518) (lf 2089087) (lf 2089087))) (node (node (lf 122606218076303) (lf 1144014369836744758) (lf 1153029269363392572) (lf 122606218076303)) (node (lf 140750106263712) (lf 9371765740242601426990) (lf 140750106263712) (lf 140750106263712)) (node (lf 1859747) (lf 124804636540950) (lf 1859747) (lf 1859747)) (node (lf 3244321) (lf 1044913185855307790) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384581) (lf 3539291) (lf 8191237156723686408214) (lf 1384581)) (node (lf 11745468587) (lf 1080983766396960858) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114897932) (lf 9371864826031473524794) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523751535) (lf 1022425978204897318) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456909) (lf 131950321729543) (lf 1153042461624074272) (lf 11879456909)) (node (lf 131403384938639) (lf 100066161967158) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564237461) (lf 1144052852273938510) (lf 14564237461) (lf 14564237461)) (node (lf 8389566565) (lf 124809065988158) (lf 8389566565) (lf 8389566565))) (node (node (lf 1270064576834265098) (lf 819750793317302279) (lf 999895880608186416) (lf 1270064576834265098)) (node (lf 3825655849) (lf 9297978762848117375020) (lf 3825655849) (lf 3825655849)) (node (lf 14832853197) (lf 1022407284896333838) (lf 14832853197) (lf 14832853197)) (node (lf 17249067249) (lf 7674584201973245181964) (lf 17249067249) (lf 17249067249))) (node (node (lf 1335331) (lf 1080966174210916410) (lf 936857579513495614) (lf 1335331)) (node (lf 13758963909) (lf 1080959575597367342) (lf 13758963909) (lf 13758963909)) (node (lf 9076870068535266394278) (lf 1022420479841370138) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408175) (lf 8191291195521168441358) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155655) (lf 3244337) (lf 8191345238716696985614) (lf 155655)) (node (lf 12013838499) (lf 1144016568389681159) (lf 999913472794427454) (lf 12013838499)) (node (lf 56630687948871) (lf 9371909855430677545006) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243941) (lf 1022435873004388378) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1384601) (lf 3473761) (lf 1153035863883120662) (lf 1384601)) (node (lf 12550791339) (lf 1144034160575987717) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323589) (lf 1135009369000886330) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 1044959919260631078) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 95668115906606) (lf 7305658340891777351716) (lf 1204243)) (node (lf 1071953480082833550) (lf 1080963976731164726) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 120960373522580) (lf 9371927891819419615318) (lf 120960373522580) (lf 120960373522580)) (node (lf 8523800631) (lf 17181728830) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550627475) (lf 837765197262700590) (lf 990888681219276848) (lf 12550627475)) (node (lf 33539064422427) (lf 8043618180232095678508) (lf 33539064422427) (lf 33539064422427)) (node (lf 16980353229) (lf 1022420479036063758) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 8191147079233580695564) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3473723) (lf 7674638249566820237332) (lf 1335435)) (node (lf 30239724216359) (lf 1144026463994478599) (lf 8191291226307494019142) (lf 30239724216359)) (node (lf 7047028807) (lf 837769592960401462) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 124805307678752) (lf 909421) (lf 909421))) (node (node (lf 11476885643) (lf 3342697) (lf 999883785980330010) (lf 11476885643)) (node (lf 90673421238059478307651596) (lf 1135033558861054054) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 43435743043599) (lf 9298194943326812946490) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577312605488510795824) (lf 140749300326448) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220755) (lf 10604306532) (lf 8191201135623248773156) (lf 1220755)) (node (lf 11879686289) (lf 1080976071359070284) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 9371981937213971415130) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248887001) (lf 1044959921408114758) (lf 17248887001) (lf 17248887001))) (node (node (lf 12684845197) (lf 1080959577141149742) (lf 1153043562209460272) (lf 12684845197)) (node (lf 8389107757) (lf 8043744281021662281772) (lf 8389107757) (lf 8389107757)) (node (lf 122610245099679) (lf 1022405086275698708) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260685) (lf 8191345237617185357836) (lf 3260685) (lf 3260685)))) (node (node (node (lf 122887) (lf 3293511) (lf 8191291198819703324692) (lf 122887)) (node (lf 8486285992611741450374) (lf 138547391594574) (lf 8191345279398627213400) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 1135007169977630774) (lf 15638143177) (lf 15638143177)) (node (lf 1958059) (lf 1044959918857977888) (lf 1958059) (lf 1958059))) (node (node (lf 9961593089371192508422) (lf 3473779) (lf 972865486348288032) (lf 9961593089371192508422)) (node (lf 8707709976289488486564) (lf 1144052852743716988) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178579089) (lf 9298140910026889052236) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445818464107210014896) (lf 138003608223800) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7895918115861830975622) (lf 783720896249823239) (lf 792724797640802342) (lf 7895918115861830975622)) (node (lf 4094058533) (lf 1080983767940464730) (lf 4094058533) (lf 4094058533)) (node (lf 14564384969) (lf 124807724097604) (lf 14564384969) (lf 14564384969)) (node (lf 68727329366109) (lf 140754334384208) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990895282853200012) (lf 981884783385329718) (lf 999917870841004088) (lf 990895282853200012)) (node (lf 1432213954964701230) (lf 9371981911925203976236) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 6241787937) (lf 1022438071625023508) (lf 6241787937) (lf 6241787937)) (node (lf 3211543) (lf 8560027918612425900046) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335897) (lf 3490135) (lf 1153012774138593302) (lf 335897)) (node (lf 11879653543) (lf 1080981565829988359) (lf 11879653543) (lf 11879653543)) (node (lf 42336231399437) (lf 9371981917422762115126) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389500973) (lf 1022438072698765348) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214731789) (lf 3408255) (lf 8191246169420499304480) (lf 2214731789)) (node (lf 34637770711055) (lf 918829992099020846) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698602707) (lf 1080983764853276750) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 999902478013808700) (lf 2056439) (lf 2056439))) (node (node (lf 10805780631) (lf 1035922479140667397) (lf 8191237165519779430438) (lf 10805780631)) (node (lf 34638307581975) (lf 783720899873718316) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 1022431474018287628) (lf 122610245001371) (lf 122610245001371)) (node (lf 115457101795695841518534718) (lf 7674485122781442850828) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 999887088878043278) (lf 102263507501114) (lf 8191291220809935880252) (lf 999887088878043278)) (node (lf 13624713411) (lf 837765194913890350) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 1022435872735952918) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 990869989521604622) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548875) (lf 3424565) (lf 1153049057485979662) (lf 548875)) (node (lf 8338730055520019054755) (lf 981896877879017548) (lf 140751984590910) (lf 8338730055520019054755)) (node (lf 127007083520195) (lf 1035923578652753966) (lf 127007083520195) (lf 127007083520195)) (node (lf 108807456308923179341512744) (lf 1130525562596212762) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1138699) (lf 3391845) (lf 8560289131788860375062) (lf 1138699)) (node (lf 6862972516324592599178) (lf 126450683117573) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323533) (lf 8855401027962940342330) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194343) (lf 1022420481317765168) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 100066162434102) (lf 792723698129174564) (lf 10134659219)) (node (lf 62125695688745) (lf 102265185222714) (lf 62125695688745) (lf 62125695688745)) (node (lf 48934106587159) (lf 8855473100950141190230) (lf 48934106587159) (lf 48934106587159)) (node (lf 2089207) (lf 1022435875822960708) (lf 2089207) (lf 2089207))) (node (node (lf 14698373275) (lf 95666571952174) (lf 1153029268558086192) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 9371783753541599313964) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 1022431474152505358) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 8191201122429109239820) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 3350935) (lf 999880487445397524) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 119852807864325) (lf 8191345269503022563398) (lf 88859811084653856798556166)) (node (lf 5973352521) (lf 9371783759039157452854) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 1022425977802244128) (lf 909355) (lf 909355))) (node (node (lf 9887652990688889487364) (lf 3457387) (lf 1153035864151556122) (lf 9887652990688889487364)) (node (lf 103915460059301) (lf 1144040758115811430) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364581849158054887438) (lf 9372080998813587701818) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 141303419363537) (lf 103360737280056) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10256632912558071889926) (lf 131951999623280) (lf 140748494716964) (lf 10256632912558071889926)) (node (lf 8855234388183685070992) (lf 119857371365454) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609976533143) (lf 1080990361923141732) (lf 122609976533143) (lf 122609976533143)) (node (lf 16510681304) (lf 1130522267685158992) (lf 16510681304) (lf 16510681304))) (node (node (lf 12684894357) (lf 1144009971319816197) (lf 140750105313336) (lf 12684894357)) (node (lf 12685107373) (lf 9371909854331165917228) (lf 12685107373) (lf 12685107373)) (node (lf 122610177982622) (lf 1022413882368851988) (lf 122610177982622) (lf 122610177982622)) (node (lf 3211535) (lf 8559955861018387841038) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1171591) (lf 3457357) (lf 8191345242015231868948) (lf 1171591)) (node (lf 1384489) (lf 139646903238734) (lf 8560289170271767347292) (lf 1384489)) (node (lf 6107553867) (lf 9371909859828724056118) (lf 6107553867) (lf 6107553867)) (node (lf 2056363) (lf 1022408385884373028) (lf 2056363) (lf 2056363))) (node (node (lf 96217938927759) (lf 3449251) (lf 7969840204539308245024) (lf 96217938927759)) (node (lf 8707709976289488437388) (lf 819749700785061932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131955422757008) (lf 8855473095452583051340) (lf 131955422757008) (lf 131955422757008)) (node (lf 9445818463007429755056) (lf 124807186726972) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1253401) (lf 819749693805658119) (lf 91263626313766) (lf 1253401)) (node (lf 4094107669) (lf 131951999451236) (lf 4094107669) (lf 4094107669)) (node (lf 14564384921) (lf 1022401787203895308) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050138345532) (lf 1044959922616074328) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88521357615247) (lf 1035927978913873974) (lf 140752387293240) (lf 88521357615247)) (node (lf 17248526497) (lf 7527091332868290822190) (lf 17248526497) (lf 17248526497)) (node (lf 1585318751787155488) (lf 140752723279892) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3326231) (lf 8191102044336818536462) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1106053) (lf 3293529) (lf 999881586957025302) (lf 1106053)) (node (lf 15637815465) (lf 1144031962157006934) (lf 15637815465) (lf 15637815465)) (node (lf 51132727140365) (lf 918836583800078394) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175177901) (lf 140752723410980) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436088337) (lf 3539327) (lf 8117504229121800667168) (lf 5436088337)) (node (lf 91277957943850287122169870) (lf 95668115636270) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698569875) (lf 138546787418190) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 1044959920737026108) (lf 2056419) (lf 2056419))) (node (node (lf 14563942553) (lf 1080958476085460999) (lf 8191291208715307974694) (lf 14563942553)) (node (lf 135801968320663) (lf 6863008545114027376684) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224362949183415074970) (lf 1022439170599796748) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153061709118554334) (lf 8191020978444014092300) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 158331889188880) (lf 963872583899070522) (lf 1153040264479834172) (lf 158331889188880)) (node (lf 1613893) (lf 9371783754641110941742) (lf 1613893) (lf 1613893)) (node (lf 108202919607636519910162470) (lf 1044959918186889238) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3326247) (lf 7674728318260832927758) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 8191075026037589147668) (lf 1138821)) (node (lf 6778363941) (lf 1035940071326973957) (lf 140752387293246) (lf 6778363941)) (node (lf 1035937878814244998) (lf 9298194936729743179822) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175145191) (lf 1022408385615937568) (lf 16175145191) (lf 16175145191))) (node (node (lf 5033271307) (lf 3539301) (lf 8191093043734633545754) (lf 5033271307)) (node (lf 26941055082509) (lf 131950455947364) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 8855419042361449857082) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 1022431476434206768) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 112160790339660) (lf 8560081973902582349860) (lf 12013723795)) (node (lf 11216124826914795094032) (lf 1080966175754420282) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 47834326425623) (lf 9372026971011221946454) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783975) (lf 1044959921273897028) (lf 17114783975) (lf 17114783975))) (node (node (lf 8043618172539877081226) (lf 981880385204600878) (lf 8117504237917893689392) (lf 8043618172539877081226)) (node (lf 1126003273486450842) (lf 9298077842039919706156) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6376054863) (lf 1022439170734014478) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 140746884104204) (lf 3211529) (lf 3211529)))) (node (node (node (lf 172037) (lf 3227973) (lf 1153024868632461332) (lf 172037)) (node (lf 100617059377319) (lf 126450682937349) (lf 8117540284307098763344) (lf 100617059377319)) (node (lf 14027399367) (lf 918834386253217846) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 1130517866417356832) (lf 1958125) (lf 1958125))) (node (node (lf 11610988683) (lf 3375473) (lf 1153011675298037792) (lf 11610988683)) (node (lf 130304007577765) (lf 1135039056419192944) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465229) (lf 1035940071326990412) (lf 5436465229) (lf 5436465229)) (node (lf 141303419347153) (lf 124807723647032) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 100615985504407) (lf 138549069389948) (lf 8191246171619522560036) (lf 100615985504407)) (node (lf 3959873587) (lf 138549069316174) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 1144046255204073572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1040507) (lf 999913473130086480) (lf 1040507) (lf 1040507))) (node (node (lf 14832607393) (lf 837769590141796359) (lf 936856480001851448) (lf 14832607393)) (node (lf 2072765) (lf 9298140892434703007788) (lf 2072765) (lf 2072765)) (node (lf 6376104025) (lf 137998641905684) (lf 6376104025) (lf 6376104025)) (node (lf 3326223) (lf 1153003977508569102) (lf 3326223) (lf 3326223)))) (node (node (node (lf 139271) (lf 3440975) (lf 693636810148102166) (lf 139271)) (node (lf 7046766631) (lf 981902372551442439) (lf 7046766631) (lf 7046766631)) (node (lf 14698520779) (lf 9298140897932261146678) (lf 14698520779) (lf 14698520779)) (node (lf 7584194661) (lf 1022420480512458788) (lf 7584194661) (lf 7584194661))) (node (node (lf 783705509597364358) (lf 3391869) (lf 936836688792502304) (lf 783705509597364358)) (node (lf 26941189349391) (lf 981879287370694700) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107619411) (lf 9372026965513663807564) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 1022425979681292348) (lf 958547) (lf 958547))) (node (node (lf 5972893719) (lf 918828887084204039) (lf 140748628885542) (lf 5972893719)) (node (lf 7852040213) (lf 1135033560538775654) (lf 7852040213) (lf 7852040213)) (node (lf 52233044189211) (lf 1022408384273760268) (lf 52233044189211) (lf 52233044189211)) (node (lf 1153060609606779068) (lf 1044959922884509788) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 122606352326799) (lf 1135007170581987382) (lf 990895278289043516) (lf 122606352326799)) (node (lf 17181409440) (lf 819750796404375598) (lf 17181409440) (lf 17181409440)) (node (lf 811043) (lf 1022407285433204758) (lf 811043) (lf 811043)) (node (lf 3277083) (lf 1153018271159943182) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1646727) (lf 3440987) (lf 990874387568115734) (lf 1646727)) (node (lf 3959791659) (lf 1035947769988956250) (lf 3959791659) (lf 3959791659)) (node (lf 100344827885064449117683724) (lf 8486421110491804434490) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135039063399170220) (lf 1022420480646676518) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 11879456911) (lf 8926117895) (lf 8191327234213792120864) (lf 11879456911)) (node (lf 97318524477583) (lf 1144009973467955246) (lf 97318524477583) (lf 97318524477583)) (node (lf 14161584277) (lf 1144040757645852750) (lf 14161584277) (lf 14161584277)) (node (lf 1859763) (lf 124807857881150) (lf 1859763) (lf 1859763))) (node (node (lf 1270046982567772170) (lf 1144008871808172039) (lf 8560289140584953397286) (lf 1270046982567772170)) (node (lf 1107986125593821334) (lf 8043600165833586163756) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8389369947) (lf 1022398488803180558) (lf 8389369947) (lf 8389369947)) (node (lf 17249067261) (lf 8191075021639542636556) (lf 17249067261) (lf 17249067261))) (node (node (lf 10805829777) (lf 102263641899066) (lf 1153043563014766652) (lf 10805829777)) (node (lf 11953940561512599404548) (lf 9371864819434403758126) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407143297191) (lf 1022407285701640218) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457325) (lf 1153030365788028942) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3309881) (lf 1153011674492731412) (lf 1204359)) (node (lf 92370051022980) (lf 1080976068271767559) (lf 8191291225207982391364) (lf 92370051022980)) (node (lf 1646665) (lf 9372080992216517935150) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 137999447162912) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624254603) (lf 3178857) (lf 1153018271965249562) (lf 13624254603)) (node (lf 59927477723149) (lf 1080990361923141637) (lf 59927477723149) (lf 59927477723149)) (node (lf 8707854109071898083468) (lf 1080966172667314234) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856913457) (lf 1022438073504071728) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1220629) (lf 117658348478550) (lf 140748494667812) (lf 1220629)) (node (lf 11879702697) (lf 963882481047224396) (lf 11879702697) (lf 11879702697)) (node (lf 103367511432038939215151126) (lf 1135026961187111002) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 1022435875957178438) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832378011) (lf 1035923580733145134) (lf 8191327243009885143088) (lf 14832378011)) (node (lf 1548349) (lf 1035922479140945964) (lf 1548349) (lf 1548349)) (node (lf 69825364451415) (lf 140752723230734) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326217) (lf 8191291194421656813580) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1220741) (lf 3162439) (lf 7674728321559367811092) (lf 1220741)) (node (lf 127005338427555) (lf 131950321729614) (lf 1153042464845299792) (lf 127005338427555)) (node (lf 14564270277) (lf 981884780365332534) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 1022438072430329888) (lf 1941675) (lf 1941675))) (node (node (lf 13758734477) (lf 3482023) (lf 8117360113933724549152) (lf 13758734477)) (node (lf 130304812884133) (lf 1144046255673950320) (lf 130304812884133) (lf 130304812884133)) (node (lf 7583965261) (lf 8486466156383682871372) (lf 7583965261) (lf 7583965261)) (node (lf 141303419314353) (lf 124809065988152) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 118208171532435) (lf 139648581017726) (lf 8191327236412815376420) (lf 118208171532435)) (node (lf 12550824099) (lf 1135024764445753430) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 9372081023002843512934) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 1044959922079203408) (lf 2089211) (lf 2089211))) (node (node (lf 14832607373) (lf 100064618463286) (lf 990906273405468728) (lf 14832607373)) (node (lf 69823216705583) (lf 1135001672419672108) (lf 69823216705583) (lf 69823216705583)) (node (lf 6376071201) (lf 936830092997951508) (lf 6376071201) (lf 6376071201)) (node (lf 3277077) (lf 8117288046444081840142) (lf 3277077) (lf 3277077)))) (node (node (node (lf 204805) (lf 3211601) (lf 1153009475603660822) (lf 204805)) (node (lf 3825606697) (lf 1035945568885194757) (lf 3825606697) (lf 3825606697)) (node (lf 981896882577490058) (lf 1135007169977810998) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8389501029) (lf 936838889090973732) (lf 8389501029) (lf 8389501029))) (node (node (lf 1140973581) (lf 3506557) (lf 140748226281504) (lf 1140973581)) (node (lf 34637904994319) (lf 1135001674701570092) (lf 34637904994319) (lf 34637904994319)) (node (lf 1761491) (lf 1080981565829988430) (lf 1761491) (lf 1761491)) (node (lf 974899) (lf 972880880249536572) (lf 974899) (lf 974899))) (node (node (lf 3825475609) (lf 981879285692973100) (lf 1153024869840420902) (lf 3825475609)) (node (lf 34638441930791) (lf 1144052854421438588) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584825608357357961242) (lf 1022420478901846028) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902529118) (lf 1130531064717836382) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 122606218043535) (lf 1144014369366392839) (lf 8191246184813662093372) (lf 122606218043535)) (node (lf 1597507) (lf 7527109347266800336942) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 846759199962005526) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277089) (lf 140747018272782) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646725) (lf 3318163) (lf 8191246163922941165590) (lf 1646725)) (node (lf 11611234467) (lf 1135026961187028997) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082885) (lf 981886979388588090) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211023) (lf 1022431475763118118) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940557) (lf 138547391594503) (lf 8560289137286418513952) (lf 14026940557)) (node (lf 792729753094504590) (lf 963870386419318838) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14832672917) (lf 981902373222563926) (lf 14832672917) (lf 14832672917)) (node (lf 1024117) (lf 124809334456382) (lf 1024117) (lf 1024117))) (node (node (lf 10671579283) (lf 819750798753185838) (lf 1044931877552980016) (lf 10671579283)) (node (lf 3825655833) (lf 9371765739143089799212) (lf 3825655833) (lf 3825655833)) (node (lf 16980353243) (lf 1022408384407977998) (lf 16980353243) (lf 16980353243)) (node (lf 17249050865) (lf 8191093036038052151308) (lf 17249050865) (lf 17249050865))) (node (node (lf 2617548835) (lf 1135009369605242938) (lf 999907975236206654) (lf 2617548835)) (node (lf 918844288368394372) (lf 1135002771931119662) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8781695141208057757862) (lf 1022424877887946778) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440943) (lf 1153035863346249742) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 548871) (lf 3260721) (lf 1153042460416114702) (lf 548871)) (node (lf 11476983971) (lf 1144016568994218042) (lf 140751447654462) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 8855419035764380090414) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 1130522264061280282) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1646745) (lf 3490145) (lf 1153040261929697302) (lf 1646745)) (node (lf 11745452171) (lf 1144034161046044762) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 1144016568389845050) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 140752723427366) (lf 8523735119) (lf 8523735119))) (node (node (lf 1543675923) (lf 95668115193863) (lf 7674593222366639472676) (lf 1543675923)) (node (lf 1071952929991475342) (lf 1135007172259708982) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 120960776175764) (lf 1080981565830103126) (lf 120960776175764) (lf 120960776175764)) (node (lf 7986798679) (lf 1022425980218163268) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698111123) (lf 918829990421299246) (lf 999895880608235568) (lf 14698111123)) (node (lf 34638576050203) (lf 837764095402262572) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810637) (lf 1022424877082640398) (lf 1810637) (lf 1810637)) (node (lf 3195139) (lf 1153018271025725452) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3522875) (lf 8191147083631627206676) (lf 1597579)) (node (lf 30239724199971) (lf 1144026464598868044) (lf 1153035867104346182) (lf 30239724199971)) (node (lf 5436416069) (lf 8486340043499488362550) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 137999447212064) (lf 893003) (lf 893003))) (node (node (lf 13624369291) (lf 3359083) (lf 8191246166121964421146) (lf 13624369291)) (node (lf 90673421238057828838834188) (lf 1135033558256893959) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232104501263) (lf 9371981919621785370682) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488242360368) (lf 140752723509296) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1253525) (lf 126454441230341) (lf 1153024869706203172) (lf 1253525)) (node (lf 16174686381) (lf 1135019266887614540) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415255) (lf 9298239996915272777818) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753999036632) (lf 140752723689542) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 14832328845) (lf 1135002772535476270) (lf 1153049059767681072) (lf 14832328845)) (node (lf 12685107373) (lf 963864884968865836) (lf 12685107373) (lf 12685107373)) (node (lf 140202699612319) (lf 1130491477332590612) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293453) (lf 1153043559793541132) (lf 3293453) (lf 3293453)))) (node (node (node (lf 188423) (lf 3342663) (lf 8560226080294565445652) (lf 188423)) (node (lf 8486322021408760414342) (lf 138546787237895) (lf 1153042465382170712) (lf 8486322021408760414342)) (node (lf 1663051) (lf 8043744286519220420662) (lf 1663051) (lf 1663051)) (node (lf 1859787) (lf 1130531060557086752) (lf 1859787) (lf 1859787))) (node (node (lf 81605370723237347941498886) (lf 3506547) (lf 999887084515164192) (lf 81605370723237347941498886)) (node (lf 8707655931444491223180) (lf 1144052852273938439) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131955422757064) (lf 9371927886321861476428) (lf 131955422757064) (lf 131955422757064)) (node (lf 8892402629997261095088) (lf 127558583386168) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7896026202252887867526) (lf 783720902222528556) (lf 8117360117232259432486) (lf 7896026202252887867526)) (node (lf 4094058517) (lf 1135026963469008986) (lf 4094058517) (lf 4094058517)) (node (lf 1777879) (lf 1022395190134030348) (lf 1777879) (lf 1777879)) (node (lf 14020088513050675347548) (lf 1022438076188426328) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 990895282450497676) (lf 100064484425782) (lf 999920069864292408) (lf 990895282450497676)) (node (lf 1432213954964668462) (lf 9298239971626505338924) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 5973352481) (lf 1022439171136667668) (lf 5973352481) (lf 5973352481)) (node (lf 3227927) (lf 1153011674090078222) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598041) (lf 3211609) (lf 8191147084731138834454) (lf 598041)) (node (lf 15637749927) (lf 1135024762768031830) (lf 15637749927) (lf 15637749927)) (node (lf 51132458688525) (lf 9298239977124063477814) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315497005) (lf 1022439172210409508) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473613) (lf 3441023) (lf 8560181050895361425440) (lf 3288473613)) (node (lf 91276186993368266130636814) (lf 95668115456046) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430134467) (lf 1135026961187029070) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 1022439173821022268) (lf 2023651) (lf 2023651))) (node (node (lf 14563877015) (lf 1035922481221517356) (lf 8191246172719034187814) (lf 14563877015)) (node (lf 93696104730989123407855638) (lf 8855220876281263800364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 1130517865075179532) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099734106334) (lf 1152999579327774732) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 999887088878010510) (lf 102259816349703) (lf 1153035866433257532) (lf 999887088878010510)) (node (lf 13624729795) (lf 8486340039101441851438) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 1022438071759241238) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227943) (lf 999877188910563342) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286739) (lf 3473717) (lf 6936651393026784149524) (lf 286739)) (node (lf 1351717) (lf 981896878013235276) (lf 999920069864292414) (lf 1351717)) (node (lf 127008023060679) (lf 1080959575597547566) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282128667113555558440) (lf 140752723329050) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1006739467) (lf 3424613) (lf 1153043560464629782) (lf 1006739467)) (node (lf 1417261) (lf 126452763508836) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 9298122885732774887482) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734831) (lf 124806381420592) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403094675) (lf 102265185673274) (lf 6936768495413189017636) (lf 10403094675)) (node (lf 62125695672337) (lf 981886983952089146) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232775721031) (lf 9298194958719975735382) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023655) (lf 1022438074846249028) (lf 2023655) (lf 2023655))) (node (node (lf 102815008776339) (lf 963865986695086126) (lf 8191246178216592326704) (lf 102815008776339)) (node (lf 94905178115550791936065562) (lf 7896125292435443646508) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6376087639) (lf 1130517865209397262) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 1153024868095590412) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 140747420925972) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 119855693643854) (lf 1153042464174211142) (lf 88859811120682653817520134)) (node (lf 7047094345) (lf 918834384776822838) (lf 7047094345) (lf 7047094345)) (node (lf 811083) (lf 1130512368859136032) (lf 811083) (lf 811083))) (node (node (lf 9887797105876965343236) (lf 3506539) (lf 8191345245313766752282) (lf 9887797105876965343236)) (node (lf 95119232770189) (lf 1144040757645852679) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465358) (lf 963882476215320652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507191877809) (lf 124807186710584) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10256777027746147745798) (lf 131951999451143) (lf 7674728330355460833316) (lf 10256777027746147745798)) (node (lf 1466419) (lf 10604019790) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 1135033558256894052) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753999036632) (lf 990906273875329104) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 14832378005) (lf 1144009971790233646) (lf 120952453578808) (lf 14832378005)) (node (lf 16980091067) (lf 981879283478380588) (lf 16980091067) (lf 16980091067)) (node (lf 1144036915530088606) (lf 124804502323220) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3244303) (lf 1153002877996924942) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1237127) (lf 3490125) (lf 1153042460818767892) (lf 1237127)) (node (lf 2751782949) (lf 139646433083399) (lf 1153043565162250332) (lf 2751782949)) (node (lf 6107521091) (lf 981884781036519478) (lf 6107521091) (lf 6107521091)) (node (lf 1663147) (lf 1022413883442593828) (lf 1663147) (lf 1663147))) (node (node (lf 96217938911371) (lf 3187075) (lf 8117414157129253093408) (lf 96217938911371)) (node (lf 1433647) (lf 837764099294576684) (lf 1433647) (lf 1433647)) (node (lf 131955422724240) (lf 9298194953222417596492) (lf 131955422724240) (lf 131955422724240)) (node (lf 974965) (lf 882808887701962812) (lf 974965) (lf 974965))) (node (node (lf 1677910037) (lf 837764097616855084) (lf 990883183661088806) (lf 1677910037)) (node (lf 3825508373) (lf 138549069316196) (lf 3825508373) (lf 3825508373)) (node (lf 1777865) (lf 1022405085738827788) (lf 1777865) (lf 1777865)) (node (lf 114852565098911132447113276) (lf 140752723837016) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 122606352326811) (lf 1080963975053443126) (lf 882808885621538876) (lf 122606352326811)) (node (lf 17248428193) (lf 819750794927980590) (lf 17248428193) (lf 17248428193)) (node (lf 827491) (lf 1022401787874983958) (lf 827491) (lf 827491)) (node (lf 3162395) (lf 1153012773601722382) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1187975) (lf 3342681) (lf 140747555143702) (lf 1187975)) (node (lf 1044931881915957412) (lf 119855693725786) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 51132458639373) (lf 7896125300132025040954) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484301) (lf 1022413883576811558) (lf 16980484301) (lf 16980484301))) (node (node (lf 5436219409) (lf 95666437472263) (lf 8191291205416773091360) (lf 5436219409)) (node (lf 91277957943850287122137102) (lf 1035923582410866734) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832836819) (lf 139646433263694) (lf 14832836819) (lf 14832836819)) (node (lf 2056403) (lf 140750105632828) (lf 2056403) (lf 2056403))) (node (node (lf 972865490711134356) (lf 1135001673023848492) (lf 1153035864956862502) (lf 972865490711134356)) (node (lf 100617260679318) (lf 7527091331768779194412) (lf 100617260679318) (lf 100617260679318)) (node (lf 9224371956382669815962) (lf 1130525561656688652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1148555360443678942) (lf 8191029985643268849676) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10805829777) (lf 981886982274367546) (lf 8191345264005464424508) (lf 10805829777)) (node (lf 55530505183301) (lf 7896125293534955274286) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563297027211302) (lf 140752723296278) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375405) (lf 8191237152325639897102) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3211577) (lf 7231862348601457147924) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1035940073407561804) (lf 140753058463806) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 9371981913024715604014) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 1022413883174158368) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812062219) (lf 3408231) (lf 6936723453919357091866) (lf 1812062219)) (node (lf 33538393350157) (lf 138547391594596) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707800064226900869260) (lf 9298140900131284402234) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718383) (lf 936845487771353136) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 10604290126) (lf 1153018272636338212) (lf 14161207443)) (node (lf 11216124826914660876304) (lf 1135009371282964538) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232641372183) (lf 9372081014206750490710) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783959) (lf 140752723673156) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805797013) (lf 981880385338818606) (lf 8191291214212866113584) (lf 10805797013)) (node (lf 1126003273486385306) (lf 9371864818334892130348) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8523604055) (lf 1130525561790906382) (lf 8523604055) (lf 8523604055)) (node (lf 3227913) (lf 8191237151226128269324) (lf 3227913) (lf 3227913)))) (node (node (node (lf 303109) (lf 3260741) (lf 936830091722735636) (lf 303109)) (node (lf 127005338443943) (lf 126452763508814) (lf 8191327260602071187536) (lf 127005338443943)) (node (lf 14564270279) (lf 8486421108292781178934) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 972865487086747680) (lf 1941731) (lf 1941731))) (node (node (lf 13758472331) (lf 3408241) (lf 8191102054232423186464) (lf 13758472331)) (node (lf 103915728511117) (lf 1135039055815114759) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434573) (lf 1135019264605536332) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419347121) (lf 138001997414456) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 118208171548823) (lf 138549069316103) (lf 8117504231320823922724) (lf 118208171548823)) (node (lf 12550856883) (lf 139648580960334) (lf 12550856883) (lf 12550856883)) (node (lf 9076770979996205891734) (lf 1144052852273938532) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007707) (lf 1022439175163199568) (lf 1007707) (lf 1007707))) (node (node (lf 12684796045) (lf 918834388467810358) (lf 999906875724562488) (lf 12684796045)) (node (lf 16980091053) (lf 9371927868729675431980) (lf 16980091053) (lf 16980091053)) (node (lf 6376104017) (lf 1022424877485293588) (lf 6376104017) (lf 6376104017)) (node (lf 3178773) (lf 1153006176531857422) (lf 3178773) (lf 3178773)))) (node (node (node (lf 204807) (lf 3457359) (lf 8191048005539336503318) (lf 204807)) (node (lf 3288670245) (lf 981902375571374166) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 9371927874227233570870) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 124805576114212) (lf 8389533805) (lf 8389533805))) (node (node (lf 783713206245908614) (lf 3416479) (lf 972865486348337184) (lf 783713206245908614)) (node (lf 34637904994343) (lf 94568604008492) (lf 34637904994343) (lf 34637904994343)) (node (lf 5839151123) (lf 9372081008709192351820) (lf 5839151123) (lf 5839151123)) (node (lf 958515) (lf 936852083230507068) (lf 958515) (lf 958515))) (node (node (lf 2214797333) (lf 94566926106668) (lf 846767993571999782) (lf 2214797333)) (node (lf 11363716799950966112292) (lf 1144040759793533030) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 52232909840411) (lf 1022413881831981068) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445872513899808129212) (lf 140752723869788) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 87421577519247) (lf 1135007170716205110) (lf 999902477678002236) (lf 87421577519247)) (node (lf 140750106263712) (lf 8486322024702932336686) (lf 140750106263712) (lf 140750106263712)) (node (lf 1892579) (lf 1022408384944848918) (lf 1892579) (lf 1892579)) (node (lf 3178785) (lf 936826793187803150) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1187973) (lf 3473755) (lf 999881586957074454) (lf 1187973)) (node (lf 3959808043) (lf 1035947770123173978) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939109294114947084) (lf 8855355991966666555450) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 124805710331942) (lf 1957999) (lf 1957999))) (node (node (lf 14026940559) (lf 126452897726469) (lf 1153040262600785952) (lf 14026940559)) (node (lf 131403519221903) (lf 837769596852715574) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832836805) (lf 1135039055815114830) (lf 14832836805) (lf 14832836805)) (node (lf 1728691) (lf 114355853721662) (lf 1728691) (lf 1728691))) (node (node (lf 1270064574753816586) (lf 1144008872412823596) (lf 1153043561538371622) (lf 1270064574753816586)) (node (lf 135252212498582) (lf 819749696892747820) (lf 135252212498582) (lf 135252212498582)) (node (lf 68725718605901) (lf 1022399588314824718) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249067249) (lf 1153009474932572172) (lf 17249067249) (lf 17249067249))) (node (node (lf 1319065) (lf 1080966174076698682) (lf 1153049060572987452) (lf 1319065)) (node (lf 11953940561512800755716) (lf 981880382318821422) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805189808295) (lf 1022408385213284378) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522861) (lf 7969930266636251168782) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 747678906165018644) (lf 1335431)) (node (lf 94569074278532) (lf 1135019265209892940) (lf 8191327254005001420868) (lf 94569074278532)) (node (lf 4899528773) (lf 7527109351664846848054) (lf 4899528773) (lf 4899528773)) (node (lf 16175145161) (lf 846764697520144416) (lf 16175145161) (lf 16175145161))) (node (node (lf 10403045515) (lf 3211625) (lf 999883785980280858) (lf 10403045515)) (node (lf 90671650296583557193433100) (lf 1080990363332509798) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232238784583) (lf 1135009369001066554) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129454063665) (lf 1022439173015715888) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1243006692703223812) (lf 119857371365383) (lf 7231970443788607258660) (lf 1243006692703223812)) (node (lf 11879702673) (lf 981896879556739148) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748119) (lf 1144034160576069722) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 1022438074980466758) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094669) (lf 1035923580867362862) (lf 1153040263674527792) (lf 10403094669)) (node (lf 4094124077) (lf 1080958476085739564) (lf 4094124077) (lf 4094124077)) (node (lf 69825364451407) (lf 140747018821646) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178765) (lf 8117540246923703418892) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1351813) (lf 3211591) (lf 1153029266679037972) (lf 1351813)) (node (lf 127005875298467) (lf 131948912164871) (lf 8560289163674697580624) (lf 127005875298467)) (node (lf 15638012101) (lf 100062269653046) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 1130524463487221792) (lf 1958115) (lf 1958115))) (node (node (lf 7527046280383705464964) (lf 3359091) (lf 8191147090228696973344) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 1144046255204073479) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418129) (lf 8855401037858544992332) (lf 62127843418129) (lf 62127843418129)) (node (lf 132506789224625) (lf 138003205521464) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118209782145171) (lf 139648580960263) (lf 8191345250811324891172) (lf 118209782145171)) (node (lf 12550824083) (lf 1144031963700510806) (lf 12550824083) (lf 12550824083)) (node (lf 5973401673) (lf 9372081028500401651824) (lf 5973401673) (lf 5973401673)) (node (lf 2056411) (lf 1130531063778312272) (lf 2056411) (lf 2056411))) (node (node (lf 846764701211852940) (lf 963870384741597238) (lf 999913472794427448) (lf 846764701211852940)) (node (lf 69823216672815) (lf 1144008871808630828) (lf 69823216672815) (lf 69823216672815)) (node (lf 6376005665) (lf 1022431474555158548) (lf 6376005665) (lf 6376005665)) (node (lf 3293461) (lf 1153009475066789902) (lf 3293461) (lf 3293461)))) (node (node (node (lf 204817) (lf 3244369) (lf 8191093041535610290198) (lf 204817)) (node (lf 7046832169) (lf 1035945570965700694) (lf 7046832169) (lf 7046832169)) (node (lf 1679437) (lf 1144014369366769718) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 1022431475628900388) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731791) (lf 3539325) (lf 7305793446681575456800) (lf 2214731791)) (node (lf 61027123601455) (lf 1144008873956327468) (lf 61027123601455) (lf 61027123601455)) (node (lf 1794259) (lf 1135024762163740750) (lf 1794259) (lf 1794259)) (node (lf 811091) (lf 1022435875286089788) (lf 811091) (lf 811091))) (node (node (lf 5972959257) (lf 94566926286892) (lf 990883183661137958) (lf 5972959257)) (node (lf 34638441930775) (lf 6715398563727063498796) (lf 34638441930775) (lf 34638441930775)) (node (lf 104576584825608357357895706) (lf 124803965501452) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544902529086) (lf 140752723886174) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 720663361889681550) (lf 1144014369970962486) (lf 1153030368875036732) (lf 720663361889681550)) (node (lf 4765294659) (lf 837765193437495342) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 1022424877619511318) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522851) (lf 1153024868229808142) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1253521) (lf 3375457) (lf 1153030366324899862) (lf 1253521)) (node (lf 12550774955) (lf 1135026961791287386) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 102261292908602) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 1022438072832983078) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879587985) (lf 139646903238663) (lf 1153043561135718432) (lf 11879587985)) (node (lf 1071953480082866342) (lf 981884784928833590) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 120960776290500) (lf 8486484176279750525014) (lf 120960776290500) (lf 120960776290500)) (node (lf 958565) (lf 124809468690494) (lf 958565) (lf 958565))) (node (node (lf 10671579275) (lf 837765192095219717) (lf 140749299974192) (lf 10671579275)) (node (lf 1405154423445192728) (lf 7527109346167288709164) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1810651) (lf 1022413881966198798) (lf 1810651) (lf 1810651)) (node (lf 2105597) (lf 1153011673955860492) (lf 2105597) (lf 2105597))) (node (node (lf 87650737709102135901454371) (lf 1135009369739460666) (lf 140750776483902) (lf 87650737709102135901454371)) (node (lf 1630279) (lf 1144009971320078382) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 1022425977399590938) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457327) (lf 8117540248023215046670) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p37860 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21464718850a5eb174497a538587524d7a9c1c7010d021d729c0c6470de615b29bfc4050bd14c664399318a6fb03d4069537b8c0a1a8a9bcc6690f021d4a991c43f0115498622a84df0af615b292fc74124be0e64930833d067e4c8a9bbc7410ea94dd60ba87d70f9f233c3e753738fba4b6696c806aa4bf1d0432782890516497a9b8c7db1033232c40c535b87524d6a454c8a911ae214a436c86d103b21f440e536f89aa14729b6c13501154dae33586c2a6ab19ec9aa53698cf61d72456c8ad0c654d9e34882fea6cb1c5c3b353218e821bdc19e833f264215ba3c6c78d11a94d8e25b86a4a6c30cdc98153098e6e112c33193088f231e444698748a6bf1d041428396a6bb0a1432853558e6e21cc9aa9318a6b706049a253578ce64d5a9acc27f075a4d5e05e82c8a6ab21c43ae87910d9e234c3a3535391c621c298cc7370abe157431593188ec71cd43b153519102172a9a7c5890ea94d363438762a6971a3c3b648878e0a1d82439c73311c223943c8878d11a621cc9a5478f8f1e221a9a5c55f0aba189c36a8746a693044c0a553478cf61c143ae530d8e824c329a2c741066e0e5299bc665266e1d729a1c4e109c600ba9a0c7410edd4cfe3a0839aa67b1d040c993148a731c7c0a083788a6714e43748532a6771a2439a8705077e1d7a99cc7350e8e4c0439a87010d021d7a2f7c5d10bdd4cde980874ca66b175c2ed8244a4db49b43ae48a78f22229c31953338e9e4cc631988d311c6229a43cc78f10f14cbe332932d8aea4ca21c9c74107254cae33185772653167c39a93270e8e234c3c8887111c24a32993c59f089a1a1c39a86cf0daa1d74266855aa64b235c439532388b64c8622c802ea63f115c229802e899b1334439531d89721a9298dd2fb11cd4c6636d875ca62f17642ed802ea62b13942d2856ea6271c0c2d0875c909b22f442653118d464c3e46a88d7116d4c3619b8392a617499c45a530991ca1e3443988e10f22234c2bb87470daa156a983c67b260b1cd43af53038e3e05041b95301a5c223823fdc5d10c6622a43c687fb112e239417885ef094e1d9297fc6f70a754bf63fe92fb919a226297cc27705d14bde139830b05d149ae9358632a5eb10142f74863913622f443152f38c6621dc45e88aca5e30ec416252ef817a0b2a976c33507114bae31486310d4a0b5425752e989ca1c7c2d281410a751d7639a875ca5cf12cc35052e58ab611dc43888e310914b8e43892e191c6234a3ffc8bd0ffd4b7e06c80d7004601fc0a252dd80a2090c34a92aca5b71c4c396481b86fe01ac40d92d991661e6296bc3e308294b56020809d090202fa969c03f04c6080410e52d18f724b3e46887d882f713942b4417982f600240bc52cd81ca07b2965c003000a05d2964c1430e3e051292dc71d24b54b1e21a84caa58b17cc21c92b2a587175c2fa8650a57f014c95f52c180a209ec13e8244a1cf17641fe50e384ca098c16250dfa1be439c20f90e2a1bf109421590dea57f0f9c20952bd8e8209fc32852bb801a00041f852b380a24aca2b2c5650ca14ae613d8673256f115432852b591a2200a959c247005a105a958c435099d4abe029843901154ab613180510402091a955c05104ca092241ec8cf10794aa639e870d254f1a5c3b452a58886022a951c19324e14a8642786330f1e22ba94fc7110a9614c294ec4e50e7e15bc22c8414a537238c40f52998e6a0cd43828391250e1d7a94bd28b0b9113363c688e4898f131c04184cca4bb12d42248476a39f49742b74f8ba39e3e2c23591d0a4f712d42e552718e8234b613f83a7072d31862e786ff0cc249ea410cb531a7634b494b8d391042234c3c8887111c231825e0c0c103c920865e092971a7234ec39a8b530dfa20841ce83a119461d040c09270a52f2f04947c3b70ce249f639d927c999b0fb427f4bc19782333469c8589251d4a563e388cb0f5d4a3e5e08ccd24de34e2944c71f0df149be1da9288a4cb0c241504d0d8e7618ec9374cf18e7e11542b64ccd9a761cd4666879111a64a0a666cd3b10e223846668d2d1a762d4c69c8c61a4ca1cd467886870eba1b6c3818705251e3434630929382824a460f881e2a51f05c40c18d210aea1572932c58d24ca34842ba8cf1251b1cd4343844d0eba1b6c2ad52658b1a1cd42d28d0d19e21c0c9474d2d8b3233c2666c3b51a76162439d88a716a6499469081830eb24a3466686670e761cd431d863d24c234b465185cf19e209d434384490c654a3e343875ca51b1cec94652658e7634ec9328ccd251b19bc3ac52658b26238443887350ae6112c2ad86db24c94a2e933887ea5131cec3bf8754a5071bf433283a50e9120863a4865d1a590e3639a838c87171cd4941879111a60e2c410878d11ca0e363b087630d9e18943a4438b87161b5c1c6528791ca4a1646b8820a5071cd440f88e107161b743b0528186660e2293fc5890ea149f62c48758a4f708542f15279896a17221c6c38d0c521d2293bc74124eb0ea41c952738e6a21c443987910f1a234c47287470c4a1d72938c27f072d49be1da8758a4db18cc472926b91ae22a2934c337067a091a933c8e311c149963ae868719e1498e3c788eaa4c315b437b8398a4bf15b492ec4eb09da00ba92dc5d70d2a0904300525987ce106a92bc7190edd49562be8566a4a7165422484050951) (ReplayFast.packedGroup 6 0x243e039801f04391fee7f39205094247f2397c04f00a20de2036d3d700f601b43fd872f11321854487910b203d1e463998790a03f407c39783211132180c3fd83d903e2248c33287330b9e1bec10a93e8a29b499c445501f8e5e0c84a0483d903e22402487c3210d220a1417f926924e924162e886850e124bf2408c2770fe91d2638983708e5f4f5c9fc87fb0e5e442c37e88110cca1d244cc89f3153209cc3fac3bd203d1d263fd93d70e5e442c40893f9042a1d243fa8981135e0eeca1347f5a71645323a4d3d70ff61cbc8858811042a1fd44c082750e9224123fac2150ff619949eb93f9221609cc8a687f5077a276c49e890f05420c24932c1f107b1243e2e786fd0fe6233444785e10c064fca3fac273042a243c3a4c6650dfa1ccc3a488db117a07c43fa926507b1453601f821522592046408940712bd204637e93f90e5e00ec0368017007e01ec32e914d06b6090ca108811128626044d7899d064e0b1c1dd868104e22382408c72f10224e2e1dc83bf1405453601d803f229a501246ad38b11a945362e793f90e5e00ec01f807b102245341de89db12e624f4389832727fa0b1c1ec94110c06193c9608aad06ee0dc4342814103a6072c37b8a6b0ade1cac543853d149a13549e993e2a80b50144a152fd845217aa8a6c03b007e50144a7510b807600fc1ce910107420e944a75101864e0b3280fc68911c31ccc47048c982b2206a408c72f007600fca0286fd0e66250c4a7895f250219743c8472f80da01ec00b807d00321cbc1219421007e00eca0f93f9285220441d2803d007e250c4b98967077e08a48818353203d2046036807b002e090ca15881122010ba697e82e8902301b403d8017048600f401f881113322a3c1df82292206407c1a7914c9023199410a83310dfa1c14036807b002e090c01f942710220d5c1ae910a9023173c399803d0082204441788df11921d3c371857109a61412880c03f135e2a645568215220150ae4a1897312ce0efc11483a922ad50a601f803b283e271c4bc894b0cba085413983a528520a844bc806d00f6005c121803f284e0b5c88554298e661fdc41788df2505509e01f912ca20308a41d49100a84b1bec32e94238e661d22a10c5d72831507e193827f058d1cbe389833706e20dcc99a82450c2a1a3439785f90a4a104aa0ec8bd0fe9506e8939035069e46b23a5c7330e954a0613b9280a833185438793faa82f5044111830905d1505610a9126a823185434686c4a5c313542ce855c91c31d2497088e090af22f442b481f8b3a1d723c8c791103d1feea0887faa8270d0437c541183e224d2a02c32728094fbe01d803f27dd1fee3fd832107b1503e13a839f25d922461ab880f912222f44075409807600fc18d827b058d1fee4d39409152e1fec30183d90dfe173c184832712de198413985e1111e23343f982a1073a0f52a06c2a12817223c46687f2a8132a5c10a896f280f0c9c01f803b280b0ec416654038c8a1b223fcc8e30ff1500610a8e54a7ff093c742439b85e60e6a9edc06b27b602ca9f7c27f27dd4ff601d803f0d8a191416353fb8d1a17ea3fdd3d70ff62b149fcc70d27ef1a3c3b447fb8ff629129faca7f220b137c2bf850490e321c4471887f0b911fee2cc87fb11331a4419086c48ff71a1c4d387fb27e62754382832711311fee54b896f0ff62a947e0c70f0e511fee03d806d002e1794122807d0032105433089a704e6005403b80d5007e4fcc4ea82150e021a1c39a83bf04523f0488284a50ff54fce3898728913300ec01f82cd073a0b1c39a827104fe27f41de876506662394942838890ab22644668854a7e30cdc1b853ef875a0b2a9f6c5470a614fae45e88908f57011446787ab01891e5e465879700d5217e42f806aa7d317843a493e7911e233446c47c3919e1f0a9f2c89b10ed4ad639f873d2569230646b88c10dc54f8e2028862a7c312842898a2aa7af1b949eb872a8f331e6403553bfa77e1f1a3dcc8d10f714ad62d593e08f431e8495a8316a7c34f4479153df87422e329eec06b015a4f6e9dd8794a7af151c39f873d27ad4f66083812ea7af16ac9eacf6127a31cf49e893d38b1e16442c98ce0a7a31cfc39e8d0599b234142ca8ce899b3165c2cc8cd8a79f059c0a153cd862a0dfc40c8804a79707b4967d2cf0f414f2620f881aa78f0efc5f553b598564ed46354813919a204a9e2c6ff1187233446186e290d3232c43453c3919e1eaa9e0c869277f232c3ed53a5a74a34ac67d859b1a2d4ef61dc8c6a90c71c1c28d88630bd14eee46887a0a74b4eec2ce93a4a777340c2d08ce6a77305b407f808aa76f0eec9dac3bd17b14ece080808aa763011c3e2812ea75f164c67e4a7194e229bc0454cdb8b3a167c66d47998f32047c45987bc90bf1e5c465885ea75b013418353ab95322a6c04553a981ee022a9d3c1d307b14e962cf8cdea7470cac194808aa7430c6c9cfc69106054e7627283e908254e6e1f483e309fd34b60c08d2ca7331cf438a86930ed14e5e39f857d0ea149fe39d927e90c32334430525589be4952454c67d096e18cc45484a8a72b222442c53938206022a413c82f104d226e45e889aa5db1ce41dd92ec91c3238440f875f8e6a1d7c36e8388a7234a6c469538f8d460c2417f538d89aa163c2ad538b91ae22029c4c3a9031a4d7a9c3c18d24e1)) (q (ReplayFast.packedGroup 6 0x50aa55c18d24bd52a622a9498a94f09d4199838ea94b09fc1c954a388aa16042b6485f90be130aa50c8e50f1a1d1aa4fc65d0df61d1aa4ec58b0eb1526e144828b2685526633980bd0931525e939855b0c4e18ac3a393010eb95256933855b0c561d72a49c60307fe17e2a48c4df09fd523e9809422a91b081410d548b831a0ea492f46758cea1942a44c3e30825521e2bc944d096a4f6e9ed88dca90b137427f40cb850e032c18150e9a1e243a42508fbea907099c12154818412090aa3fc58909fd51f608992c8a8f74c942ad547987e220b4035505da1ee43a4289905c8dc721e43715477813e0342a3ac54f0e5551ce13f8398a8e3154c2d6546f8c8a0e5aa36c303060a0a0c123546b8a36218443a546990121e52a33c2850725519604f80d8a8c71e544048314a8c320cc1f8545f876a4d3aa2ec7870f59516e04f937ca8b3027c0695457876a1d52a2ac31f063a022aa29c573089622c2a28c57b289f137c2b3537f8ae64dfa3b6c6970ed951362bc944b8cc61d1a466c4b511994e363318577271a51269718746a88703dc06b541f90ae21da9edc78f0b914f66337858b0ea14e3626a857726ff112c2ad533784d2088297bc44d0ab54bbe192832301154bae0898142862f1e544048316a5cb09b431152e18cba1d3a96fc27707214a7607a80d6a53309cc452528d87c6105a940c03327b522a622488a8a4d31a2c97552638e6e4b92929c733266d473e026944290c7174443151018e7e473a471c70726fd235e029929c91a3167c94648cf87764a62466c68324a5232e2e89262918f1cfc934439b8e820e6a462c739250122fe02393d8917b19b488048bb8cda507a459c73525c122c639b938c915f19fc97b48ad809e4b7a450c67325dd221e39a8886911b110426445ed8ba217b22efc5cf0bbd17a62e885e8842f00dc10b43f580720fd21f8c03907e10fce01c83f2816300cc05840ad806602b2057c033015d02ce01980b28263011c098412f808e04ba099c047026504b6023812c8187011406140c7808a031a062c0450189032602280c8845b0124116422f809208ba115c04904550fde01c83f6823f00d408f440980961022205c04b0815101e02584068ec31cd43b045eb8ba217aa3f8c8d70fe1222646b888c8fbf238c3ef478991661e2241bc8b3106d1fa645987e88f4b22cc3d248079166201a3d8c8b30f61210e45988429083232c4504835919620d23f3c8cb0fcd1f1e46587c68f77232c3dd482f919621020ffc82f03fd1fde41787f690cb2224432484f9112213a452c8bd1159223e45e88ba901b2334406483b919a223a416c82d1075228e41688a490df20b44374847905a211a43ec87d114520ae43e882a901321f440447eb90fa1faa3c3c8d10f0d20ce46888328fa323443e84785919e1e12414c8cf10511f8e46787e28dc7231c37148ab918a1b8a3efc8bf0dc518ce45886328f3b22bc319479b915618ca0ffc7df03fd01ae3ce806a8f2b1e6c03547938f2a01aa3c5c79300d5004e3c580128f131e2400947878f0e004a9a6c73526990e2639c838887231ce41c8438f8e720e3a3a3c7330e8d1d3e399874e8e9b1ccc3a647658e6a1d922afc7370abd158639b85608ab71cdc2ad455d8e6e15722f0c5cf0bc1178e2e785e2a86b014ca1a5433809a50ca9e7c04f279d4fe639e93f8a7ef1cf49fb537d809a4df29fdc5d727f54d663399358a73b014c9ce4d2d8e8234b29d0c27b27414d2e39e934aa6f31cec9bc53658e7a4d92964c04f25914b7613192dca69f1cec9a752d780a64b5a9a4c04f26914c4e3439312a62b1cfc98a417b8e7e05ea962c26725894a9e39e92a684870144121424580a20912123c051048d092e028824a882f014c20b441b80a6106a20ac0530829104e02984128833014c20c525980a649623b5c73d0ed51da639e87688edb1cf43b647678e7a1d9a3b7c73d0edd495e39e925684930144124456b8e7e15aa2b4c73f0ad115be39f856e8acf1cfc2b3456d8e7e15b292ac73f24a91d5639d8754841b176c10643eb8bb20faa06ac04d01a9036602680d88c03175c3004145809e05120a3c04f028d052e027814a8293013c0a440d7809a035a068c04d01a1034e02680d2817f00ec05f4143809e050a2ffc5d70bfd17f62eb85fc8bf7175c2fd45f98bae17e210dc03f0435088601f8220843b00fc10e421f807e087a1fec04107f90e563a08394872f1d041cb43998e820e62941c73325051d6639d87588eaf1cec3ab47538e761d4a3a8c73b0ea150de0269436a8631ccca1854298e6650a2930c73f24c1243e01f890ea81319b4a0453818e7e4e0299ac0512669439e02090e6a88f1de49545445852e0a4c7bf47858f0a004aa21c0d1014251060518650a87f105c2ec83e90df150f637c811b287113a627384e9005d50ee86991e70b8e47b2a1cc6490c8e02a498b52638d0217aa42cc7350d0e12bc3b2926310b150de07b9432a86b0f9c20a54338146034a180c04d00a20c02a0cc5d704825062a18c7370e72325aa17cb350b422cf2a16c661042a0a82a15c593168d50a639b87351a55509e0298532a80f112425a84aea80b154439553fd8e021c0c68753e98b32165c66f53e38e22151c395538b89ba140a97ec5990b26339a93ac1670e5549a626f86f8a2171c4c3108728a03f42cc80a834f218d) (q (ReplayFast.packedGroup 6 0x591e79885c31e5559162ed964384d608722aec58f09aa1572873d3d921cd590643e8794ac7f175c2ec8521082d58f616c8312ac774eec0565639890658de21d83fcac3700f4b0d56358dce1bd41b956339cd6372c1a78ec6ac6301ac41683f6ac5f10ec07e848709a158b62eb807500e6188ab15ce510bba3ad2a34c15f28d20c42b14d2d305fd589e07e84c8ac4b055c12a8212ac47386c708834f1b4958867908f490a2637a2b0fc31b0d8958761328244ac37043c04d9316ac33175cb0bc087010a188ab0ac4430d7e584608184ceaa9f062c0c3802ea87f165c6444da1808e36847da486d86fe21b42a1486b8c6a18f418148438a86210c4354da1809601247fa8fcf1b4217cc2fb8728841308241a04da180923f3c0258ff5009e36846ce954f06da0dac295804b1fea3684a3a943eaa9f01247e7804b1fea36846ce9611048e00a4104852b2a9e051ab09c1670a4a051ab08c04b1fea022404296112006149420b802b028d58460248fcf04ce14f4398560f82021322297c83710d514ae295852f0df1553e0438085082e4acc1f4836d2a9d5836100821aac17099413685feac130cdc38e8372ac0f0cf41448392a9071804a4185f8ac0b19cc16556038e1a57827c6cf8d224a0a548c0560187aa1b041e8525f831a160492f55ff81e651daafec6b90d5e1942afdc59915cd07a6027804d03d157e63bd934aa6431bdc99055f78c9e0a241459100abeb13542b055f38e0a4c12af8c4550acd57be3d887d4abdb1c4c1b955eb8e06135436655e98ac221e44759312abcf523c3ae55e389aa578a366c575292d1b2e36686350d95238e2e888e2abcb05940a255e38aea4b8e3a392e325ed57863bc8768abbf0cc438587deabbb168c3b755db91b6223c35053218ade116c990481f8e06207aa78c71329e1576622484a8a67b4cf40c9864f267d575e3c1861527e557563bf93d8a9e31d04a7855d3904e23b4982480381ce0c4405693bb10055746982862d0711573e38d85f8ab9b22944554893909e224aae5c26b0441572621f83fcab8f101498985a111d2215c25455c58aea4bdc43c88dd0e99218e2028862ab8719ec32c84bd0d41570613a8388ab7f180c18486a2ab7b080412155bb88aa11641fe55b987f20faaadbc889116d56d627f95b38dd21cb2ad8c6fd0742508a985d30b0eb956be0c69260ab5b12f42bc85c8ab574c2c35054818c3a520430055a98c4201b404555a7899e185420c4723822a045c39186f8ab4b051cad1c117022a1be2ad0c4070f6b211c3da559f850608f4acec69505fd566eac7878aab33059c2928144a98b18d43218496893b53143114495893a18ec24a5597903a1efaacac41f07be047cab583f0ab27179c1165591800602baac7c7c30259563601980e90f15562e24283fcab1317c420a421381ca00cc02381070f31004641987b900d2019408f801104260fcaac3c8470f995616025804720f9560e349876e86271e54404831292f726c44c183bb12f556062e3924aaaff0fc441687a8aafb13bc37c557b82061342007c12d001e08aaabcc70d0e5155deab5811eaaeb137c2bf9573830615a2a54c581295155c621c8418a8a31154a28556f8dd21402ab6c6350c861262a6fc67329bd55ae41687c0a4a31a7c92855698112020426747ab812e1eaaab3c4250f2d4bfe38f814125fe14e2ab2c71d0d2a09042fd55638c76193c162556188fe1234328437780a2058c086808b046a050a1b7c3770dd60dbaaafc70f0df1557627886f8aab7120c2645559913622aaaabc0f12a515556083811eaaa7081410e55518a4a5222aa7c36b0df15536a80811eaa97042408f55498a5a104aaa3c7c52a8b1ee408f5543820e550608f87b70f8622faa9fc36303fa08baa9cc08f2a7154f69dd87acaa771c5c3b45539818a54e43d647d3821605dc09787c70fa554e69dd80aeaa6f05dca9ac7cf0f3d54ce04c80f101a51d7e933929b0ebd54c637a86e706e954be982952da50e0e22a95c26904394c8e0209322aa53026405f55278b263002a92d1eb23c216fc86655238dba0e22a90c10b0259547e04b80c4aa3b1e5443e861289d313a429a528d88664a32a8dc2b304354ebe9d78d0aaa33161c2805517808200ec24b5515a516172a944c741066e4a22a89c27f072d5446980874caa1f0cdc142550d82ca0522a85c0f301ad54263448764aa0f12d465f550584b64b62a81c3a9072a0e5c37586450ed154063d287bc850b0a1499f54ffa5b221ac2a154fd84820de2a7dc113028953e636d862b0ab553de3b187610c4a53d63678746a9e7320c25a8c76a9e30cdc37c54ef842a1bfc2f054ed8c620e42a75c3a907a953a61d088c4a9cf0e9ca5254e58e324a9aa71c3390489538613d8302a9bf09ec32854dd81ca02caa6dc21506ad536632e86651775535e266855ea9ab1d1c9808760a9a71c6c37c462f8c5e156aa68c6fd298d533e3bc94cd8e1a1daaa65c099005d532634b876ea98f19943a354c58e1e1802a61c68917f549ce37e9273263153060b18142a5331a2c94c54bf85160e5aa5ec6fd0e9552ee05e867304f60c6416454b982964d2408a8394a6e74dcc0f654b78c9e0b22a5ac1670291455e1149156a4ab4954686c57d1a1952ce1fc84fea8df51bc3b754b187960bfaa57c4b5247551ce1d69472857b0af432854ad82ca) (ReplayFast.packedGroup 6 0x5ece1d2827306164a0ca1697b18fee237aa47d48f26095ebead8939129d15eb63028904ab830ccc1cf95c090db058443655a98c3e56a2aafc5d72abd528632b94a0af3f195cbcf486782b6219ab64c41f2d9157162c895c4a9031baca4048a98cb222a2931c44b24c5574e38295d28a5f108c29757ab82c20dfabbec4312ef95dce06e9772ae33038cb8c543f8b2650fa109c1510425571e34395c6af5310ec2644377807a0ddabd0c3352f4157ce33d95f2af13108cbc453b3809e4ecab8dc0e32e355af607196bcad87038cb6156b988565ae2b53c1552d4d5a4e07a9692af4f055c08f553981ba54e2ac9c2552b255e96389872a83ff17540ff578f82ce5e3aac5c4432b1554a60789528ae0f099cb83567f8c6e59faac4c4392b11238e34188e2aa9310d4aa4551b84d2546aa6cc65729b152ee1d894ba91971c0446548bf829e22fab4ac71327e1595607083152caa2002adec2632b79596e07a96949b4301146d0558381e2596aa4ec7152b0519be337949caf4710d4a1a52dd84024b7296bc43325ad574e1dd95d325d95e8613a83bb07115286a5095f2af3f523caf9579d876e1d5abcdc82711be1d2abccc4550b0215aabcbc3b526f15e5631286292a5d5e4e0c0935eaf2309a410d452f82aa0f7c28983f30a5e150abc7c527028d5e3621a841889eb13d437c578b83ae5162bc4c50f093e101abc3c1dd2885510607a80d52d2a5102bc2c00d018d5e0e14382fb28815e0607b81db83b65162bbfc10902b6047abbec2612ef705843cb5779807220d43cb800707e15dde96792ccaeeb4eecb91577388de54e2ad3c5212b4d5dc616c9690aedf122c264576d88be1322bb5c6350c8a0b12bb4c8070fb95d9e07b80d4a54b09b49525765820609b435f832caec704042685761890e0ff2bafc20304395d761f183fcaeb703dc26457598cd619429d9c16527655d5e38b93f6aeab06240c29316a39f0bcc07a91ceaea71124238530fa61e1a92ba8c6e90e555d3e2ec85d70de61b9c298974d886a1052ba5cb3f166e166c5a44305801204b217ec3050c8a0bf2ba4c67f05d95d1e4768762ae8b15ac2b684e50b655d0e19b94e6ae834c5c1f186f9067a00bab9fc33706e55cf619b9466a5174da494585ccae7703cca2c573989ca168c2b357378cae56c2b9ac277119d5cce8009237094248a2b98c87f24ce4c4ab97c5a70ed5551e0839546ae5b053caaa572b8a5a0512b94c77b27ed5c9e147821eae4b11b4b91c08f01ba02ba157c2af0ca15bde1ef96f6ae43127cb7b571f83fa08aab8ec43701155c6e04b96bcada70544b69571988da54e2b8bc1dd2a655c560ea9532ae27211c03557118d36131ab86c02b2e195c3e07b80d2859b1c84ad142c3858618f4166570d8a4a104ab85d587081555160b696b490cf150caa28866ae13102cb5683f2ae0f17cc12357058be610e420a5703886a104ab80c4390825594eb2981ecadff03cc06956fd890e1322b7dc0e908d602bab7cc091015d5bde2108406adeb15fcb79c4df0ad9598e0a98261025a0dfc40e87caaa8f053caa39662ade3037423584a32a715bbe0e594faaddb023c06e80c4add7568c0a256e9820e5b9a9b8c1ed26e20dfab73c11f2dcb1ee4b71c7d903d94fe63bb93f8adc310dc20956df88d20fc2b6ec27f26195b6e0eb96b6adb31c643b556d789be15a249ec941127a022aab3c04b2acd5b160ec96c4adab11bc05756d3808e4dcab68d5a32d45583e220960ead9f0f941fe56cd8882148420956cb8e221c3c20b56c980960f7ca3c56c782ae552ab62c5232d6d5b0e25180c4ad830b94061560d84c65832b5fc7db03d95af625080c4ad7702140a281490e26568a3ccc0350f315ae61ef85e708115ade0b394faad6b00ec07c808aaa531234a9456b388821342b58c7d302ee017c3ea87a5015d5abe20f83df080e0fc4b56c833107d0bce17982f70ca15aae0ec94faad530e0c1e056a78a2604ba154c0fd08fe027405f429f853e18a415456a5887217cca1a56a382ce148c0a25505806e055402384312a0914a6294811702895a8620c841b0106009c06a569f848a0094068569d89ba151c281569b829e550ab4cc4cf09925a5e335849aad2b028417980d4a91310cca4452a582064a92b49c2f5048a009406a5691812e030ab47c5e11112225ab46c69f062d5a2e6b285c71ad13bee77d85c71df15a2604f93169c0b38142e38e00acff1924b3f5687809e0144a985685809e044c98b817f02855a0eb328e511d5e0d4c6d7568181be3632b3fc2cb2cd60b22b3ec69f1c6559ee36084c6acf311ac07480b2acef053cb31c1070259597eb2f8f15084e3cf29ffd66327fe39aab3ac7bd023d59ce078809901a159c601f803b059559be072966d812202b2b35c5db2a5559a607780e11b19599e2c283fcaccb59946d9834b1b5159961a6834f1ca93b7e76c85c71dbd598e12d82551c99598601c80371cb1597e217842b1e11597607280ed1ac9596e04c80d4ac7b1a7cb1e563f886e58fa7a4cf491c7239042dd8e329e933d2479585bd1e6d3d262e385bf1e9158eeb1d87d8acb33cc434f8e9cacaf037496c5655a786030ab29d58f0fad59462ee8e28ac9f0544097564d906e1f22b25c04b008e378218bc0eb062d592670d85c31d81591e37386f30bae176420a85369e8f591c2e385c51e8d)))) (q (q (ReplayFast.packedGroup 6 0x4c94a76561f8cda1a44b0f59138b560782c88c6df26fd643e25e86590d49643633d86a0b21703949b959098cb22e52c83c68708b9641625c8cd2a4f7166493d55d9896a57625c8c5750af22e42bb4d76903d9640e2cc8cb0b20315fcb6b54d58b2615d4a6a58ff8092011c1b454eda9da1582c7ec1f10306070ac7dc2012c8560563319814b1df173c32f98eeb1f30ff428258f782e24982c7ac8a50ab2230ac79c1f1038563c6321849ab1df1ce4344827711495ffe0aa97feb1db1b7c2ac98eb8e7209d432d88a4b1d314f427f58e78b324d32c72c0eb26e5638e21e8504b1c310ec27f583fb1a2167cc1f58df84f60b12c6ec57f30a5636e29a871b25ad63662c9937eb1af14243e952798b3249e2c6ac59909721722c69c6690f022262c68c6870b3e1d92c64c6870b421d92c5bc689319162d619a83bb2f2a508cc5a98b6b19f18ec32186c4b19b1c6cc65c6950bf50aae15582b50ca163263438bfcaab31744aac8904b18f185c38d868d318b103c2fc58c382e25cd63449734b18305fc06781e4b17f05f409e81e2b17b02dc22b8498b1771934181589d80fe6272c5cc163028d62debca948eb16b234c316929b25d962ce13b98b0a9a7175ca6955cf8d2a573aba2c4550b025d12c57c66b07620c9cc5786c4b1630e249c8874eaf3f19ecbcf58af864e02f49ab88bd04fa590ac56c80d06ad545e3359516b0771604c1d58abafbe18029a0c3970c8a4d02c54c6570e8d629e03f832ca6b30c9c9ac58a586be471ac51c04f009a077a8abc3bf22ad534e27294d2b14309d4ae9589f873e574ac4ec13703e660f2c4dc3b50ead626622494938d42524c254462f91b2234c46193530c5d625ea259301262556fe14195beb12b0e94a47589388861322a50c67b29414cf639c827508bb112422e532183261694990933cb12315c4c2948b391661336266881ea817502ca16588f86120f62c46c21529de203e4078358aa5f0ef434482772a5d622e32783028eaf19a43c08756b1134a6c4455739abba190cb9c5887850e0c1ac42c68b0892229ac41c6910e7e19acc01588183ee0f62c09c44d302561fe38c987d8b5a1daac3dc3b130f30c9c1eb587786420bf29dfd3bf026561d632282c8b0e71604af858718cda0b1ac37c23b06e161b637b97fb08b215babded7bb2f7a159ac35c8d324ce4a6cae858698316116c2b752938b4a060c94958678cda0b22c28c3270cda4e8413d9850b0cb0ec4c1d57cf87525f3a2f7c6810bdd1fd61d182750cca1fd2c31c18d268b0ea49a2581d810a6072c30c21d05855eb62c097acaf370e84bcd57d784f60c64beb585f8caa2292b49c2652d25617607f985b84ca0cb2c2cd4d90e8d615e38c9728b0ab1c7c27281410b4a14d2bfdc3392ff5613ec2795dcb0a7060cc26584f8306613abe2c27b2f896146a9982c8b09f190cc2447738cd21dcc3a8584d8b4a05eac25c567035215bac24c4e50b4615baaeec7172bb95f1e0b197c6b08f1a24a4758458dd61dbac21c8dd28956106344930489db4e04276856ca7f71c749fd52b98e7e1a4495c583f899a4bdaae6c6612b990bc606082f0b07b079c0f1809f01a95e6ebcd88c4af6f1a44bdb583b817a0712bfec5d1089a5ff2c1cc1b51de14d7639e869726b960de2d4876aafcb169c0c997e4a6831c5c2d49340b06b060cbcc580388aa1604a51938109db13ac27698030ca1545e03e8041007601dcb4c9516b06360c45b95483afbe520ac19c1eb038160c6566982b16bd60bebf9849ab05b1a4c2fc52a1a5425d4abffd7ff025d4ec63c3814f276160ae38b86970b521dbac14c1eb037d609e13d94e12fa254cc10082c688e3213423858258ba21a0c22688a4b0471c741b858218c8e1be2be1c3392f8608ec10186432fa156fe11e95be90bb20cc42e581f807600f40e0581d828a0dcac0dcbbf0c0a2f12c0cc70f0bf1605e375872cb02b112445258138d162292c08c6032ac9603e02880530c011fa632782c6845708ac3f487c8b01b0224122580b889611da457c229115d60261008244897f12fc07286a5300f18ac23b5805807200cc23d57f78ba25fdaa09c02b005a504ac01c287050600bac00c4b72ea55ffe3c487c8a6db07940f180cd26d95ff634188a6aff70cec01757f990561f2abfbc70711855fd605a81c4afe718ec32782caafe300fc01d82c2afdf1a5c92b57ed88c21a92bf5c6590caa3322bf4c02b03294ade33592b6afcf03ec05f445d8cce22921f2c3e508b94d8e33e9362abef57dc9908398afcb4cfc322864f0ede1ba42b744918902124432855b7ab6e1a8a3efc7df11155f8e33f86a2afc31c3c2fd57df80a6104401757dd8c8615babedc6051a795f660b38144afaf0904ace54fd8e3a53f2beac0a701361262be9c04f009a079abe8c2ff26fa0c1abe7c18107295f36afb9321267d51ee40f84d50b3a51ec47257cb8cda1b22be4c24106e156fe34a82ff2b7e17eabe3c10d02895f16348831b0cda1b141628603041e5efabe1c28304760832be0d56524b610e49ce92bf0ad95efe32e86fb0bc115aebdd954f0ad215ac27697bd88b600babddc4eb08b2159abd6c455017a19cc24d42e984520ba4bd657b984e650b29c7c6952aca0904301938ea82f505ca1057b784f619b432857b5a4b65c04ab2552b8ce65814a9582c8ad1f1954302968f2f59) (q (ReplayFast.packedGroup 6 0x1a3c36186030d0614f42a3857d13da27c426a8862893b1dfc3ad805300a201cc03a854727b227b42d589e3272e12d422486350cd212742fe95c706811c563498715301d673e30a9818b39b514c64a8ca519315ff613a86652ffa531ab86c4372e1a584ace5c78327e567262cb85931a01671e02780530a7567165208a3d005d5176a2e80c4afcb1c7c19c86f8a62b060c98a57dd83265f9437586f72fb90a7614e80acb3871c4c46359c182aa1f4ac24c363045d530608694c0ae3b014cb8e55ddb092190caee53cd84ba4f329f2c44d11624f94cd659bf91ca4a14473880d11d250749f5866104ea0ccc1cf86ff042a53bc97682a106ae66041ac85e30856097c464539ba4b64e6cbda57858e6e571436f981285df01ac3cb88470f5e5e1420442e785de18b417359bd8bb6092c74059bb874609d41de99b98d121b5abc9c3a92f2566de2bb944aafa3088c1b745398a725f42cdad6ad081566ce0689477297d534e1ce83d291af235ca69931508b661b2cd8c435082d66be19986fd316166b638392f4b0431cfcc10856eb3571c043b259a9a7021cfc2b4856d08b2116c2d997fb0e321be2cd3d2873191515e2c19456b0bf0c2c9b1580b8b9e617aa96c0b709354cc62e7865d266250923c8c8d30e9911ee3c8838e88e711ec313847291c3198c2bb980a8daf2384cd386d72a59669e98286cf11c166969cc82448eeb1dd4a2f59a38cae508aae8c7052ba1668636b838eb33f18042fd83e72e01667632b97aeb33709ac10d433d867a0a2499f5999842a395a97ac68325e9665e31794d0b32b0604a8159938b1a579aa4bc4d50b3a1c0ca4b599184ce0dbacc7c09b005d04e617f945502720dba258c5ef10aa12c2cc6d391071d4dae347936aafbb5f743b7582f8ce660bacc5d391284965ee2e7997ab313124c0de8496b30f193c2495985830616cac2ac1cd2e75400687a950b2001235ec2a92e9086e235acc1cb17077a2bca63ec59318f9660615380e7054165fe12c97beb2fb65f42e580eb01ca0a92cbec0ef01d20a92a4ad353292965ee3309298b2f3111cc775977980655946255975a6021d8acb9c3a3316965c61de8762aa471d8c3b0862d2a4565be13b9812b2db1c143b2596b8306528acb4c59f2699659e476934cb2cb173c1d198eb11b65092cb1c67b0ec5646e302991ab2c307c40df595f8e0a62d295bc691256d65763598650b2b7012c02485eeb2b31104b0859578d0e167c3ae4c75889a31d2caac67d0cfe2ffab20d6410c21654e21b8416b28f1c4439658e987f25eb2c26d8e90b9156ae33d95ab26d151fe1d8832726ad51261939866a10b13fc0d785029a1b198c2b986db0d9e51249bf4ca78efe517a651c5470b59324ea80972c9917044c04f8194990312848424b13890e141a1a0c341162531d6343947a89b319eca3d4341990231d426c83411916165425a8d0d1926514c2b9887710f24d4c44788eb10fe4c4c2e48ca70a7a1c343b887270c0651fc6518659323951fe1a08c8b18ea3434649945309b221e44759313194e1dc4ca74d0d89b251fc26f81831a1a15b2a3fc57d09b132962cb8c9b8e064da263acc752baa13666528c9b09b14d9626f818319e1326e2bc857518ea324c613c18324c1136665284d911a6326a421c26102ba4dca26cc84309b2329a421c84319492f9e25c86570b9223543a348438e1a1ccc1a08c8b288e1de4a6797290ed22f9cb97858d194619dc6498c810972195c2ba84d5089a64ec971887710f21b4c42b888f24d21e7226cd2670682322c9898c8086833204c268ca50e22652c65393650a1213742a3994719260d0461381410a6e4b5ca3f43418b121664382875d11ca4c94226834125ee1364421989b1945210e475878f11d2215c2cc84b931aa12a42e584230816057c42143418ae60d02ca3c54709ba1c442d2857d0a624b5c27f584d9902654c63a994b194e613464d88d326a6499c4688c9330e713942d29872b09b61342ba99469937527c64d5953b2a6652c653595399024cacc6e8c92b2a315d4a4f594f8cd249fa1a0d5d518e9082e1058340b29b057c12f9372b29716a4a67594989ba151c29a59458daa1d1ac26c5710aea61346495365a6ca328c33d867f194e60ac5f353658cee65145f38689194e16a43bd9364b28f060c6495945b056329c3438c80b2871c343b7400f8f8e1f9c0075941811e030ac9fc14902861c44ad1593d875e19ba371c73728a6135437158ada9a20e9410a98ad11b1601ec0386a0b08721e4c21593b89aa166c97b57fdaffa234a9f3d7bf27ce527ac9cc8850b9164de1f6811d0a0964d60838798b267112c45257fd8e6e5ff295bc73f256d5eae13097aaaee30384bb855eb8b2657aa9a5c77b2695632638198c8a9a71cfca6945ef8e0217babf5c6572fd553be33094eeab370124acd574180a65d02448c39f1121637e18c98deb26307c41e8592f889615cc23b48918cc253bc10a8890b25b19ac362583d82ae1e62bced83d01ea079a9a5c5a7269519c6338979cb05b1c54c1658af864e62bac95c237319964a61dc8af4b24f0e7c5e544bf81d612fac92c67d19f562be9ab8645315d4a8622492a0b24712d4ba95921911e6472c8fc8810b91647633e84b90d41646e33c86a0b233025c3e958378e2e60dac8bc27707114d8e32c9362b22b4f9c3a354eda50a) (ReplayFast.packedGroup 6 0x3bb2a96d29f1d8e206c37386f506e24b4c7358cd106960ec4776529f8dce1bd41b8963533a25864b4386f3336e099c39293230a066744ced929f2f8d4b9e31b927c99a334dc10a8bca90373344973881b1d8e372cb1985db043e0ec41a68eec90371b9c37a881b25a60dc240dc2eb25ce4fcc668835b0dfa5a0c1ce83cb079a0ec4cd196232d12236c44d881b33be2d42557c5710aea5b6c68f481b8bae1814304860b042a2aac5578e511c9e0574075881aa5cf54b466886f30bb21c9428195192b91342e44792e699a3679466886fd007a5a1c092931725b613e427d85472db634946858d1f1996163c9c659e5ad0e1b9c37a99e499a35a1c37386f519a26796ce896352a5a1c94ced97c706e24a7ece885d7007a049c37982670c464abc991929f09fe15fc2d859db807a049498b81270c8e1bcc32486f50e9205fc13393352646033c27f81b9015154b637a99b70e913346668803d2d0e049498b92db09f213ecb6d8f551a4a331e2ba8579198d349632386372a5934462ba8d2499a300f4b438125262e1bec17586470c6e175cced860509f213ec2a396db1a2234942c7938d2a5a3342b6dc5db0bb25b6acf1c1dd2d45678633f8679182d677e2eb8d310dea4c0c3a48d0b044666b46775915b22a177aceec6790cfa33d2cedc60325b5676678c8f0708d6358a666c8b70f1a22e441d86f30df6527c2ef857119990d5e19983a106ad675e31b81b103661d62ceac07d00ea1b9c37986f50dda06bc0ce943c9d9339b4764834f1b99674e1339334b3a3175cc0dc0830102188ab6dd54f27015a262eb981aacfb163c68f5659834204940db9438ac3b176c1589790abe359647aa54af9c8a59f470b5487842a2f2269dc6f3157710f4280460780125e9a175c35b0c9252bc175930d195657c4b0e8d3515762afc2eb8d3b290e3abc7108e8d1dda09840ae80eb0c0e206ab0ed61d0c920bac9868cab1a6a176c18e831904362f241cf9400ac3b175c37386f50bb658741b855f18c920bac9868cab295e1b9c37a95f106e20f44133831926693d26395844525c90bae2eb82eb295e1b9c31f86490dea0dcc1b899b704ce1c941e58623266a110c1818f4903ba2d6a175d62b05d6022421b843d16b634d45608abd0bae34ec373863f0c921bd4981963506e2345409d9335262e033c181831919f258342028e5b1e4a1774783562b8dce1cb29e4c1132d110bae5608abd0dce18fc32486f505d617b499a837302ce022ca2a8303019a2d6a2f6c6e70dea0dc2175c39d049a52bc69a8abb157e175c69d835b0dce1bd42ec837306e2088c11a826304ca306c1ec86850efe34fc32e86fb284a236c9f587ff113617b430382eb05ce3ac4b158e8909ee0ff416e85471d823604b6d857524c234a2175cd351c22177471484fb2c450b9e0ae881b06fe037c075881505ce0bac4148277078517b67638e451d46177c2f6815d01d64f22a57c6e70dea52bc1e683710e5266de37385d704ce63163959731888a188aa57c649261a32aca5795f12c8a59fc0d59682abe3180c69a85db1792666c33086ff2d060ccc1cf811d311952be324930d195634d437386f50e521dfc1e78d3f06e252bc5e4960d07465002a57c6490c6e176c16290e30439521ea43928f073e2f22a43c3a11a7d4ea622084ce8c2f185cc6253978c7a1914362536b81ca4d960ab81eca51314d429b858d07fe17ba92ac4412751490e32b93288bdf4e0c98d85eea47b16649c15227a1f648f42df924e940f00b411f841493eb137494449e38a8e1c9a444c8cd10aa238a310c61f0c42022a431d23b200a128491647739ffa129c9134771a48248cc250900a8c030b8403780750ee627fc3008a072bf2218c4fd89f113d2133c25c85910ee24902300c77313fe5754300488189ca57c2300c77313fe0b844f186010ae649544f8460193c61dcc4ff82e10a7a22044f88593111218044f44889a4f227a2440c9e305c201bc03a857d13d213242cc94ae8ee70b84029804f0ee627c444084e50e2214ea440c77313e2218c50382e10a7a27b4a2889e30af227a4b98927890c70b84037805300ea1c54afc834113f627a426784b910c627b42ca84052449218e38b84e5338d1dce3b9859113d11dce4f4857505c214f430085c9097227ecafc8a07265219744fa4601889a014c027888110fe4c9493392f71162234426989ed140e1c5c29d45fd8b2212d4252c575094a647a170c2e113d11296992878d26fe1b54cdb449d8892571a170c06f00ea0b84267849d13fe1df424e89ff00ea01bc17093d90991127624e806f00ea0b8426789f500a250842528340893b27d432e86fb0b1a151c4f695e313e2169c48842e193ea12744ff82e100a250841a084a50eee1bec2c6853d290e278c9b5866b0c0617f444b88e30a8e27b22fec65d0df622243c685df293e0fb42b88575092611544f844a58df6163429e8a072706521c47289e30f1a527c2b885750a8e27c49b285b285c327d424e89ff0cba1ccc2e7858d00a6014402689fb0cfa12e42fe8a070d860d0438785ff0c02180c3928695323a3ff4913916f130a22dc25282e124d51b0e32e93830c0a648447445fd93f612e44fa807300ea1c541a086230c0a1de4921449d93ea01cc03a849d140e1c541a087710bfa27ec31184b90c0a490a2fec7710e2a0d042c686690ee6))) (q (ReplayFast.packedGroup 6 0xf2c73a4ccd93be0b9c37a94e716ae3a042eb85db05d6092c61683b9183a342c30f8e8706120c9c60d92e533c211146664e8793be0b9c5ab82eb0772342c2eb85db0496187cb2286490c6e4bc2685cb570c7e18dc3019a17064e342a740cca10772304a5abc2eb1d0d0b7e4ef82e71d022d4417585d716ae2c64c9482df1d9a2b7c10a85eb0c0a68a43c18b5a9d9b0bac4ef82e71d022c64c948e8785be192431b831925e13a0632486f524ed276631f864925ce52c44ec4d418c7e19242abc04d00a20c1a16fc63f0c92175c956966b05fd0b4e7378d41185a0b9c4ef86e70de61bd41dc82d305be0b746568ca1163235f40eb81dd03a237dcc108e8107a232641ce85569cd7083c61682e713be175cd0283272b6e0ee46568341194232ac37d968e9a171e0c3624c4d852a200a616c6370efe49fa4ecc63f0c924b9c17f83211e91225e5c68ca10bb6087cccc461f9d8e0d7474245eb9ca239ac1ae92e71c990b9e17582e70c3e4a3c5be9a050bd60f2ccc58897073e30b22f5c2eb18be187c9478b7d0cc217ac17383090c6e1d4c1ce83ab1dea30b4a7782752819187e1758c4d17b60b9c6358d0b13b20c9c5be82730c3e0e741848c5f0dce0854a1687f31076689cbdf4d0b85d631ac17383cb331630b46858c69064e2df4d0283a3112d342e173998b05d6175c6328c4d17b61a1462f8c6b0cba0c2430286a3116e1e34ced9424989b0bac173831906422df4d0289d90796662cced889693b33d24173489785d6500462f45eb85d6175c6328c5f0dce180c3028c690efa1ca2173cd0b05d6686c17589d918d60b9c2eb8c6518be1b9c30288970bd61c1c6268e258a8e1cb244bc2e71d46277c175863f0c920bfc74282d717b517ae17585d718ca19e462f860504464ab42f597db112e0e74d0149d98efe342a173cd0b05d60b9c3bf8c6a85cf683c1758c5f0df6197431f864925ce0bfc5ed86031a160e741e6942511b64fac3ff888f2f7e177c3c182eb0bae319434292e70c0627644ee89df18d21a8c350825705ae109c73882e71c29342e17585d70bb6342c1258e8717b5342e17586e70c7e192417f92e70e51277e17585d71d9a319462f8f050f0631a43028f0305d6175c7668c651e0a1e0c634867918be1814d068c6b13b6277c39296191a16683c1e792a51df63892d07d6452fb5342e32e839d079a50947128efb1a16236abedc2eb18be192431b97dab41b1dfc78259f78c7e18dccfb86c8afb70b14bed8b7c9deb0bac62f928f042a2df230fc2eb13b6277c37385db0e521cac7a4826d0c3e0c9c195808b043605acb414ecd9d9a3bd41e58f049e931b9c2eb8f490e5162262eb85db04ca091a9d6d88900a218fc32493ad31131bd4d074ef5b1123b3417585d70bb61764d068eb11d1e68b412392ad33ea68a40448e57082a0f3401b8ef51c4a012c212815d31c968be01e85db0bb2027c087802eb45b18fc32482ff25ce3c0ad15c091100568a63739a278c061ca2c44cecd07626222c58c27531616226d139889344a395ad13c5db043d6896609821516d54b9e2eb85db04ce091a766d2e71d99688e06f9a21b24e030ad0fc0df2d22649e9e197558fae07b2973d88905d6192431b85d725ce519cbaa8319058a4ab4d0657558c921bd460e83a12eaa2fb2a33c6490dea4f7ca339755aeaa0e629efd3df324e32b2d0ecdd71bda179c6f05a0d8c7e192417f55b7a51e175c1848319064e304c60e8c1b342e1974cf095b72f7d666610a8e508aaf155c99858898bae176c17582cf04966874c4485d70682175c69886f50bb6539c5e2821f3331662e32486f507960e4ac44da0d343e6224cc55a1f8bae176c17582cf049668761148e76b3170cd42eb8d311a7a0e84cc59916b1134a3c2eb8d3131122f12d06c6e70c061ca416785d70efe1e0cd069a1f045268746985a1f8bae176c175824b1ced687632e97aeb4371e0c6345a1987723a9e1a0822917d93a1e7438ea71e096836d068d3eb42f175c60b8c1b0c0a304ad0ace411b8e35b41098de8b427684c7164f4d884a108c7a656398bb258e2d09ce150bce3912d08cf070bba396ad07da0b05092ac64ef8ab1045226cad06c5d72a595946b288e44b417063c0c89316a90f521c69a56898c921bd4b4459db98d60e846164ccd8caa33343514ea785ae3a9a175c2eb2f2e676ad04c7f7054d6226a7798892b81681e2c48f550c6e49f479e86f30b8a17047228f4d035a675c2829667887a599ad02c5db2f21599e32386370bb2599c24c83fcb4071e34a1253df874a4f7abaac9af13665d52d00d40912e567fe6a78e17052a3842cfec267048967eea77883b11b24a0acfcce111c360d2c71059f1ad0e1b9c37a837302ca67e2cedc2eb33b667c4b4382eb03ee1e0ccfcc63f0c6e1b2436299f7820256a2744ce891ca20a546ac59f584b2097472759ef8bae176ccf759f38f060f62cf8c2eb0dce1bd42eb85db06e21e0c1ec99ef86520c8412259ed837613facf5c6e70e5a1aec39559e9846a09bacf3cf1f0b8a3c62cf2c5d70bb2149420b4aaf95322abacefc6630af21d32cedc6e70dea0ca4190933506e15f6e1d29400ad135d541cc5651aca2384294fc1ab032e50e276fcedf1c41206e2b98d2a85d7175c175881b253e180c9f9877f2a5b5f6c69b529f8bb64a7c763952d251e087c735834b076a) (q (ReplayFast.packedGroup 6 0x394189966f0f461e5c2e38f091d0e3ad2748cddf155d361e6ef8d869cf31b9c379804f00a614da6efc54705c125f65c88b9485c30b6c6db82e12f8e377c4be803d1cf25b6c9c081a1033e3b446b083132cfe240a73ccbc505c216b272cca770aea2aa26c3cddf12fa2abe37984fe92fb0b6c6db81a3035e37f47818e2885c32f1416d8db7007a191c32485db05c2013c0b1810d2d56077498b80a9036e02d4768821f1cb20d2c75a42e185b636dc6ef897d1bfa0b840b4816b1c523c3478185c31e1d25f616d8db7007a1b9c37a810f1a2205fc98b8d871de601443978d411cf22abc1b2897c85c32f1416d8db7007a1bcc32486f502e23a440d581ad03aa3b441cc8ef30706049484282e128713a460b882db1b6e192437a8e291e063c3c78281b71da20e647488f150b8a3c2278bc04d29953c567a48f031e1e175cbc68f0706b6054402385c31e1a3c5c3928f151d6a109413083631cf24dcc95696609e93054408596529e231f0cbaa4e9185b636dc01e85d701da03ac06f8f091d22361cbc6804d1e0e4a9477996931e2a0e0c73c85e706813c167148f031e1e05440858d6101220394782812d0f8a4eec3e880af0ae605da782ceb506be3bca781c15105b636dc0dd81b91da235840728313279659ba77dc2dd2ca93bd608693169d9b0434cf14d458dce1bcc2d885ab03ba14da5e2cf11178a3c3c16d8db70c6e3b346a287589d9b191c31b8bc51dea126c6b08f111e1e3b346fe85550de6159c16d8db70bb63bec10f8e590b7238a40d68ed105362e445da4efb978a0b6c6db8f0f1dea3c44b3f8d45835a351277acf11178a3c3c16d8db703563512766c2db1b6e2f147878f11032e35162dc8e28978b0b6c6db84f91e220b6c6db8f0d0b7a2f12688c04d345d33462eb85d933612f160d78e2886270a3c14d82971cb2681474842db85b63ad412e82591d2259ac72c42db85b60c4c6b04461ac6a6222189ceb50bb60d3c1a68e591da20aec10f42db978a377c0238d111e123ad40ac80351a8a18fc31b85db01d20d3c1a68e592cd64b4cb22821f1d2239e4a988f152cbe1b1c147928f06c61a7c9408c5b0626319c23082db05a24cc25e2ceb5178a3b32616c5db0bb200eccc74bc59a223c246168bc519a2361cb358e91008a3ad40ac80350bb64b4cb22821f1cf23c54147963c99a334447848c2d178a013c75a8159006a176c77a8e911df6396401f93c91bfa0d349699645043e3b4473c8f15051e0aec6688d61277639aa77dc34f1d693bd675a966b1d9b0d3c72c4c2d81de03b47488c2d1c513a9e13282f526692f1620e842d08422f147864e81852a39ae04880e7015934467358dfd1d6a3a1c0ac80350bae176c2ec834f069a3964768966b043a591410f82bb1d22022478a828f1ac2039cb368d110f4539ae7408e6b1c513a0608e8e8101d603947488d612cd60694b414e819d6a056474081ec9d0f175c126826104ba3c5474886bf0886188a740ceb50fb60d3c72c8eb52cd63a4412e8159006a175c2ed85d92c8a087478a80891a23559c6884e6b823a1bcc0ce85049b5306cc2824d7f8c8e18dc15b81bd0926555a0edc0f303b5344620a8f069a170374ca04cd1809209543c94ccd83a60522616c3cf1e2d2f16cf28f0696af065c0868b568d7b09b435e862296af013ca1c4ab182fe4c5a557c5d70bb60b3c172824b1cf1277e37f86fd177927660ae889781d61b0ebb483108c3f18fc324830333a517ae06f80eb1afd0df601e929e85cf18fc31b99ef05ce674c36242eb807a5962173c3210dce1e0c39492e707b20f4c1da99f085bf166436142d38bae176c17589df05ce0b7c169821f15620b3c2f583c510521f5c30f89d916ae091cc44807b275a32845c6889706fa08540f88e4f1c2203ac0f649d995620b3c1698c2d073a519a30fc5eb15620b4c16f82e713be18fc32486f504460d941ae8307112e376c0eb933e8bd72ac41698c2d05ce277c175863f0c920e049ef85eb04460d7417f8eaf07962764d14861e8bd70b7c61682d30702277c17393df05d62d5cc44863f1562192418181f10bae176c12380890bb210546a0807b019e00bc126821f155e39442f58e4f1cb638441af837d009610940758dd526e6043401a8da8955f0b4c6168cd1156235042ec85db0bae0bac1c093df16ae091c03d82df0c7e1924c448303019e00bc17386e70de61bd40be8ccd0236077409e9821178a34443848aaf284a085446d8ba3175a226c97a4bc585be2ac46a085d90bb6175c17582d3185a0e049ef8b57048e01ec31f864931120c0c067802f02fa1bd437386f319a20b9c666811b03ba608409e86fd0e96236c44d8d0b042a2f145d18bad0e124bd2685c2d30bae34c45df8cef2ffa347a666cab11a8217642ed85d705d6091c03d82df0c7e1924c448303019e04940174b5795620bac31f864905fe39d41e589d934523a12558c5db05a6087c17389df05d6175c1258ab11c9a2d5c1dc9a249563176c169821f05ce277c1ae8e51344a175c1758ab105be0b9c4ef86490dea6864114933f155a682a5abcb570bae176c175824b05a6087c17389df1c9a0ea4740821517192d5e2eb85db05d6092c1698c2d05ce192437a839327be3a9c73a42d385ce277c17586f50bae176ca738b57049633345f68ea71ce20d7c6eb82d31cd60c9c7268f490696) (ReplayFast.packedGroup 6 0x175c96b87ab12b522461dd82d28f57014408086f30a02133c373863f0c921bd431b83791a82296c1e683c9325a59142a382c71de61eac74f8e6711220a544a34a5b80e6176c10e968292b71a6c379850102da17641fe85d725ae030402086e70c921bd437685db011650f412693a32c6a256c0cd947f043e1b9cb9485b11b8e3b9c1a98e6692b7073c44887ab1d3e023cb2a461f88760404267816d1d6a58e4020861f2d8a5a140cd985705a616646e38ec3069a3b9a30fc5d907fa117c2eb92d70082191c379856d0c3e1eacb91879f27861f3c06e808f0c3e03040279439020a57e416999410b32382c77f83bd02e92246060863f0c92175c1818e9f05b266f23d5cd63094e35b230fc1d31e0d143e16d8eb5018201045ab82db09f6175c96b8eb52c72187c28786470de6159c37385370182176c1be81ad00e6295c52d967f043a16444ad82151ccd187e27d85d725ae1bcc373853708760404b1c8647099e065c2b697290b55056e2eb92d71c5a12842538e331c82176421d83fd08be3ad46a797230f461eecb1c86f302b6369428081c12e5a5b146e8415b90d23ad421d804109f638e4211815b1ba2144c0aa854282b7049409387e71a9e037401980c10bb6013cb2c94392cfe5a1410f8d8706b638447228dfb0c3e385c70a825705b25c7a063c2db0bae031c0ad92d71c59056e16d85d902b610ec75a83fd08be3c0ca9c8d62891f014c37386f30dea1bb4a1c81250a026794a1e431382fa2ac20adc2db0bae4b5c16d815b0182191c2ec843f07fa176c67187c7293222446dc999b03620bbe72d83531da9056e06087c705de192437a85d71e063c940ad81b31576117c0cc80bd0362675c6ff8ed50732123c1898cf306820e8c5ce448f99da2e6c1d18c7e862710bc07186050f56130a0adcf031b720bbc07185d91ac6023c61683fd1576022421e8f1d02b606740da8dff2a9632c43de828f0f4a02b2177c5d725ae3c62063c0c105b60c4c78480c7091e0bbc3e3c1ab035e2242177c0c7091e3be46df80351e7a109431f80c1008a192475c826102b21f1c74a83032cd20b7417794630c0a2fe23e3ceb91b7e59ac1a78e5e891f176421d83fd08be54e475a8d71091e355c3e38e8f032e3522747c19b1aba0d346ac4e6f829e64d23e3c0e11d6a01046a68e8f1a96547c3d787bb0f8e39ba747c25f01c2109402280c1009e50e4082810d1a921e640ac8d588f671fac3d948098aaa145c3e9448f9d6a0b9e1e78d72818f10fc06380dd01c2123c75a8dfb1aad031e2ec843f07fa117c32486370bb60b9c3d187af2e46123c75a8dfb1aae3a3c063809710113a3e16782d933a63552737d72d02163524b538e8e85cf030432486370bb63c34173808f012e123c75a88099a9a065c0cd82c933365a0a173c0c11e1a39bc2ec843f07fa117c02280c70f661eb440493bb015e123c75a8d571e1e1aec34d831505ce09446aa4f0f887e175c311824d04d635646a98037069e3c3c6a48e8f89f635a2247c5d9087e0ff46b2848f0c8e176ca4c81b10356666c7474f0d887e176c6fd8ce3112206c40d5951b1d1f3b646df83531cbd39be16799d31cde39f41728ef89cdf10fc7378dfb8bae37ea737ce8f059e674c73782dd1ced3a3e16c82e51e1a1afc7474f0f88465dea786c43f0bae4b947474f098bb238cc21d8eb507fa353c22f95389bf71afc9724d87808a5df470d485b89ee58aa189c2db0626216c71e84f71a7758ac671c5d9087e161c1fe485b8626216c16d4cb387461d3a42dc0c10966176442d8891036a06bc61683fd011259fc658c5db04365a0a616c0c10b0e224242dc647036606c40d58ee31b8a2aeca4c85db043e0d4c73243138c8e0ffc06084b305b6176c2b8831310b622440cc81b1035637ec6d18abb2932087c1a98df495771bcc2ec8abb07f9224632386370bb212641fe80751a760df6092837c90b737c442d889097331a6c31148918ae212cc32386370bb212641fe843d0b8238e242dc571008218dc0d2875910b62924616817d1669216e25985db0bb23924448954f0aea216a448c5d700a2361c51d87253425216e5188c2d02fa2cb2189c5710c8e12cc02086f30c6e176c2ec8171012e15b442d85790aea32c451898bd005e041418996bc90b717042b886f30c8e05c42b684b30c6e176c42d8ce319ce4a3c3ac8b99043e08547088e630362599a42dc5710de6191c0b884b30842038c02086370bae176c2ec857310b6130c6598499317a52647868ced19e629245d08605005e04942808f0f03623c2410f966506661bfc4484f0f9c921c947224f0d8c6e176c3ac99d7043e06dcb114cb59b4a0d3c70d4cb38bae17641fe8cb5196632dc21f8605340d3c2632486f50362675c1cc8c849e0f148c2d6485b90b63c169e1971a9e07175c96b47ab8f56216a779c6e70c7e57842d54ed186be598a75ac5d908765d82748c3bd05a5336616986e70de6175c96b853b27a63362743cf3709423c82714c6fb0cba64526fecf431ebe16ec7a7450fac4237f428785111bc137f678e85171bc9377e0b296ee9b6f013c0898c2c9b0f38cc71c804f00a639e46e893e11c59358625184a71e312f16a9e80ac862757bc0bb42e1aeea1f6216dc2db1b6e2f141708ddf1e1a361c2968f070096108c74881a3037606bc0dc8dfd1da238a46b0815f0066))))) (q (q (q (ReplayFast.packedGroup 6 0x67d412b8e5086ef0ddc14a85c31cc90ddeb25928108462fe2123c85b018d032e06382db00821b9c37986f50d8a3ad42808127024a296c065815b048e03ac0728d471aae3a9c1b84247818e123c16d80410d8a3ad43798501024e049452d815b0196031c3b385d90bb60b6c020804f005e023421d83fd08be1bcc2808eb5018e1b9c37a85d7287203dc96b808b0f8e093412397c70a625e1c1bb8370848f07742f692d3048e2e740258f1d17f3170c78f4b9d8f264eec0578d690b7a35b20adc04f2d0a050c0a3943903ba5d3a065c2db0d8a10ec3798501024a17642ed804114b6013c01783fd08be049c75a80c70bae0304175967f043e032c0ad92d70f8d056e12380df008a216cb9187a3091e1e5a065c04f0c7e09340ad808b0206032a52dc2db0d8a10ec37985010bb20ff475a80410c92176c52d80c1173a087c48796592a552e7606385d705b610ecb23928d0f8e1eacb258eb510b60b6c75a8247018e037c2ec843b07fa117c04797230f461e7c3cb93c302b60b3c0614a5b8d8a1bcc2808125024e296a3b3cd110ecd296e06382db1d6a10ec2eb9647251a1f1c42d8767018e039401985d705b610ecb23928d2c9617641fe845f1d6a01042ed804d01ee00bc045808d049a296a558c0eb01ca355a52dc7ab0f264eec057885b9ad2170c6b547c79e9a3c742188f248f57057c0a88de48ecf36442e18d928d8b3d1c06346bb8096012473d448f82be0bbe0ae8ebc848f00dc0198d5282b7093499a93fe824703b4b4040c785b60bbc091815b018e091cb1580f309f6123c1e680d30a1f026404f81c6891f05b4026804101e610f4045824d09f62aecb6d86e70c7e191c31b85d703a20754287876f09324b5cb2584cf19b21b047908de91eb6371c6b68e9f084a039c737424785b613dc0ad962a818f056c09182ef018e091c16d437d86be551a123c2471aea0f346c2834d1b01091e0d780410c6e1f1c0d68197048e06ac21d875906fa123c3d5415b82460bbc16d815b0d8a1f1c1be86bb2c591b1616d82ef0e4a10fc2ec83fd0de654620adc2ef05b610fc30f85d907fa048c020863f0c8e192431b804d01e61d9c0ad86c509ee05b424c93230a1e026413382ff01a11b1616d81230ece1b120adc43f09f6056a3b3c12301e60bbc16d843f0d7b1aec267461f8bae1af2091c2db05de031c6bc81231b4a386c3b3834f2c8a3842091c5d90ece10fc1fe804d0082191c31b85db09f613f471c861f1c66126421680f1013200bc082810d02463744991964502aa0934133826d1c22386c70a8e17006e0d8c077959a8c3f17643b384fb1c7210fc1fe845f0bae3ad435d92d71bf6353c3118e2d1c36385c30f824d0096108c0b08ab08ecf2e743b386c1087603dc2674767ac72216c70886f314b61d9c2804a5b9d6a216ccff8e4509f6296c70d4b9d973a13ec71c8e3309fa170471e4b9d90b6588a5abc3531c41216e722804d0c8e18dc5ab8e1b04c2216c5ce8da52cd62aec01a8159093203c45fc8e39087a38cc70b80ef295e391421780410bae151c2a8928d011638b4131804b342659025fcc6e70a7a1cb25cec6e709f61cb25abc5db2e4e386c13085d725ae38b4212804b0bb210ec1fe845f1d6a353c52d84fb1b4a59ac0ac8e171563039c9404a5b8bb210ec1fe845f1d6a353cb1c8e3d0de6175c71c8501086205846888df124c2024405887a310d2150c2da85091c824a3471685ad0a2607746e842ef818e0bbc724476789f632d230fc5db051e666ccff450f8bb6176402680990a1d0bbe16d861f14b60404177843d09f601043b384ce94b713dc27d8abb0082191c31b8a5b0931143e287802e94b703e42ed85d91b3a013404c802f01a6143e37986f503a2073408d42ef8a1e13ec21e810121ce05b417785d714b6188c1358ec894b718dcad4804f009a0144b438d771b0235f41b189bc8c3f0b6c30f86c5087e1bccb1c85011bf6256e0d683d28d8b10fc0ad461f85b6187c6ce86c51bf9056e32386f30c6e17640ad83fc8d8b075407980d728b2175c96b86e7048e4a9c6a2415baa32161c0ad461f85b610ec08084cf08761bccb1c850102d2010431f86370d8a187c6ce47678c7e18dc3b386c48f57175c02680511b1236646c98d7d0bce39623b3c16d27460f2452d461f809a4e8a287c63709ee13ec55d8647093210f431f86490bae143c97299b71b3a0bfcac1450f8c6e13dc27d8abb0c8e126407c816d00821b9c31f861f0c421d9ca28804f009a33646ca42ef9b3a03cc026863f00821b9c177831303aa0744123876719b23d7a177c6e728b2035c95382d3048e16c42cc8f5e848f15fc9c0415b83561262063c2db018e056c16d80c10a1e1f1c2eb92d71ac23a1c06086f30bb21eac2808587033a06d42bf81b307fa675404481d30b5a16c412386e70c7e0f3c3b442478bb618dc32482c90436175c96b86f30dce14dc73c80c1008250e409f824705de12847008e7d1d2a3b646b2809704a20a5c16c880285df0bbc6dc47ab8bae4b5c6b08e870c8e18dc2ec843d09ee0ff424c81990de6191c2b681f11945187e37986370bb210f41fe864709ee12640cc856d0dce5ca40f885b08a1f0b6c02096390a1e187c9c0819b14b65b6a30fc6f32c72140430f843b0202133c3d5858d2bf233623d5c6f32c72140430f843b0202133c2ec83fd1d6a) (ReplayFast.packedGroup 6 0x1bd408d81210372022c2228f46842f3b6401d840680c303b42ed80cb2a3608ac72f81231d4e39f4026803b01324c5c08280c707da35fc76c86490dea3be41c980610fc2085c6f18407848e0e6e1a98dbe842f017c1b2958e80c307f403080db042e0a3c1d2839f017e19bc64f422b8456032c1bb962a8457037c11583f71b12031c06583771b32176ca8d8d7b0bba175c1cd8d7708c235f42f396351b020d8c62c439b8882031c06f822b07ee36241ef80cb06ee36642ed951b1af6177401d806301b6013c0b3808b04ca35f42f382b710720fca15bc06300c221f4307422b8456032c026803b01324c5c0be937c8457013401d8099262e032c75383770bb6546c02a80db0dea175c11580d5059e0e6c24c83f7080e0adc7268df51cb6395c2f383411cda0e0c1e58e54880f041406386470de61bd42eb8dcf023637546eb8de1343a06e40fe83df2b260d042b684070fc90fde2eb85d92e990ade06384990bba026406d80d501964df4026803b262e3a9c37386f30dea175c1239717027a6084a648cd105a60adc6e38dab07ee36e215bc0990dce036c06a94c905a61bd43799821018e177475385d706a60adc7738e751daa0fde66d85e71a310ade06385dd009a00ec04c9317020a017c03180db056e02fc22f957707ee031a24cc0cb013208ac01d83771bda091c2ed951b2c65101e06380390bae07f42ee878702e634621bbc4431bf508ae04c80db0456035216dc3df080d08ae2ed80cb2a360264026803b262e041437986f50252046c0dc822b1d4e018416784990f960b6c3f58df71bea0ddcb8f4499820a032c753805f025a0ddc73b835f1ce10b6e06582cf013206dc026803b262e041475385db2a36018c03080c70f961f143e8883305b60ddc73b8e75070605e40ba857325750dde1b283631d610b6e41587eb05b65aa472b971f1ced0b6e73a971f1ca908ae0658ea700be018406d8e651cfe07f406a82cf1dfa0d94109c22b0259032e07580ed01b61bcc37a85eb15623a54026809900764c5c065812904263a740d381b90235084e55885eb009a15c401d8099262e031c1f686f3024a1412065cdd92e2e3a7c2de85b91d363a74220976e818f0b6c063821301962ac475a84988197031c1bb815703da1f6416d80cb06ee031c3dc96c709ee13ec55d845f0c0e5cb43628eb50f5636dc6f185c51bcd1eae16d80cb09ee031c70085c51c111b1616d80cb09ee031c6b58d4d1a9616e4b628d6c8c0f4eec3dc8607015d126610980c701da03ac74a437785b6175c96b82db019613dc27d80c71b721b1416d80cb09f612646e582db019613ec27b8abb06ee10f435e8dcc89330b6c06584fb1b5e084c16d80cb09f636b412f8eb51a9200cc06384f701d6371455d845f02ba559c3d185b92e465be46e38d752f02368a109c7ab05b6032c27b84fb1576117c063885b042635ac07287c71e3e12646168e088f8f3c0c16d4499818e0b6c06584f70f56084c6b580e5087a18dc27d8abb0c8e12646fd8f5510b6055c01a845f084a1f1c6c997230f46559c1308ec08f8f0b6c06584f7087a18dc27d8abb0c8e1eac24c8dfb04263d546b5885b018e01040268ea7279239fcb128de684270b6c065843d0c6e13dc27d8abb0c8e1eac24c8dfb018e07ac02085d70b72084c02692d71d4e59ac9ff87c72f024f247ad8f21084a68523e3c2db019610f431b84f709f62aec32387ab093237ec1098ea72cd64ffc2eb92d70d76216c08187c7018e055c16d80cb087a18dc27b84fb1576191c3d584991bf63d8c6b98e0f1e4e039440c421394b6084c5ce4c7f81ca30b6b638bf9aa025be25cec2db019613dc27d87ab3066031a52dc0c70b7218dc16d80cb09ee13ec55d86470f561264081843d0f8e3d7a109c85b05b6032c21e863709ee13ec55d86470f5612646fd80c72c7e5b1452d8d471b3236246bb8425042609846c04a5b90b60b6c065843d0c6e13dc27d8abb0c8e1eac24c8dfb0206117c06380df14b65c8c3d187bb099e5cb43608dee94b7592c6b88d631a961094aa38e6f06b60954c448d5490b718dc16d80cb09ee13ec55d86470f561264081843d1b9a1f1e36084ce8f570b6c06584f709f6031c75a86c50f56069416d8eb5019613dc06387c710b617142df8d931c123d44b63963f0f6e3c14cf3485b818e0b6c75a87c70246055c3d581a50bb6546c06584f7087a3cc472f8d8d1c0216e40228f371e8658fc30f99e71e7a096c40cc425091d1f1e06381570f56069407d82db1d6a032c27b843d09f6010437986f5009a02647539317020a046c0b399e501161aeccf3824d04da1f1c3cc8421084a3cf23e3c0c705b6176ca8d8eb501da397c1a78eb88f570b6c06584fb0bb6546cb414767884a4b62362cdc50b8a36fa065c0cb1a760b6a2f6c5c71cbd1316ac183192aad123e084879886ef1314ce84247809e3bd20adc6ff3119032e06382db01963ad47a340cb8196176416d843f07fa031c3238637093237ec0ad8e9b0b863a720adc247018e032c16d843f0c6e17641fe8647093237ec55886f32c8a1404092845f024e01042ed85ed06ee013c0ad802f011a02bc3d18819091e0d6c362835b03d60dfcb2446c586fe3af21bbc2db019610fc2ec83fd2c8a18dc32384990bda091c0638dfb1562117c2eb96470f564a341bb8e63052a5ddc05945ed9bf6)) (q (ReplayFast.packedGroup 6 0xa14025867312ea17bc4b444618092418c0228fb305ea419c23084b18092418c14782932c1a417a230c0451f66012483182f520ce0b3c02a805700b21b0a188c0451f660124831907705ea419c16780050006015402c8461255a417c258828f0bea41c4161831110020d4c3e79011033e415c1c181748beb0ec4258c04920c61184956905f008a3ecc17a9067050a12c414a82931ede41c42f5d529037a06c484190890b8a416a258c461050a18d44b484b1328625d2258c049009617ba230c04920c601147d982f520ce0a1431d95851bd637a42f9908d08c25edc335960d2aae417c7b7829512c21774255d07b093310ccbae4461ab0a012483185f3211a01147d985e505ea419c16782850c7a18d400180591bd637a4230869f210603dc21a84cb2ac219cc7b7960d189a417a230c2cf00aa016c02c8407862a20144208610850b01147d9804920c656146f58de9050a03d407b9083080e0be417d80cd0ca25a9484686c7056a24ba203c0451f660a1407b908301e23dbc07a9067010201248319585080e090c12495bd040e17d42f9905f058e42343638295056a25b2203c40720ee01147d9828501ee420c07a80810106012483195851bd6281c12285f50be64b0ca4e908d0d8e028c15a89a301b22afc1de935b13f1101e0228fb3050a03d4833907701ee420c0788f6f0102012483195851bd21914327820724ae09142f9908d0d8e0ad44d18abf077a27e495e896d0573583414a905e850b01147d9804920c656146f5828505710ad615a869f20cd0ae606a8027004a028405192c3301a1052142c0451f6601248319585008637ac6f482f905ea0becbc1906720ee194406984472d4a0f9c84682b9080e1b1c25984352f46104c2fb8237047a5594a4e828511fe022c27497df02da62fa142d58508c226ec47a83bb2fbe0a144f34461808a010c02584ab0d0e215c474875d0e0a23cc045854d09d1101eac283e7088e010c47d8a3f080e118492c97b5047a52744e8802f157e0eec4fc8285831e0cfc1424461808a0124025840f30562a8455f86830961101e47d83e72d4a010ca1a84130bee08dc11e9565293a022c27497df13a22afc0b683bb03c6063c4fc42b9ab0a1a6c34f92b121050ad634d804920c601147d982f504ca03d4196906d008a3ecc02490632b0a37ac6f4840705720ad4838834b20bd101e17a96930bea51021fbc033008a595a1cdd2d732565222173c26506dd085e27986f882471c24aac411b82364874250921a8237129c251921880c30184009811b0356085c71980e30245085e0098061023606ac2ed82172a36067c37a8649036e0e64710863703721d6406383ed0bae0ddcb2882e707ee0e6c2309a1307420d021cdc1df169d0b9e2ed951b018e0fb40d583772ca21bd40cf8649036e0e64710863703721d642eb8ea707ee684c1a083a11a5d085e030811b002606ac70b80e1024735e409281228237018406383ed0de6046c0d385048237018400986f30dea176c08d8123042e36946bc80e11c2e546c708822b037a2d5a115c0c707da1bcc28242178de6018406383ed1b5107f606383ed0de6140a091c03b0bb6176478b40618026031c1f686f300c2039c09181fd210a385a0fec1fd06ee048cb1541fd80c2039c07480131c663a541e78f428247018407481231e8603a40098e3301ce0f3c74a412381b6031c1f686470882048cb0785872d31048e220806101ce004c06d8e17099e1b0472440cb818e0fb4557406180c2358c0298d4b0026353c02f80c707da1bcc2eb85d9019600f40d781971ad6353427f81252c7e10dc98b8d6d082e02342aa98d6819701846b185d70bb2106c6a48d4b0a12041c02f954080c301840658d6501de355c0098d4f07920486b3596828197004c6a7806100be032c22f8d4b1a92041caca80c68197031c1f686f32c1e140a030c0611aca03bc6ab801305ce353a030c0131a9e06bc06383ed0c8e1bcc31b849b2c1e13fa009c06301b6031c07280df01960184b2e8d4706ee3a9c6b88d5507ee358c1ef85e70026352c0908d4d0216048c0fe840b2b0e593a0fec3f71ac6031c1f686470a2635a422084f92d31048e03080e501963524b358d59069e354a090c0c707ee358c1ef8d112f0235246b685172e1622fa009c0e500c2032cb2e83771ae2037c6a38ea71aaa0fdc6b185e7024201349e480128243031c2eb803f02422a3a009c06101ca032c06f8d471d4e3554b2e83771ae20fdc6b185e70c921bd42eb8d4d002635741cc83410706357a090c5dd1aa5004e009803d048e018407280cb01be351c7538d552cba0ddc6b883f71ac6179c063961d1aa61774373863f0c921bd42eb8d5f267e0d045a581dd019e1dbc7488c0c802703940308d4d0196037c6a38ea71aaa59741bb8d7107ee358c2f3804d018e1b9c31f86490dea175cc14961d1aa617740098a8f262e357c99f83411696077409d876f11223162009c06101ca032c06f8d471d4e35546a981fd018e59741bb8d710bba352408483f71ac6179c1ef805500c600e42eb808d00261e245a588470faa0774b5c840b02ee166c6b64061819603b406383ed0bb6546c11581231afe397c02680991db2048410b80608243176ca8d8e5f2c360e6a030c0ed0456032c06385db2a36397c03085dd1e7a09b4091804d0076026498b80db0de6) (q (ReplayFast.packedGroup 6 0x180cab28aa50c0a672c55a458586f22a5a15cc07b00f201dc03e82b905a64e0c3ae8aa50cf6506455a4379900216142fb8657008200f4b4e85850f960de447ac6fd284520062c28041007a5a7432e87cb284a0de61ce973d06f20e844a747cb80f601e403b807d05720b4c46d88d3111e499c9c187cb100219ec64d895904f64e3a400d4192fae25aa3e5c2d312ce297ca048c9b153d1616020803d2d3a01ec03c807700fa0ae416985850f964e0c52f9313146d161603d807900ee01f415c82d32832559430185850f971f2c4724585b3f62a4464d8a5889a701e403b803d008201ec03e84d32d3a271c40085e114b229c42c28a1108960b4c2b9947b0cf61a045488a1d151d20062698a9705a61c14269880112be23d41bc89f3073a1bf4c5a480189a61f2c47282d310021a1c519480185a61c14020803d2d3a1d6c03c807700f601f4359875c8f971e3494146cd808e39ba359c6b314b1134e4ed82d3007a0104b4e87cb137e1c0c2cb88010a0e141429e84d309be270c4dc89cf194a2394992937f136e16144ea86fb0d9926e616989bf0b2e1c0c34889e7339e272c9c188e710c2146c20289b893cf006403e841290031f2c2b8949f0b1227523e5c2d30e0a010401e969d0e6a1f2c40088e511d61e3c4f38ca7007a01049fa8041007a5a74533932505a6514c50f8587264a514c50f84d5007a00ec0208507092a14f425985cd126a07acc0f8171030227f41dd833529d9279e2e7803d00821beca4f85710a0a134c460c331118120061698041007a5a743e58a070d2a0b4c3828041007a5a7400c807d0eba4da43438801194e279c9418ab4943b1854c6949f98df651324edc2d313b61c14020803d2d3a234c9338a0713f2287433d875d220a17aa50ec2d311a6499c53193131479281e16987cb05a61c143ae93830d0e28da4fcc04100fa006401e969d0d22279e20999ce93b7010401e969d11a6499c16989bf262626e24b6c96b2842259a4b4c9592626255a497c03b008211542c09696922f19ec32b95e68bef24bc4af45eb8eb617ac2fb4875842a4f9a400ca3d2812255a3bec6db26d11cee25e95da8d87166434395e68bc3137c01e8041122d0b4e01e8041220a511c03c807700f601f49d5944712d2288c54382d3157a12f432c807700fa1344020803d2d3a29aca29887727d621d440084d50e6e006437f86c30bc25ed401e807b00fa2ab431197f70692411a169d447150e010401e969d14d625a4511945310f2237443b93eb10ea15cc400871309aa1cdc1699a012832534454c8aad158a1bfca7797f70e761df43348603065e1d44abe872692d3511c54c8a870b0a2b1432e86ff008200f4b4e8a6b0b1e578c526458580ee00ec020807d0b092006a238a8713b620044b48a228b0b16149ec84950efa133a4b4d4471532575456286fb0aea010401e969d14d61c2c2c784d50e6e52ec4b98331332d2006a238a87008200f4b4e8a6b0ae6514c43c88dd100225cca688ca7158925862e793c492ab0a5c889492fa8122a4248bc57d0a0923fe26a95c491f700f4020910491eb0e9c1bc48f38cae1d32448c3cd038d129625e84a490b71bdc28248198dee140a163c673058d1b0e30195650d8520061d883788fdf133c24a47e18cba19944af47c78cca62c23d5c08f01ba2f14ca044ab8b9e229c3f7942c85730ae404587c70f560ae4045801909561f840a092e90d8a10523f0c7c70572022c3e5c5990b2e28a23e3c2b901161634bf78a4d0f8e165453547c78572022c2c697ef149a12ac2c898dd150d1eae2c98599145d1b16120836e8d872af43028aac8d674eac2d08a328d6353bc1cf940a8bef294c2d08a2e8bd717dc2ce85ea8bef29ac2cf8a288bd7166c52644ab8572022c2c697ef127a166448b437986325fc2188c65726710ae62c697ef05722944029858d2fde0ae4028893d25fe1654536430780a201343278643060d0ae62c682b9062207a42cc8a2b0b3a060c5184311923a168448d42b980a60144027858d0e3e14ec37b8378856b246c2cf8920850b0124022958520c63ecc14282b906223dbc2f584ab0cd65834160905f211a12c4833829512da258415a85dd2106121483d44b181ea616a255d585095617dc841804920c617ac14284b12c1a417c1888f6f08d6255450982950bba419c359908c8bef012483185eb050a12c4b06905f06223dbcac284350d721ac4bae9067211a41ec14a85dd12c112c60228fb32b0a12c484185f581ee4b1a258c5eb06223dbc02490632b0a5834160905f211a0ad45498a1d0bba12c4bae907a8bd70c447b782850092418cac286730cda0b0484685eb086a12c484182b5143917ae142866d0ce601147d995852eba41ec2f5908301ee132a2f5d5850092418c142866d0582423433983111ede0ad4230c46b14390c4615c80452b063eca160c267087217cc31142b985720c447b742b985820a3c0228fb30092418c17a82b920cd0c46160828f08c201147d985eb05090b062308285008a3ecc2fa8f6f01e202641608311017d17d60228fb30092418c17a9067059e000c02c8802896310d4219908308d641ea230c04920c601147d982f520ce0b3c001805920e212c423088031edd1186230905b0092418c0228fb305ea419c25882850622555c15f81ab20be0d4c80843118092418c18882412fde) (ReplayFast.packedGroup 6 0x27cc53787f9877215dccd747f780f60ae400b82430cda1a6c4a5896d13b625644ae83310ba21fbe38486e28c6700c415c89af30ae25e22f0cca70f0601b431a803b007e22f401885e10c66580c562463380620e94319479d8d0a0fba2f0cca70f0601b431a803b007e22f401885e10c67580c4b945e180f6329c3c1806d0c6a00c403c807700fa1784b0193aa8bc300fc31943b7a3063e1c14d911686f31bfca6d411b82363fb47f7849f1fd50b1e2e78a96806300c43bf934f076a00c6163837900622ad42f0830906161acc4b742c786f200c455a85e10d120b1c45a83b7152d0b1e1bc8031156a178434492670ff24cec65289d514ce24d41638141077a5f4497c43b78caa1a9425c8a44806300c41bc85e1076e09cc3448735007a00ec01f8041152e1e0c2e78661042a01b47bf91310cd6287c232846f0f3a4504b4e857f10f2299c4588a7e8c671e0ca0a403180620edc01d87810c661fbc14a83b51f1d1fbe1db80310f0218cc01f83b5224d18ce01d803f288900c6018839d26f20de4018839d076e0e7c4fe8633126900c61bc979700622a5a35bc3332a5d00c61bc979711fa17841db82730d121cd401e803b006200fc3308215285a12ac3f9883b18c253bc21586b70f06445c80e8f7f0792447485a815904c2642a35bc447007600fc0209127221e3de436086b708ca125c50f43b7876e0de4bcb803b007e22f44b743b786f20edc4b7866d13cd0ede1db8669073a178434487810756253c1de827706662314a9788250e021ffca0b89668bc30ae42f089a106f2269c9bc82b906f20ed44d345e185720de44d389990bc208543fb45e1925e1a6c1bc82b9134e01dc01e803b007e010403e87ef073a19bc4c385e11ed2405c23584d12031178615c839d0cde261c2f0899513321bfc2e7803d00820d1cb4e86e3131d1fbe15c83790fde269a3fbd28f12851fbe15c803b007e01041da866f1ef2447c4c3846f0b12448a3f4c3a108c51f863f484968d670ec4bf84633807a00ec0c09960894b0ec41964463877a27ba1bcc379007a0104252863311a6499c2318ca52d3a282a231c58708c518ce231857106f217ae37e98a8894b0de433d84630ae2129465284bd0cae0ae401e80412d3a263c99d89bf0dfa62a446d88d3111e4a6c3528a1d061627acba18958894b12f432b82b911d22394447878d0d4a27e43a68309073a5fc44cc830b12bd118e231803d0082141c29e83792d3a141426f85eb0c66326c2528a528c6723ac3c795ac88c700f402084632d3a141450584df141a119e37e95ea88c70de434d80770076010403e87ee86f30de437e82b913421f84a2688d324ce4a6c50e89f70572268499d89cf26b624b21f7c3a50cc6173c10a846718c2118ca6888db283a0fbc452446388c611bcd04863288cf0e94331888b112a20ec45387f711b20a9c23394d086f31bf445d87e105720de43598811132a4cac4c44811807a00ec2bf818d0752071a359c8bb0dfa0de43f086b312be2044472878d13f120464b4933b12964d8448046b391761bf41bc87e10cc600f40208811074a4a0c46992670d661c0cb4e8a588d674cec4e386890eb601e403b807b00fa579c49193610d6520461d282730d121f8439a94252662236c9f5881108ca3182408d42511b650743f082730cc6085415343798fc2198c1bc8811129e23bc4f9481187422042477c5cf0d12198c39a82732506236c9f5941d114a0e9410a8c6107df119415343798fc2198c15c803111de250c4cc8981074a4a0c10a827506f20ccc46d88d927d650744068c6129de66041ab835907de0984464492f857200f402087032d3a263a45dc03b007e0ec445e47f58e06165caf347e1857200ec01f87f5140e1f844c38953125e0ef445d492f9422197415c8987007600fcbd788bb917627823f0c9e512ae24bc3f08a3693cb28a4519865d125e28fc1de8a5f13c928fe15c8a3e94bf00ec01f88ba94670ae401d803f13320ef445d89f29453276c51486250cba0ae44cc8a330b321d8c4729285143a4fbc4f94a29807600fc37e8a5f145223943c68747284615c41ce97f32a2d297e020803d0e061c04b4e801900fa104c52f8a5b8d1a673a503c7f5007a010450d896b0ce62a4432e8a0714b61c0cb4e8a62940f2a4432e85cf057226841df8a07139d296e37e82b913421a24bd7948f13ee0e7413f9670947f26249968994946f4cb44ae49ef84ee66e236bc3a30dad27964f2932d13dd1fd633282b90fea1c1451b89a1077e1a2437e9894946f01ec15c801706b6090c3a1803f28421e0c036866b130e284450b83bf042a08a488147f58dfa0ae401e80410fea2684941969d0d12234c5319267145f1c0c2cb875c8feb1d0c15c801700f61e0c036866b136e261c3fa95d713c20914b4a4a29857261049828687131128761de94e8940f0ae44d086890e6a00ec02097430ce627dc13b83bd29d20e84cd788250ae22294223849a93cf1e0c03649db8cd619b44a949c3875a5fc24dcc33112c120069b487cba60262a22fbc32133e516160a0836e89a723a4447990c86f31c14cb942d38cf61a8a163c9fd26b624d215cc2d3007a01042698ca72d3a0de45338703057223a444785850bee25bc13d9409156a19ec32a82c70c061814ab28aa4858f00ec01f86a10d4612f418482c7143d17de47493eb29de)))) (q (q (ReplayFast.packedGroup 6 0x12d426f811b120625a44a94903924a2454037801b003e01cc2bc846f12724a3c10d80bf120608547bd411b856a25ac03a802107fa246c26f8053009a25a408d496d8b6651424b5c2b509be51444b4c95f0b65259e083814f2b29257e029804f0a8e255e3888536856b16c415a895692bb41f42509082856b257415a891b12a624842ba893892bb0ad448d8953124215ccaea891492b3170487749578b622a2c528859112a615cc2ba8a272baa2b224a9c053009a218a4a7d453283e23324a5c27507466684a1149438a4652d249acb0b0af22c5a497c6870b321354226983f0a361704254492d852e39aa491d43701ae034c26784c901421a44bac49018b3216445a448fd887a554247dc3df083e0fca477c03301d21e5245dc427007203b40ae879291630f7cb6f4895806603743c54855b0fe16ba408c12d2ff20f023fcc4dd0e224fb23fbc71f0a6214dc0a085b08bd317a43f7c85509511f861b794e306e51e7607296f88c6719f44478857096e6262311c4490cfa12a22f0c2dd05b2457a256cfd11f960b5c7f2448f8e22278a22ec31929c20bf496e976a86ab0e7c13a8333042a1bfc33088db11b2234c9f5941d101a4a6c63082a133020d5c1ac838f085609740ac848e857310a41f8407d82aa054c8e1407b83965cea03cc155025d01de161975f059101b600a808b04da1ca2020c015254a1ca201fc1ad0342077a01ec0e30942032201dc35f2ced00c601980e52da5006601c846b084e51e200bc6350c8a0b2a00ac019057200f400a803b130d0056020801700f60ae403c80312732091401f8014808301e4018939900da01ec03e8622807f485c1729178807b01e401893990082006401e803b806201b401d403d942e181450840158572005403b80d5007a00fc7e28fad069e3f6a168c6fd05a1010603680310032286c01dc0770076010403e9603099e5312168c3a1316501e63bc8030803300640368a3d097a006403c89570c6601dc03e806d08be132c01e803f0082117400c8ca7148a01b403b807d08be132c16888b70f1a0d52168c019057226240368a3d0cfe329c52286630d4901e615c8019131201b451e867f194e291433186fd0e6601dc03e845f099600ec020807b051e09cc1d2830b065a3e0c8c58e9308de11949994019857201b403c89a1096e19f465389a70cc6112403b807d08be132c0188017007e01ec00c858d095a0d5446d8857111e12a435083ff0c060b44c168245133a179c88344ad807a00fc020845da25e40f41a791b4803300c4a4e801886ab198c37e94230e8e11bc25642d185720d5200cc2b900da01e44d084b70cfa329c4d386630dfa01dc03e845f0996005406a803d0076005c00c803f008201ec1228415133a046c22e82d1094e3e74822913922da11bc2f042d1857201b403c89a1096e19f465389a70cc61bf403b807d08be132c00a80d5007a00fc7e18fa905a23f242f0c3530e9e179caed445d994e0ae44d386630dfa00f401d803f1f324104899846f06a61d3c46d888f0d420d562ee899880f301e425a807700da0ae403d85e1065a01f422f84cb002a035401d835506161e7414a87e11ec90d56333827300ee01b415c807b0bc20cb4345844900fa117c2658ca7007a00fc74b902522223a4c1aa835324d6117445b88db0d4a508c55a40798bc201b4653896b00f225ba3f0c03b1f060b747c845e1896a01b42f0807700fa117c26580150572035401e879d0fc23ea41a78fd68fc317843ce806d194e2ad433186fd0e6601dc03e845f099624b43f082dd05c61fbcc4288d328991fbe01e8dbd1e823a4c1a983cb1dad1f860368ca7156a198cbd78d2d13ed1e760368ca7156a1bf4399868b00ee01f422f84cb002a0ae406a803b007e010472e912f1f863dec237944b11b6605417191288bc301dc03e806d08be132c00a82b901aa00fc25b85e11cba39847e191290cb20b741719363310a22d22f0c01500ee0ae406a803d0bc23ea4824879d20620d2c815479d879640dc16e90248bc30d4c1a783b1235101e625b865900ee01f4036845f099600f401f80410e661bf403c94230e8e12b4237912f06a640f2256c03d007600fc7b583531ef50b4601d80411fda11bc7b24079896e1964345844900ee01f4036845f099600c400a82b901aa005c03d88db11a6215c44786a50d42180c03c84ad1b160ffcc42982d05a209147e44079896e196416e82d51dee6212018c06d194e00c415c807900ee01ec03e89af158a2af4526867f0e661bf432b84cf09721e745118449289a236c44786a50bc2280c13b980b27551e766538031158a195c15c89af0cfe00ec01f8041092a15c4c5488db111e1a94184830b12e619cc3f046b386165ee2319c3090d65178601882b9135e0c2418589c312e50fbe1dc97ae858f1c649f8406d994e00c403c807700f601f43c1806d0cd619b4163835b30ae18cc56289732756288c399827307de1a14aeb8aac858f1784020803d2d3a01ec15c8017048650843c18ca700da19ac1ce83a911f61e7416389d5152e2a9450f8a6714fe0cc437f87ee8f3b01ec15c80170486508433586530dfa1fdc3ce8999130225e44ce8987131e26542e783330fdd1e76653943104e61fe44e389cb0f3a26da3fcc2730ff2278450683b90aea66ba3fcc273194e50c440883ef0d0a0d043fc8a749023) (q (ReplayFast.packedGroup 6 0x2e6c33b93991772615c5dd94cf0b1a2b5cc1b972f174e2ebc25c8405335a11343f74aa38b4e55d246ac5cb11aa1d3254eca9d17252a8637c84ff07da031a54fd35b15ad2a769ec8bbc95331814a774a97867e063c1ca4a93a3ca41141a99138914f19fc45347cb8e1a4fdc9cc98c50e510d2621483f285a30ee416843478f9632921a2c347068a0d248194347a0360d1c8924a9186662582547c0eb04be10c40af9372951b05440f64a87b1c6140253fc10b02a20e0c9ba81ec94eb0a54b374a738be6099c07a82f513c2092409a969e94bb196444797ed1149293607496f88c530e8431448d78b4a060c46b4a35adf611acabf4763821605da3b0c783272d084e2c985890ec21d8c43c94f8801f0984cbf400b84a2003c3d780c30012002c1094a158a46272e0e997c68193128c064499b877a5422497c58910ca4e54202892e8b13164c47587610b2623ac3b189cb0d0e1c0c382859311d6658c4cd85890c2e1d6c4108c4319ba09042c28b329397164c47599631336162434394c2933723ac46e85930aea53da30cc4352eb5162647585930ec618642c488eb0b261a1c443899a8c3318642c4859311d6185c4438c628c33164c475934d0b12164c475861719e6506430c4589b13616242b8859311d6658c46e89cb142a4d343b087630d9e18943a3899b19ed28562c988eb110d27f63878a5b0c2a0ffc393853d0a35272e2c988eb0ec615c447588dd0b2618944e594f50ec1272e2c988eb0c2e1a1c679499bb16e506462248df83e20f5230cd8b70ec5185e34099aa87671634a6785910b260ecc67a44ab84c660221d9c99b0b22164c2c693d3166e4d6c64382770282294438e82cf313a0ccc4e583b319f21a3430b861913de022c0fa81e701ee33bc2558cfb0aea0e84cc689d4895719a43c086c8876705049ad8c87139609dc2558cb913fa237c32b865b19f62e8c1d9866e93fb0e844fe48dfa6b6321c199838f104e237cad889fdabaa33ea4e5c171252112ae167898f26b6321c13b8737089619644e58ba306160e7c2558cee93974a3c34d845f098e196425e8cfb2b620e8446d88f707623b5a30cc2390c324fea4e4c44309a1266e2c8859319ea16442c993d3166e29445ff89658282496c120869529fa104451b80cf310d249e18597e291ef1cdcc994893817a5fcca4c484ba9e227f4986480f83f207dc310480b8cae544465242c7806600e4163465f8e1a1caa265c43b0995178e01980390892196425b84748b0703ec19643b59146202a1d7c3bf13950b1e25e8472834b069455182c714e6160c93742c7858e069455183af0cde15cc50a43af834a0ed455142c7834a2a8c01b8039006a0b1c1a08333075e285454686ff251e19bc4b2839d08f3203c63043af806600e422583af08f2212c41d8a8d08bb00dc01c86ff0bc50ebe32f8a8c858f0694551928f034a2a8c1d78965034a2a8c019803924fa19bc3298a15151a112c23c889318c1069616386fd03490b1e22e83a512c9069622e89650cca249c46d941d006600dc1538273133609d41a088f714e6234c93388d9101a28d401a83590dba0cc4cab89c915565cf4a8782c7034a0684b068f6891ef249c46d941d08ba259433288f7006600dc2bf8a4d054e09d45058340924f1174941896488bb249c51a8033007211741a094bb142a1124331857908f2213446d95b088bb249c18c9743074e4d7c22e985507a1249e51a8033124e2854331857924ba213446d86fd2895249e53a8a9d0cae249c51a8a7f15561de438698372e5e297453986fd135d29fe53a8a9d0cae249c51a899b265a29cc95187e9068129d6019878326b20ec405e834107423e3a526c39d11ee0e8c1a0857f149929c61df979e94df042c0ba43138492092c044802d0829005600a8312848f00541234a6b802a4952533c0152d11298e00a96da8c4300543104a5f802a5c7252cc0152f99235e00a88d694a70054cd44139802a04e2526c0152955291600a9482947f0054c554a3d802a57da51bc0152ff528ce00a97bc945300549904a23802a61b2276c01509d9287e00a9882943b0054c014a1b802a5f7a50bc01526d915ae00a856a942300549d94a0d802a5d02505c0152915281e00a925e9407005495249fd802a526a274c01509d127e600a945493ef005497749f3802a4ee24f7c015274527ae00a931e93cf00549a149e5802a4c5a4f1c0152201278600a92ae805f0054017408b802a022a4e5c2291395276e7c78295224d275637d92e0939f06049a049cbb35a4c6cc6448c18b9e1bfc46049c7b2ea668a4e1d4e5334926fe00a8441272526de0a9812c935f163caf144bf8cb212fa4a5c6651295181e072860685a30ccc16849a78e6e65ba4d0c6fd3159056e330815a8c4712dc31146b184ea1ac21abc6fd06ad26763328cb29333190cccf49958bb65f9216dc41f05b512c617a84b08c2f1a3430b498f8cf665524afc4dd12bd0a160238284839b0734aff4989863a08d417e4679804a609a317c7370c5d0ba633c82e8930f1c74be449818e6660524bcc735320d25ce37e979a92df1cdcc09496b8886569a4b4c0392d91254e32c980092830054222826d2771006623597790f4602bc001800d00312496235879c8c531e3494283332b6218a41c44903863264c215ac4dd0a8e140208dc941056a246c2cc896b122a) (ReplayFast.packedGroup 6 0xc060d78d8a83eb35f429a8d7f1b02153c0fa83cf0a9e3b143928f5d02da193432086391d421b1c34f83cd1e020c04181837515e20bfc11a8b052a1a0d7c6f5437581023c0439e86f10dca193431c8741059e0b7416b8d971d06034413190e3004639a4c0e8aac86031cf437886e50c9a19043a08601060226943978aaa86073ba47808ea10c9a190431c96b5011635bc16480f3052e365c18182dd16cd07d66c08d7d0de21b9432087251eba3b1466d81f5009e0144029980f1bd63a0c1ba8f230bce0d8c4e641f582da07d40454cdb9b0235f476287251eba09840b685351afe1bc43728d851bbe07447068d971e02025c66d837104ca3a8434f8efa99b7038c0a3970d021a3c8c6e48cdb2d7936166be8d811bd63c046c28107021637240cb8e0c9b0b3b143928ed11eb9360629a873f0e7a07c455a4d7da7aa14d66bf85351b0214d41e68ee90e7e07c46be4cdb99b61eba29ac5351b0a072c0ce86390e7e1d0408981952faa009c0cb86ef1b0e63e229acd851afe14d46c585bb1b1a151c7034d8d8e8236441a68db51b860e0c2928d8d1b7536463a08eb31d7e0e0c2928eb71b1b127c0f88b0c9b173b141a68dc88a6b361429a8d8703e2530437886e506e2362c2a392da9b1707e45cd4d878dca361c2a5872c9b0f1bbc3728445087214c26c2c6e532913606c1c8d811eb114d637786e502ca05b429a4d818b6e3d825e9c3bb077a2f4a6bfc1f11e761cfc6bec73d12c7258c4808b369af73d1472585bf1ec135e604883df146935de72185bb1c7535d6250971b0f6a0b6a6b9c2d9052e1eaa6b8cd711ae6097c12891529ae735c48a2825522f935c6129826104ba452a6b4c08f1469358eab588fa94bf059c52f4d6183b214c26afc2f5048709941214d59a97e00ba6aad17b237e1a7c8e54d4d95f20efc5724d4b8e3614da358d88f0d61002e16c800a981b30348584ca3ade6328a649cc93015935260ac879893b71dc4251849f1fe900662138018876f0edca2289da914f09dc45346d587f200ba345c66504e61ccc226868b1a92229443b88db25ee1b54a634d498dbe1b4c97149798b321a1c33183a304ea494c3a686d912f2236a6a3c1d713f20bf26a2c4d528d664ea36bc2750dad350694d9267066a0eecae8435591b64fac1aa94ee9a770624a5f4d2f8ae65c8a68cc6653375341626e85450a0533b639b84bd08961a9445b9325322249aa535c04d14d5338e21d957a99b7098401a81592acd3366011813b01a11026250971b0f6a1022668c0fd08765bf235ec4430d7932d622f8c7e8f53211c3d44cb382061afc4e44cb185ea5102616d5a32bc9235e04298a68fbf173c19987390e0e1f7c54c47ef8fde235a606d0ad0b7e424a5ced08f06be47325c3cb87170a2d8c5ce8b7497ab2f542c9859717492f565db858f17592f16ba88502977f16ac0f148d791ae2e325decc910b1e32620f9c1f302dd2eee07a808a97730fb4ae480c728252ebe07980f507b12e9e027805106dd2e7613b95d297370144133808a972705043f041238662048a5c3c67b0d122d9a102c205043d2dde301848e92ab3e344aa829305363e124aac9551ef92d96ac0924096bf1c2c3714b5785362b5e2ee8192958b020c044832c957b53cc25e84b918d92aee8ee8383214d2ad6ba585970b262ce2558c5bf0b7a48e22abc63d0c6a155a46bcb61077e2db23f7c7ef11ad2ab65588aab155a2aac57b4ab195c62abc5af821517a92abe1dd8af4955b0efc58c4aab877a0ee45844aa585c24daa110d60d04420c7417f4a9f8212041c82a4a9d94b22cdc2ca8b3e94b316642cb8b2a93bf4f4c68249638b32164c596494f8bba10aca8e48d796fa0ee45b547ef877a0eec5af47cb889615cc2af47458c4e1b543a2855a8eff12f4a8a46778b1221e4c6c457d83e607d43104193994e2ef43f7877f170e15f46538bbd0cee2efc0c98ad703e21f2c5d788d711ca084c1de8b6517364cb42fb94d891af2ef43c689df07421d2a3e5c677177e614c0c18ba717364c4c47487cb10ae0ef45b297c1177223349308b928f9718a4472477f953e064a2bec571194e2ef42be8bbb29b2329c5de8677177e064c4b189df068e2b5c5d38b9b265a235c5d7457d8ae2329c5de8677177e15f40da83a90bee2e1c5b28753877a25ca2bec78311be2b5a1c5c45908b600ba0c9c19307161dfc5de438b832619dc5df8b7712c615f45d7857f14162e1c1dd838b0f062e4c5dd8579097a131c901457d832619dc5df8b770e0a15d42c9878317764da4472878d0dfa61620c9c19328be2ef21c5c677177e4984a2881710b1a0e841c5419396ee19dc5df8193170e0eae1d086fd32bd064e1d58bbd03261f2c2bc8baf2b5e2e4a0c9c3ab177a19dc5df8b770e0a258c2be8baf03262964930858d1726277ca2688d324ce1d743438b9a8afb0eac5de8677177e277ca4b93e3174d0eae33b8bbf16ee1c14bcb83ab2baa1d4c5dd9377172618f42b8857d072e2ebc0b885930896535c9b4419383262b5a33bc7790ced1fbe2ba8579175e2e4c6138ad68f9715d42b98bbd327a2e4a33bc677288e2d9233bc67716ee533c56b85a90b4e2e9c5d78b9b0f964e645dc47cb84524f944a785751539036606c80d7004a020412146778e321da431f94cf0e7a19dc111836f0e564fcc3e596d104da4e9a33bc7190ed2))) (q (ReplayFast.packedGroup 6 0x232271ac1012d6538be98586a49c47195432d819293b703dca3b47739c46488a3b8c9db0ee61dc2715c0e701d24662713c4830391388e2538ff8807f00fca674e1d8882125270cc1930c0a2f0a709c26b2aa5383e06f80e51ecd382e2bc8573181100fe05d84450ef21a6c9cc803f25ca0f6201fc0bb0ef200fc9cc84450d36066c97283d29c134e64cc885049c0f0ec40e440bb8ef255e201fc03f24c202ec2d64769874215d45c243f98ce60b2205dc03f0ef21a6c2a7858707f202ec267876909f612540d583d49b5305440ae906e8ed31a6c01f85870ef20fe4c7940bb817607bc0e243f98b0e15442a7870d1b52133c1fc84fb036e12521fcc5870456161c953873d0ed218d4321956d331262f40d895832aba0fe4c518e0903bd36a62c3870d017607bc0e084fb0ed218d4c784ca386ca0d8c8d94675a0f241941ae906e8153094c8ad403f807e1de41ea80a90afe07c42d640a98ef21c3433a80a8975f3fe48ca80e11c0d2c7e51085731505237e2b98bb48ceb1de401f88de8a0b53946d440a98ed261f432196f2807f14143bc86750e1a06ec58f84fb0e1a61f40db81ad09e605ac386873d0ed24e6401f86450c8618fc15e8ecd042e0fac054403f835a153c0b598a300da00fa58fd6f30c861da233ac505035a1de41ec45e19b6a2c9c2ba8b1e80db03d4036450587621de42f085ad28ae137c34d854f0e7a15fc65185050c9e190c33a45e18ef22ebc38685510a9e07c42f04baf8e1a1de43b4863f0aa21cf434d81ef1c1656945d781de9c174e64c0d93f29bfb187404545e1b14601b41ec44ad8bc212b46fe91848153628c0ef80a91c13568c51b81469c0f42048de916b1ff2002e0a9800a8137026c05f445788ae02a2556c1e503c603540b38aac892718dc32384929c0718dc323849a9bff27ac36a82d49ab3581c54b8d589bfb0b948a34d95821a62e2005c363001518060b386009b1b36346ca910d04b645f26fdc15d12d1369686f8e1b1a9236926fbc26d177517862f084ac859718dc32482ca9beb137cbdd945131f137ce31b8649059137be31d94b6883318d4c3a42bd886e1062156c2ad057937b62e785d11a6137ae101821e9bd319eccee4de78aea1a2a15fc4b918890abe15f82ae9bcb10946a44de3959e0e8456e42d5805e279c1f5429185220b543d54dd9a6ca4b44b634dcd9bb23734818834f224137861d889f707a137666e6834d069640625c0c3a1074a2e026ebc6570cb664226eac6572bb6374e37e99a29b9f05749b84dcda23240ac1a991a89b6f00946db4dc7864637161d883d08ceb0fb406396cf0ce936366ca8d8c9b2311bc6c84dc3804e5fa26e0d65133fe064a6abc0c70586355c7468ea316ae393a6dec35f06ca453a6ddd0811b730d7c7a44db7805206526dac5730af22d1a6d5c63d330d36a638c87e09b4f025c3b34da38bb2504a6cecf112c9d36660a893bf03d9365e9e59722813f027cb874d91aef236440064d9584be095c12e8d712235003601c87970f4611bcb6a800d28f136463d195909b1b35c46c64d8f840a087c2ed86f89ae34b4c6b84d8d84b2098488a4d8b80724dca6c3c0370bba10acb184d8580a209940454d818a1252225b2c5bf0b8e4672558cab116c935866b085369aff023cb6146a981da1aa251ac427146935f621383f2977701345dd4d7b80a2022a6bbcaaf17b535be0fc93a89acf12f425c8b1a9aa30134078808a8d53037c7fe46a78d5218943534cdb8b8a466263ec57511a9121e24395c895af014c219808a955b008c0a34a4b8fb24d92059c297016528b614a8ad69133041c098484387d214123b3d9270189193602587668c731444b4d46018226051a29dc587098d0dd6296814a86032264190886a83eb07d4180853b0b7a16fc1ba8aad1e5914ee18081f51e7637242e385c51e9613e47a9430183ea0c0476285bf1d750c060fa83010b7e0dd430081bd035214ea300c34d1db514ee2df8d6701ca055c701853582125b9a180c1f502ae3cec2e385c51e963d4c18081bd035235bc70681092a9a249427b8f1286030d3477441f5860207d46bd8e351c8635dc2db8e3f0a6a03a46a881b9037a369c711834d1c3914d672185351ba614949e84535945a38d429a84270c7114d636684f91b4d0c060fa853506020dd471a85b71c7d0dd62df85b91e650c0629a83010dca1bbc39f873d13be14ec0b399c706ea07d46bd86011c6a3c6c326884318fa336c5258ebb04c21c9479f4cdb81b603ac07280df01163a646b38d8f063a560a63ec157155b13e46e04a4b80964dca421c035006637040dc8d668c9b107c27b8f0a8c030c0437286ef0e7e1cf429a89df0a76059cce3850906ea07d46bd87410b7e38bc24f8601108628b43268e1d02b2369c0dd81a31c4e388c6f9838318fa321a516c7251c8e098470e464d893e16fc326484381b603a4077808b1aa2386413481b9037a384c6d383531c451936210804b0f1620f4b7b863989ee38aa300c73f0e7a28b42c98a4a8a6b0c040fa8d7b1c863cec79185c501da012c2108f531d8a05743928f5d04c24dcc01a80331b9206e46b74375860207d420e843d088a152c95a93d10096390c79d8f131eba3b14076803910850c060fa86ef0dca14c49e88e431e76171c7a541f583ea35f46bf83cd1b023d2c77485c106023d4a181c03928f1) (q (ReplayFast.packedGroup 6 0x26c67180a7014a06040c48ab52e1e43e4922815f01ca19bc72090050d6a023c14b9a2117220b3c3608f48814b1ab40be866f0136338c0538f1d1c8202fc0528c8b0c323c6c1f582972cf62e468d0919b0b7a42f21f5cbd521f24914844922d01ca144c5d68b8307763662052c6ad02fa19bc04d8ce3014e07240878f1d017e02940f381630d6a0a5c5c883eb23411ad65ea90f9248a4014072815f011e0656b1d81ec814f3e947cf85bd1ee502963378e41156a06547a980a7014a1ad42634ce382fa1ab478e80bf11be338c0c085e09c173dd42e18fa099c73cfc1cf8e0b0ae631e25c8d60119c5237e5c888df12f93c9ebbb94dc8d5b02fc2d543eba74a0fac1d08bbc82fb02fc0be86ac9b870ef496f417d82fa3cf40e48127021e370c36a8a0313ee56ccc7046d58ce637bc9ab849b050209f436a4dc382fa131a671cce312b3280cada417d817e05f4356c5ab0cdd05f60be83270cda02f4a3f81c91bde0a0413e810f0daa126a0bec0bf064e19b40be827f0592067c6e143eba87e0e849d2417d864e0f6c356895902fe05f41f58def033e141c21d96ce87d70c9c3368dc3033e22f4164827d005e279c10e83eb010213226e1cf27039125663368dc312b2141c0cf810f05920a040ca4f47a59a4b3cb374f1b9e9a3c6a7a0cf4116b5115622a84c69e43137c28044d389a6658a05fc0bf1e4207147a399311d224984bf3845b2de53d1e79080bf038a070cac181df07a2058c07d8f4704da4c8ca484f479b2a605cce149998e1e266205fc0bf1e8d3c8605f8f209e832c141dd8b149e070e945c4496d9e062d6a04ac96d1e8217042e190d48127025404988a4817f02fc22a96f3030602fc22a85b3289d02fe05f84c68ecf037c3b34f4fa38a43d4924921f1f4209840ae803932153d367a685bd0b6a43627a6d2090b72435a6bbcd7715c5026e07e809a9e932b14abd4f3dac5e067c28340bf941602fa1f5c43b086a0faa790d9850cdd3bce3328ef292db3d0490085c521ad02fe05f82a9984e25b205fc2a91e7a0cac79096f3038a116c05f4f2183063c847a3c5b30cdd3c863608f4685533cf41548f2103893d1e2d98e408553060c79e84df0eae16cc54e85670cde193ca1b939f09be159c33782a91e3a4f7c7a38f3f3306436c2e1920a9e8f46847d282971bc53d0690492030b8e436279fc57907420e945bf4f3d8f0661e2793ccd10a0d2566ae496370d8d133633d84cd0ac119be4ac8f268cd31d64334866f098d2a4639c8a90929f253c79e4f1d9e3a3d0278dd0db2416170c90749c9b0362722720cf1b1e7d01f6720807d20b13d068f490cf0b7a47ba79ed1e9219e171c8f14f279e4e3d042de85bf24693c9e87990f90b7643b24accf3d12b13c767938f1c9e435244b7992d5010656ea4a7cf210b8617148f0425b84b6253a7a2c27d005d3d0691d85c724893cfe87d92470b7a493a79bc5b30ad13cb696d8d9492b33cdc4ac90f49e373c6c7964f3d8b6a16e42db90ea9e6f170c2e292369b4f037c6d34f33a64e57aa796d0ff0b86492a793c5b50b724332790d0cd0b82432a78ed0d10b8647aa78dc5b50b7243da35ac6ad0d69396e31d86430d91361e0638d8712d2396a78bcc1d277a32b278accd5096a33e26b2c0c708de11a46b24f13818e0fb405e8e029e1f3184c9b8358924703dc49146b58d6a1942705cc710af2325a5f8ce0b17e215d45f94f0d8cca09d423d4f0b88825d6a70ec43d1c393c26063842b083e3c92783c23506dd3c1641397469e072c541de8af09dff2d142c88b328e8b1d343a2874a9dfb15d477c49d593aa19744d388da9df34c9c3a588d326a6499c4684ef7a92a21fa77ad28713353bce32e81929db72c9425a8b329db332541dd8c529dab164c2ba85c89da332a41dd8c669d9b32a41de8c189d8709a4a464ebfa8660bca75ed04923820d3c89d4ebbae4654f4685406d809a01b217bc2f725393ae6272984a9d6f16dc2e290fe91e7195c98888f28ed7195c9aa47178e2e1daa75ac657261e23ca759c69b2c212abe55783bf15c53ac694a8d0a881310842044ea781ca3762751c3df083e102a750c83d08153a7e0a88d9d8216367274dd3bb0f393a66085964e944761a45114e9795f616645844e95946e0dca00cc0e90031271e33d89c69d271cdcc124aaf87722aba064c0e30191249e32d89269d230ec44814e8f8cae647244ac045112922c620f88b09d1b093ca9f4c8b83ae322a44cc14f11313a1e2d397dc9d071964c0345e98d0617a2522c3b1315d1c6e38d8a44943b1cfc50e4a0d8e82283251fc71b147d39de80d82951ed939d69138e750b7239da737d0531cde473273fd18920d20d7c8bf4d8d81ee4ea26b8cd711b1939f63eb93648ec7025c3b14e7b86be0d748304e7984ba373a73bd0ff0b6e43c273ad0ff0b8a4902737c34f228539b60748bf886fb473490a905306fa423a735d24124a24692734c36f17364fca276d88b09d93986217860e9cbf4ebc2cb967c912322440e04e5d9cba3e5c2348f9c9cbb11b4237921c8c6b18d431e82fe9cb35834a4683709caf43f485f869f21dd394651b98229c9f393c07680eb232d393e85f80ef21dd393607680df1ff5392e81390510d3e4112723d18123e61a7c8f24e4182ba05448354e3f874a0e7c63c4e3b84d25834a46874887170e2cb7948c9806a) (ReplayFast.packedGroup 6 0x35940d082eb27022c7c2ba8a0e8ddb031c20f84271e310c5e06580c707da17b430f80cb0bda06dc00983170882031c1f686472d323c2c03782ea8c3f06dc70145ed819608aa18bcca7062e032c06383ed0926004c2f6822b036e359470b85d70bb2151cca985db0c3e0ec46b8821f12fa37047448dfb33cd187e0d09380862f17b406383ed2cbe385c06585d70bb2004c2a399530072176c71e8f1f1d3a57c47aa804b04be3b040ae825b062e5c9c73245ed8196004c39282ef9eae39242e28f42819706ec06582ef0f0614ea177c6e70e52591476440cb85de1b9c06583cb0e510bbe06383ed0c8e18dccc481bd1c2e032c2eb85d90026151cca985db076235c410f8dc105de012c79299d93422284a177c195018e0fb4b2f8d8a83fb175c2ec9953018e00e46c49372832b055c0ae8dae8197004c39280cb0c7e18dc2eb966b04d61b24b9840cb80261c9476440138dda2a840fe81a3019658ac2eb801333d6161c4e440139cc658ac17786e70e56176c2f6861f08723b7c6ae8d4f1af2666ccfc8013032935e66a780c71e5638047198df11af238b2700c28f1a9e0bbc00993cb1c0117b63248e6305de58ac31b85db1c2e3b7c6ae82c91a9e666ccfc81959c0a17b4048829b03290b2e1658e21018d398e0dd81fc9abb06e40fe45ed8bda398a516c0c71aba39545168eec9c7314b40a44e01818e59b4b3c8e009a9f5a2c6a74e17802638cc0778e169c2b077c43642ef9c2a0bbc71c4d89809601146c44f2b818e109c2148f2a9c8b09acb984e219c2238846a78b571c893a369da8f6f278d38560b0815f1c35134603a806f09a1374670a8dd100c2031c01c964b0f2a1facd098e8c9bb7376c70d81531ba1376e0a8815d1bb5217e250885ea033481c2e3920ca02f1aaccae46758cea0d7c712500f93ce14022b2c73f0ac93ffe07f832c9ff30dbcb0482449947458c65190789fdf0b745784feda3e247b42e091e69fd7122cb134e139c2648327f2c547007d3f6e2d697570b613566a9d85ac892308ac24841919ab206440174fd784aa193273dc035007240fa712c36522a9341621d8d0485db1a24176463d8c7a500a054c261015136f63888e24890317cccfe43e589020f922a4cdbd1cf641aa0f9c54903e53f4638292729f97137429b4fc98e3e1f827d6c1591f913e5ea928fad1f2d3f260a9900e89d314cc02984e88ee71dcc24f84a31fe53f1607b92b09f8716ec85d424984960924012808101a93ef66b097e09bfb15342a5808a9ac3186c6fe4a0d8a8e13743888d61032228327d6c5bd0b76432a03bc67300ed124624885069f53085433082a69ebb16ac7ae4f9fa70620823bfc5970efe32927cccf99195e12f466e4f998972541a7cbd1e50b8e4342353c3090d4d3c161de8f05322d3e4643c88eb268d3e3625a99049f0b13542c7862e9f071cd4344827324d9217e210885e9eff144c2e444cd89aa1332342c5d10d0a23da20bc02d082d3df638589b89ef75d943984f798c063dce34a9818854b196c185827305493dbe9db8f168a071ba4281461d846e1874bf049d58b9e27527b5c7792f493da6375872a9ecb1134979993a88b7116c22c8307005d14468f690730a2247d2319c6590c6517a620285e895431b9c5504f63a84a508c33281929a8f2e9c3628241026a351a77ac70b066a230a18dc69106365f2a462c3bd1dea23127afc99b1b874a1c6e14f5d93be47d27acc5510a9e27e27a9cfe72362461c83b9161001703840054f5185ba0b948a44f4f8dd61ca2118c23105f93d3637487289087654c94688429d2b51d45cd872897232e9c74a43eb972216d41f549c38e320f4c1b8826513853d265a383a1161d352612e80e11a912a8637a86f31541043e043810e89971b042654f2da6be66ca76dcd671db52ac65588f2c9e7f4794822834d237d3cf613d9628977b09744014ab195622ef2796cab121ed1e86073825d0f413c9e001800502ed3c7604880971ecd3beea1b86b90d5e473a496c0971df51e8614b87a11259115e143845687d70fac8d04e5f867257b2709d2070b824842160c36f05824b6a705c43f1735378eb878ce3804e5c0a5eace1305852ef687f85bb21e12c4e3b195ef2a3d26de1af89b692b3095c44b486d9bc60e7c1d28b1680fb032c03e47698b560792356c31907a119a61ad8d9485c31c4cb9f417d8dfa0ccc23d410f80fe133a03ec6ad0cde19a403e40bf9cbe08545ea40a785664cda04dc09b1ffd0296923908b0a2648ba03ec07d038607143568e410cde0f44360962f024e256204dcff90b8e3ef203ec0bf02fa026c22f86ad1e3a029403e876921f249140af810f033e5f1c05381d7259a0b848024769956a4e945ea8181074650fc5de410fa09a0d348e3407d9e3a117c087819f014e3c6c4ef807d21f242248e380e506be3c9c6e7829b04a644fcb069172821f3c6c4ef904d21126294aa340a58d5a19bc78e809b02fa02fc05281c90ed2277c0878e0b052e0facb0a8f2c8ed302940e486ad0cde3c74720809b02fa02fc78d89df1c160a14087829707d61b04b0a9611083a10ec21a8f4f0b86431c82d90e521fa0d7c289826110d9043e4ef810f02e22c4c9ef8769176a2eac5d084d5089a57a2589c1892c0e1ad601789e729650fae8ce85c3217d0296356809b0cde067c589409b82fa02fc3568f1d0cde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c7664b839f17690a863328c2d2f620a824b9c04f284d142e28a850b210d1436915850d20fd15662ac980a8edf329c660876f18de25cc6618d11163a32fc32b97370fd2236c4698bef111e499c65785991d1e4e0c3018cbc963b2c743b78c6f12e6330c66081f10f0617dcc3d8bef1de61fa24b9ccc1163a07c46a0876f18de0e84ad888db111e25ccc2b8caf1f32131c65f867d0d4a00fca238bef04ee5e141858cbb171e169c1d88f9692e730c44b9944717dd350632b8665197e2e3c3bd987a92e70fbc1dc89730cae15d465f934b19751dbe58e8cc10dfa06041d497cf26b634b41cb935f0dd630c45c7864517de19941d28d2519863a1c3b78cbb195e16346f34d25877e1c14c234cbdaaca32f2688cc31194e0eac6604791af2a35043c84ced8e22137436449af8cae26ba658c7b31a1530b6332942296af1bbc2804b1fa4c2061cc7482811e892bbe242847d0ca12aae0aa954295435b848ef4a679aee2aac58c4a6386361da63b49437274128b69898ce49427024c4014a0d82e205f2349c6932c0527d67bd83da8acb1c1c2f44013802615924f2c013202d27660098efa9393004c95b497d80265baa4bcc0132b490abe00982ae855b004c1564953802630b2497c0131961212e009884a8557004c15549238026248a10bc013042d231e00999c290bb004c4fa4851802664fa3efc01325711f1e009935c8ed3004cbdb44f5802613d23acc01328810bce00982f28ea3004cb68472380265aea166c01305991be600995fc8a57004c29546f58026568a379c01329bd1bb600987228dcf004caae46d78026231a328c0130ca11b2600986f88d83180cca346bb87be102a356c44912a612dc4248851095d19262ec93688c8f1b3cc54463f804e00b422c89e28c6f126429b461f944660820c8d60703210e9e19383a707b518766559329190517b657783bd0681176e00980f51d7d176698085ea831f063c50641f3826e07ca266c59d099905f61d0817c8baf1a2478243eb8a7a0faa282d4051d2913b62ba8f3289971bdc51144a5a902606224dc1030995124e1d386ac87cb1384a5942478112091a04ec09d07c90ede34a861c87330ac476143778aee4c249b486cf08961b6cc21855a862f21ac27642ef8cb233b2110cdeb04410bae37f87de859709744ec42c981d639e2149cba71ca1096e3bc8504848f020c252422b8b36351210ec57912f107f633286d6832b1c1c49740cb9d421e2a05ac85d07e101860378075099d00562c384c88027032c03a806f016a091c00a863700c21d6400a8012818f2c7c2ba8579141d02d632380cb018e0fb40fe8637002a01bc05a8195093622320fec0150c6e1d44009c0cb0026031c1f68493032a07f40cb9381043a2c7c2ba8d65141d087606580530dda005402680c71e3e364c7988d6b07be35a20fec0150455065600a8013035608aa090c3a30f8d005600a86490dea004c0ce839903fa06bc09040cb832a087400980cb02021104123c783099d08761238061002606540b680cb0202110431b87590dce010439499f7099d065600980cb02021b9c39586bd2c55032e00986e7016a08741238a6300c218dc05a80130c92176c0ca87250ef2032c11581ab0592087a065c01303e218dc32482c50a8e08ac2d68ab50356032c7734195818e0fb424986370eb2004c3248195058a08ac0d58f571aca0edc4be424780c2299c00980b50dce07f410ec941079e1ca20fec013036606bc32486370bb60b2410f81fd194e004c0f8886c83fb36cc72a834f1d5d032e0638f5b1ada2d5c73340b58026031c1f686f3210901860098015035a08aa00ac1b5002702d4009821d0e4a0054028825b00a6013c6ed966b00c23c2412d8ddb1c363744708406180a63c2406380390086013c0309372802b004c10e80b5048e0a4c0098a63016a59ac10e87250196031c3bc81fd2cfe0b2c00a85b10a8e277c6b68f5b1cce2d5c77342cb83fa032c14981c483fb02d410e998b0526031c1f6849303fa004c0b580cb0c6e1d6437a80fb033e151c2a78d8513ee1d24aab85ed1b2a38547714293802613e40fe425b84b6098412a8e7084b73b1c1298e84848f040c36093a8843b02d4373872906ee004c0fe84f905dd07f605a966b062d02d605a81fd0bb6096c0fe80c707da02d410e801305d61c946b8845f1a4a091c6ed8061018e175c2ec854712d2654c792964b1b0d096e789821e843b08ac0fec58701690656373863f0c6e175c3648e450e5102d605a821d05d502d60ca822b0196176c0fe821f121e37cc09280b513c907f600982eb0e4a35c42eb85d90a8e654c0658637032a1d6432482c504b617b41658d571aca28b40fe829312f907f670b801305d61c942eb85d90a8e654c78481950456191c37993810ace3444b628ddb03f917b600985470456032c31b8759033e555c9c087790ed2178212dce17018e00e471e8f551d8257c478f8e6502ba012c12d419585d6065410ec783098d065600984f900260bac39280c707da597c70b80cb0072175c2ed85d91ae25a74ca98317043e08744878263051e37cc35d80b5005e04146d2983d032a36b46e5968d1b7d0c5e065968285270a4c14b8d5285d70f6c065c0c707da032c2f6861f062e0f2c18b86e705d60ddc39442eb8dce1ca400980cb0c6e1d4418b85ed036e05ac2228df71eae) (ReplayFast.packedGroup 6 0x145c28c8515200618e4259846d1f5e13ec27c8ff1200e107c4878fc706860d441a588c31fbe220c0db8f67001a383c2e64639974e18e43de804f1f6a1bd4b968fae8deb3ff40278fb500a63fd4289900300a23f3c12981531b4213ec27c8ff1116220cc00c88bb1ece06ac7df463980a63fd47fe842100a2013c61888f11f6a3f3c12981531b424b6425d89bc88db0d3c4878fc6834f10b40b087948077069c860846d20d200ec8cf81550dea1c8c8148639234a207443391a312b642740cc81db1f0e1efc7ea8d712331256e0d390c108da41a401d919f02aa1bd43919029023e1edc3e7881d0a1218e48d292650b5a154c0bb8763011a36ba433c1a71b66430240ec7232052069c860803b233e11b455590688c731c8c814803b233e069c860846d0c711c8e0d390c10e4646640d58f87032e427404881ad230606bc37a803b233e11b483487bf00f21f143e88a6f23111efe0d390c1020211b483485090a26464421a9489257e5a62391c1a7218206bc8d1803b0b82467a01dd17f0076468c0d390c1035e06d43df4437a7320af201dd17f103a460c39181a721821bd48bf843708da41a40a992651d5606ac0cb8f87213a024401d85550ae64694a388509025e1f149dd8d2f015e3f544918e2a8077069c86081ab1f0e065c84e80910dea05b40bb87d509f61e948c6846f2df65c8c8cc8fd5007629aa21bc1a7218211b48348153088210f42228437233246348d3919108d209844b39029035600647c3481d834e430423690691cfe06b45264607974e24320d3c1a719b6468c433909d034640a40d3919924ca16fc8d285631b0e16b20d3c867213a256c40e81a32052069c7c380e526ca181c3ec495ba4ca219c84e895b013e3f524adc1a71f0e219c84e8d65233e4994688808f12b641a4b6281132b3246948c884a70ecd256e0d38f87011e35948cf8867213a20740d190290ae212cc0728ea91d4a13dcb96969b192646343db866708ca4f0c0628d0b0b2a4a64c9c481d9aca467c22081a71f0e0394433909d24ca344475591a30b724694b62892320d23f5440e81a71f0e023c0728d1112b64f2c057495ba346069c7c38d65233e11bc6df41a7a4ca54cc0d391a312b6219c84e819f205235948cf96c520d23f5406f8d112dd1069e0d38867a4ca36246b2919f1bce468c66d84411aca467c6e881711bce13ec8c684f32346219c7ea809724ca16e466d91a51bd65f1c83494710ec61f542d687a519e25b54b138f869bd7379c8d185b9234a35948cf8dd109f646344338fd5012e344428485230a4241a48c8810b025e1f4c1ef841f0f8a15cca304de79aca467c27c8dd090cf37446b2919f09f2219c6b2919f24ca3aac6edc441124537466ec90289b0f35948cf85090a465a6c8344d659b0e37440dd8d649ba340a42e191a303524274b638dd11f0e039468896e49ba306f46b24dcbab42547a6c4c0e501be36247c34dc19e225a9a6dfc4fb231936b608397a69b3b1f44b714d778a1236726a9c36308730544a904417887212042f98416901302444044a4daa8e40a24adc5b92349219e66d91a2903b5ba4814403b80763e1c0d5902903620d348c1403b807642740cd81970f7f460c391c34d205100ee3df872308da41a40a9881d2052552c3db87c30076462240ec4fb0e611efe39181f1231a469c215846d20d2054c40e87bf23452076044810100291efe12680891d56364406e8dac8e4709ac88b834f205206b41a591828deb11b4834810b020e35dc84e446d92b640a4236819b23060d348bf446d92b640a4236815922fd11b68bf895b2052427408481f108da466452687bf103a1bd420e84410886467c8d388672f551bd684e8a4d0f6e20f40f8846d233204040b2804f1d56022c37a918d1aa61c8c28485250a4646448d282db094e36b64918fd49aa71bd48c68165009e11b48cc81010116427452687bf103a256c814810903e2467c2148dad10cf0d6ca86850910cd1bd60b2804f08da4664080808b213a29343df881d03e2256c81486f5233e354c0a4835b1b5b0d3cbd5911704d6469a6a9c6f51aa636b46d9c1b529a6460a6d6d1a5233e16d48d14d53a13a1bd4284919f08da46644ad90290212354c43346f582ca013c23691990202022c84e8a4d0f6e1f3c0f88eab1b661c8c293851f0a4a256c814909d021207c40278eab28be13dc8d1856917de265437a8dad011a37fc2f04db38a461c8a6d6d09d234a15540bb4a4d92b6552c814446d92b640a46d6909d02120f4c8bf8159036206d47c391a308da55345264dafadfe3f526d6c19b07a5369616184191e79364e2218b9a9b1709843264d89aa663f526c3c1eb07ad069e0d3909c9af30224126841307ba0c0a6bbc197205135c6aa697249adb11b46b5d537015d35a62aa8091338135962e191a28c7318e48344d5d8f725cb26abc02d2c85354e2148423231a46441f195489a2305748bf48b1a00e3fc44588ffc92bb25747d943ad875a581c6884d4f8b8e47126a2c5bf0b7a46ea6a0cfa71eee16f47d14185867e0614a394d1184fe0eb405e952a998715fc5054cc18b0e27dc36a4cbf8e0a535265ed39d0ad129be1c18a6e9977042c1b2812c995f0b74d114c6f8d2a4b5a618cfcf06c63ed2616c43b2f5a131a5f7c6f5279d27bea02947513dd2e3e93a897c963b2c741d283a11709)) (q (ReplayFast.packedGroup 6 0x31c026800d00a6095429780b509760d9430340b5818e14bc12a804d001a014c0f890e90d5205440f687d727861f0c25d8365060a5b02028c0c700a20134006804f14a2246c33d84d703e227a4c518171016a2e9c4de40b58776233c83c90dd04f205443b340518086031c0288715016a046c0f0876d2db228ec4c689bd0452458a0f0ca41016a078401f8053009e246c51581f1203241720f0c5a91235046e0638043016a014c02684bb001902d608d80b50e1a078426b87151256246c486822904a9046e05a81e9060e155c3e340b5a5521c540278073016a27ec4d283b904b6274a05ac0b5255208ac484870d131a53342c68715133e60dcb9789930236265a115c0b504560ee430392a9016a08ac13b83b90cfe195cc1b8715009e01cc386972f08d2130c29f85d1096a096c127453f8e2a013c039825b1399130e38a804f00e6096c4e244b58e6615d47b244698e2a013c039825b138108ae38a8341299a16344f489110b4e60dc4f8811b13d902d605a8ca713fd02d69548715009e01cc3ba89ab0772096c4eb4043818e08ac02180b527ee1c64441868f049f26f44c683b913d102d652880b510ce263205ac3bd1236135c4f44043818e481c115869b00a647fc210804d001a038c0289163009e41e4021802100ea243c8968037049e02d48fc83fd08be217c3668155207613ec90640b580a2458c127805323fe1084026800d01c6013c83c83df096a40ec23480b5098511a6234846b242206e47ca44b58842038c366422b818e0954026800d00a612ec17284b510ce08ac4d5452f809a0034029804f0a5d12d606384b48a5f320483f44b584aa0134006805309760b943b8858d096a219c4c98909103a07c426b899730f6628c4c2844d09aa251c0b8856110f621e441388dd129512d6bab8255009a003402984bb05ca219c25a881d03e2135cc3d877713664cbc4a344bba40e12848ff44b5aeae0954029804d0ee200344848fdb05ca14bc90384b512290956026800d00a601448b484a122dd08ae063994e83d3135c48441e1866e1cba08dc4050e0e1a0c22680430aea4f94c9d822b10ee21e42a0853f10ae226c46e84a911c6527c25c84bb04aa23e4a8e40c78ef2031c0f4881d0e860782063c1e10b361e0c3c080c702361d0e4af85aa818f031c40e8862818f163433d895f018e239464d875d0ede343452b40c78e86031c3c685ea9107135c48d411b8b02207408d47819262008400f801b003a67143bc8ac103e22a5432e932d0f0229ea433c051009a61da26bc1f109ad218e2bf811a903b07c43c0c18331451dde54589f1077a265a2cdcca70eee1de455c81e11592257c5348ca511d2239442b93250f02166c510478192be29a40289453150615fc08d818314925bcc466899915511dde0f0858d00a61e043bb8a5b15922aa49c188e910ae257c534859b14422334524459b8b0e046c61385aa8a5f169445844d78302628a0f4c07100de01cc03a893c83c31de4653804d009e220c26b844d03d220742cd852f262631d44728571264a046cafa817103e20782297c04d00a6013c2cd895d09aa15d43df877310ee21e442688dd293e161c5138663096a648c2fe852f2449207665384d703d2220c029804d103a29b42ba89730ee614f42fe8587144d207665384d703d2220c4af932b00a601343b785750b0e1dca0f4c88303d2257c53441e99592167c226931318ea13544728571264a046c2b0817103d1135e4af8ca71106014c02688f10ee6220c0268053009e226454589df14ae2574989870311d2239c44d8861103a0134029804f12ba295c02897330e421c942ff886314ee219ccd6851b2372135c1b1966291e30134029804f0ae222642c38a8b13be295c507895d262612d447592250f1e144c93c48b18b02046a441c783110522662bf96d70306046a441ca4914a229044af8a2b0dfa57ac1a38a310af25144504486780a201342f38fcd094245b2431c053009a48c480484a1247d207628985c124491a3ec2b868f0e2a0134039832128d9168e9ed874c8933168ca2885470ff212642bf94908fa719f498e47bf8b224bda298d56f0a0e126429847738ee6218a3cac5bf1f851df6aa390528e471c2c2ba8f848deb32a41cf8bc68d4701f40cb8f208c7319f422484b7095d0b8e33186870e6615e42cc944d11b6234c426885724ce4974a03934d0eba1eac17186d93109177e15e95710e4d17361d88077a9525eb421d80bd2ad2584403b45338b2621dc474877d0ab5146629984dd31b6521228bc6550dfe177a28ac25d04c21a8a236c2232511115e43b88e911a10f6e5f7852729690d4638f938f0482496c34a95bf050e104451f8a37027e53f21a1c0b708ad0aee2c386b48563044ca56400d801a3f72098cd63023d003600f807306863f1c10d800d05760acc7ef834d1f5e06ac1ed400d80e6007c1a18fc704360034028804f18623f3c1298fb502a6014c7fa8f67006604c47d78899069a1f247ef82b10076039c3269643201904c60068051009e30c47da815306a23efc0d681971fbe3edc78e810b02621f143e88a6f1fd10d460068051009e30c47da8e0f1b310d0e006804f1f6a054c1a7834b1f5e3f7c0d681b7034206ec7df8f671f6e401c78e8e990fa61f142b98e9a801b01440278fcf04a63ed40a980531fea366c6cf8da10a26) (q (ReplayFast.packedGroup 6 0x3b3c0338e73045e1f943f188330fae0fcc03181ec80cf0dac1b6821680bb017470f815d1d59017602e8067056237740a781971b610ac60e582b080cf017402f80670ba637e4756816102b2054c76e8db11bba2854a608d951dca074428485251b063b4c032c4a71b95017602e8edd02c23ab202ec0651bba053c6d8805f00ba015c2ea85d3035e065c0d58ee11bf2356c08580910f0a1e7cb6a84fb1d9d219e04887b38356356a0a6c1971bf101961ad805f00ca17542e8814d039607446fc8ecb1b06025c4338e73045e1eccb6048679a860dac1b68866829b05340868db102b23ab20a6c35b00ce01940a68d430baa174c2e895e52b324b242848ed3081621143f5822f1ce60dac433cead042e05646d845db8b5a15b432196030b6512264ec84c7288612242ed48638ef2141242fc70f0f061854394484b8d0e166425748498cf6649240ec2771005191e46d88e90c8e4da23a7d94d0b951a9e14888768c0b521496b8fca8523112433e8659109a215c44788a508ee501c14887d28bd318142f444518c061a9a1b0c09101d235b20c8ca970321048632a874f11b2203446d941d0666085413a887513420484cc083590c12182c1b0444f889e11443c247898f1259d21b0c361119101460288ff70b8a3eea271c4e3067e1b22407c593097a00723f0c171072d1e5625c87010b3256aa3c0d7c7296a052c0a485070056021c1fe47458aea1d12366cae30d9a2f843f0879517d25e5c5f5880f11a6499c9a9878117da15d44688bde901f2f943668be115c66544a4f989117c51e5657186cd17c21e543f0d8dd17c51e563ca878117da1f8432b932917bd1f863668be115c615c4c298be30aea1e52366c78117da1b34469926726262f7a366c6cd17d21e045f68ca717d61bf494195eb289a2d845f18bdd0ce251fa366c78117da165c6538beb0e062b8c4c1897f26d21b344728bdd0f1a309c5f185750bd51f1e389878327ae4f8c5c795d722161f823c0cbdf27f21f1c3c08be28f8f2a8c5714795994e2faa3c0cbe9097219f43868fe50ef2329c3938beb0c06195c2ba95db0bd51dfe6e186f28eef223c2994775897230ba3b6d4e724e2554c0ce8dc68ecf0b0cab181990ad91d0e34d80768ab71b6c2ad472f83d64a2a010c021218a430c2dd90c68d7f6724694858f1a29093e2b8824e8c7b0e8c13a82a08a0b0b84b4a97430c7a14141ec82650e2a1cc4bb281e90d7e0904b0b45058e260404282463d8c7a0b84a7581652d2a5d0c1d481f92e7a0f4c5628d848c7b53ac17083370c7a377c2a3850d0e6118f699f8395079218f238cc32b09751c560b384d68de71a24cb846d5873e2312366c5970d9918ce38786328d9b3294474888f0e0619ec2bc84bd0efe570cc878a8f00e9022e04586f282fb09dc0be46a382be53fa006c00d0d450d4600683508d6b00344f746a9801a330a15dc00d05751a3e00689648d0700346604671801a2c7a30fc00d0c3d19360068a228c7f003431f4191801a0642310c00d201d181e0068fbc8b3700346b0458b801a37f22bec00d1eb115ae00686b480fb003403e4561801a1b52265c00d09950e2e006838a862f003418b42d5801a0b522abc00d1bfd14fe0068de08a5f00342be450d801a203a285c00d1095135e00689be89a30034aa244c3801a2502020c00d008112ee0068620896b00345294139801a04e2234c00d147910160068a32860f00345144305801a287a154c00d1439096e0068a1684ab00342b5424f801a282a115c00d140d07a60068a0283c30034991411b801a27e2063c00d13ed029600689f2811700344f54073801a279a037c00d13c500be006802e80a7003404540518b8617047dc404f96ca464a026cb65232d00866a28d4f237d007e85f87952171007633d8e2e80372a340a8864d0fb900364af801d004201cc653811b0036003400f8938803700740f08021194e006c0378a8314ee4e0c472878d2e6e29ec00e8021003601bc4af875b00a61e0c2d580512465007e0f8801d0042257c3ad85ab2fa5003608d84d5003a1c0c00d84b30aea0294a4a8541109221fc2e5801f0b0e00742768575003601bc259804d09a21e0c00687671b4e023c45988e10d02286200fc575003612cc00e84d50e06525443f85cb014a150429e84ed00de014c026804f003e1e0c06388731b4e3fcc2898fb082370084653801b00de257c00e875b009a013c5308a6914ae24749c1857503e2046c43941e192be07844f684d71239078600e8021194e078426b892108ce24e20f0c01d0042329c4f8846713fd046e0b89912818f165c3ad8ca51f3d02d632a991a8043257c00e875b0041029677b85c880eb4a5c3ae40738b2e164c52b406f80de014c03a80728087142c286401d803a1e0c021407394b6133a038d15d06c646b2010c01b00de01d415484c8803b008400e40618e1a1c9a028ca77080a28c2010c01b00de01d49fc84ce803f014c02780a4803b0074545801f1592008400d857500a648bc027908b09662a6ca4f88dd0f1e257c536858f1efd008600d85870042289a021c0610035008603780752ed9007e00e8a8b003601bc03a8021003e162c264401f803e01cc338897704362a6c10a9140804315cc9ec8a26803b006c038806f00e601d42648c271279006e0218051003a006c00f8021126202d4ce2405180a2) (ReplayFast.packedGroup 6 0x360c6ad8d51049a4dcc21088fd1da503260618e1f00023b5c0648d8303ba16fc77240c981523a2c02e8caf1d95030e0008ed701523a2c00485d50ba6174415881d303a237e47658ee51b06102416e8045012e3b4c06496130f5a04140868787006a36c2000c0a91d1600246a1843b00023b7407d8e1f14220ac41268df907b607447658d8305ba038404b80c30f5e20bc3f3843f1ce6098c1338ead1ca63bac1a784d11b2a36c207dc0011dba059c0048d43056e000476e85231dca16e4065c4f71dc100de27d8db0800310ec0548e8b0012017407d8e1f039600dc00094c11b623ab4219825d01d6012c21180cb25b214243de814b020a5e9a065c5d30ba2108c0654037806a00cc6d88d5b02c603f4029400180023bac21880a91d16097c07d8e1f0c1e10ca000c0fb1c3e02a474580091a86126c0008e73040e3b4c01b860f04ae63ec7294037806e121c6ab8e528c1f012c075800900ba174c2e892d90f161f7441e840b0a1236549b28db0890f00cc2438d5a840f0f8cac4958b040d00061288000893703ec3078e1e840f5c1c2f982072f46194221fc5d50ba2126a0e5c0a91d1603ec70f8081010a09340e5843f1dd6364c73980010c1f108c219ced307c65524219449b845a0b5c765443f81d60174756860f10825afa000c0eb00ba00046c181dd086716f47724001809217542e882d9045a1f8c3f3878b0f5e000406141cb810a002497581ca845f025c3c240fb8876002450882b1020203ec0e5d4c11d5a36c40e58eeb04d621fa0e5cdb11bf2183c44f87b92efd03ee00482b11bf209340b280a91d1617542e881d11d96360c07082dd2d221ebc3f38841045a39cc7058ead0c1e3baa054c5d50ba202a421d81031d5a072c70f8165142207a46c2824d1dd639cc07d8edd0c1e22743f1822f06ba3b2a07dc1650012350c07d82b7828e0b3477741cb81523ab400482b71b2a36c40e58edd0e2a09a443f41cb839602a215bc0a901f63b740e5c5c31dc23bbc241849a81f7059c38a81e9049a09a477581cb1ca502a60548e1f1dae03ec2e38edc834f522476940fb8152387c7568ed7001201742ea85d302ce10f40d38eeb04da37dc0f08d8301f601146ad8033011e0adc0a38d95020a1e246d842b78ba6142429185251dca3b4c6bf87b52e41069e0b380ed001201742ea85d304c210bc0d38e5304d2014c5dd80fb1b06356c02280332b1a023c2788785020a051a0d3c261001200dc27882b681533ab400481a71dba10f426180a510e63bac05482691ca6072c15bcd95069e36c20e5c0370ba2173c26884f1056e21120d3c0ff02ca3ab476b805d0baa174421681a71b0a014c739824d04da09a40248eeb1ca6183c01b889d114621f403587e311de038c1168d5b1b060b3c04c81d101a1069e21681650012174c2e8843f08663bac769860f113a20f420597890a12333477240b18b8e387a004c8471ce6072c76e835b0baa17447568253045e1f94419800911323b3a004cead108e39cc129835b0baa174411787e5034e36c41a78e5303963b743f688a30c1e3bac3dc93bb00ba572cb21828f005a572422f80bd023e356c00480b0834f072c76e8ead06b617542e888471ce6094c11787ed1146183c77587e52776058c4588ecf087e13f477085c31c3e065c0d58df91ab600cc0d3826d04d63a2c7408e52834f0d6c2ea85d1108e39cc129822f0fd601240e58edd00a6284406d81a71dad22ce13681e091630d6c2ea85d1108e39cc11787e51066072c76e88998ba6173c1a44847a5a6211a441c5c31c3d211e0e58edd1d5a173c2e9836b06da350c42384f51d9e10a41f9883910fa183c77588330fb2058c02e8e5304b2220c70f889901b607b244cc26713c2364c7698ed7009622ea441c05d035e06ac7708d5b1b22006406d8d931dad21fe1a78e528c1f17442e782610862183a423cdb11d5a0d3c423487b8ba6173c1f9487384ca0292278c5251da6012c02e84d1084a5c4a101c0ed01d63b5c745826509ad072e4398db106b617542e881cb1c3e080c27b8ee11d5a21fc1a78e5310f608bc2788e7331f63baa43dc7e50f725b1c6fc96c50b723b92101cead1d9e080c43f835b1a8617542e8887b00ba1f8c40a837e90ff094c12c8e73108f4b4c72942038396387c0b384ef1dc23ab4101824d04ba3a2c26b85c51dad080e28f81172fb213840e58e1f10e636c401a805d0ba6173c10183f3106620b43e096c72f4e37e400281d70f26037c6c14203884e107c76b97031da5072e4398db1108e3bac0e5882d07ea080a0e5c8471dd621cc6d887c110fe37e40e582039d9e080c729834f1d59072e08981cb2b323b4c6ef85090ba617441fa841f3369211e42388731b6213c476783f5106220b43e0887f107a37e42688dde90ff0174aa544f186b6350c2ea85d109e23ab4130887b845e39cc1b5836d0d91211e4398db100ba1f943f687b91066211c1fa8ecf1d5a0d3c72982031dd613446ef954b1bf113462e985d10a12149476984250815080e21e84c32c86572c135802d040613441fc95c887eb059c2e985cf07e60fd46be841d0856117c76b8eeb020212ecbb1487386b6350c2ea85d30ba2173c43d88731c3e06bc7708067035613ec7398d5b1d9e08bc23787e510660fd243dcead1a86094c0338e7290e70d6c02e8d430baa174c2e885cf09f6)))) (q (q (ReplayFast.packedGroup 6 0x964756408d800237740228db1020e00dc02380651ab6023c06e80c2810301946ad80011bba01146d88107006e002c76780470baa174c1f196e10a1202046c1808f27610206046800b1d9e0f8c0328d5b00125b3477296e10a1213dc77080f72f52117c040408d80ca356c004800b1d9e350c06d80e501ce0374bd48e1f1d16360c23e8d6f2cb61be2040c0451b6200046ee88bf0f8a16e49dd8e1f2df20322032c00b1d9e3344004404580163b3c27d8edd00163b3c27e8ee1110601146ad814d00d200dc0008ddd008e17542e9810b01225ffa022c00b1d9e13f477085c30356387a01bc00b1d9e00d40198db11ab606ac70f84fb1dba13f402240098012387c76b85c500163b3c01b80cb1db900260058ecf006e3b7421e8ed700023774023805d0baa174c0b680651bf2042c0048d5b006602443c287b7011a360c07980530102552c6d8408d8002377408580a88103174c2ea80011bba01946fc810b0012356c019804701221e1c3f28ed701d2002c76780371dba10f402e8081049a1e4c058842f1dd5002600481ab1b6100260d98ee1000237740328df902163b5c023805d0baa174c01a811f0f121edc04680971b0603bc28480090b6e3b92004c0f9001216cca2380d081df0004b4d8ddc80cb019401b8edd00163b3c27b8ee1000237740cb8db1020e05b421e8ed7008e01742ea85d101d235c408f8d830f6e03cc0e687e300a60b3c126822d0f3239cc2178e0b1dd50326c2a8df880cb06646ad403780ca387c76b80371b6200046ee80c902160532064ced700ca387c01b8db100d203240cb88671bf103260008ddd008e17542e980790f8a1e1c01987b28153038c0058ecf00023774023805d0baa174c3c380c30f8a12840978d811da500de0058ecf0002377401b80a8818717542e9945c815316ec77280011bba041c01a80470baa174c45f87c50f0e170477081b31ab6023c0488d8303b637e2034c00b1d9e000401b8ddc80cb171c76b40378a12144c0d3400b80163b742e785d3006e0d2201ed6a72b0e02a2005cead001636c401b80011bba174c2e783f311f6551cb4d842b1da60d6c1b185091dd64b14739400b806e174c2e7800b1dd610ac1f9400b806e174c2e783f300d2109c20f8ed71da6002c6c180f70d7a3bba005c16b03d23a2c22280011bba00f45cd8ead001639ca01ec5d50ba203f46ad803d1ce60b64658822c807b03f46ad80011bba01742f99705057a00b4284970709020d6c1678eb1026500de41c883110661fac9e187d9006e387c01e841d00d2018c21484270856107c76e8ed71dd63b4c0328e8b26ca36c405880f701fa360c6ad8d0b059e0b647399705005a1202058c0011bba17542e8816b17363ab4c248e7280cb00f42158eeb084e3b5c2148edd105a1f040008ddd00ba07a40b595551b6100f601b8e1f10621f0c0008ddd007a3b740588db102d6030c10180651ce637e46a98eac818700dc70f88330fb200045468ddc816320b43e080011bba0174aaa403d806e387c41687c10002377401e8dad1b6102a62898ea280cb03940cf8d5a807b00e4418882d006e387c01e8df9006e387c0d180458b863b8201ec7c300023774023805d0baa174c74c810b0a12144c09687851da60d6c04680970122360c6ad80f101aa3b2c65d8e7305ea4b147458eeb01d6097c0354037905a1f040008ddd006e5cb46d84037906200e40008ddd008e17542e981ab032e356c6fc809102161e12004c0011bba011c2ea85d3039e07546fc8d83021608ba000c009006e00f477280451b6204340008ed32c263b742da81af1dc1000601b8009008a36c4a6081d11b063654284803d1dca0ac46fc80011d9e174c20f806501ba1eca022c009006e0ac46fc80011d9e00e42ea85d3021202c40e88d83008a025c3c28831015102c60048037056237e408480011d9e01742e8950d0a1202c441f8ea31da6149476e9577113102c601b80011d9e20cc054c89907ea3b7201ec03702ca000476780090ba2074c71c950d12863b4c2848edd08461aecb56887a806f000476780390baa174c70f8037007a36c40548ee503ba07646c18df9008a037c04b81090f0a39f2054c0a91c3e00246a185bd1dba3bbc0b382cd028d02a601b8e1f00023b3c00485d30ba2173c284813d01523b942de8edd2c263b4c20f9708815300f46d8803700023b3c02e85cf03b214b46fc8ed3021204c201ec0011d9e00242e985d10b9e3654284803d1dca148c2968edd1da610a4b84403d9c3e16f42dc8edd09f23b8201bce1f001253046d880011d9e174401b8edd085216f443d8ee5106220b441e87c12d8e5e9c6fc810526920dd428486bb1da500de00494c11b620004767805d0b9e4f3ca5a8525020a04c476940018012000476b8037007a387c2e385bf1dba250c772403d801200dca6094ad015200f477540a9806e0024a86850902ca53046d8803501523a2c0008ed701de174c2e885cf04be10bc34f84f10c1a3b7444e85bb107a3b942058e391da500f60148db11d5a0d3cb218e52806f00dc76e80011dae00f477281d3016100f60008ed7006e16ec76e4037807a37e40618036807b000476b80a91d1600242e996c5022618040eb8ee52c263b2c2848d831da60b74b9087b50079030e01a80c31c3e10f40b380a91d16000476b80ef00ba032400180970122) (q (ReplayFast.packedGroup 6 0x41cc07281511aed018e0d18041a1a647c402085c323d9010601a84fb23b6434c8f885c523ce3e3c23781c521a60394008907302a25e046cb8fde806f03940088e9f20e500d601a90d2802b0d6c008907309f6476c21591f7258a01c2008c01521a6018c8fa85bf0b7a479c8f680110e2601048d64011802a434c03191f50b7247c42de91ed0b7e479c220801102ce13e481a815709ee39ec0058ef10c02051c4bc90a300561bb4b6396cb23ee46b43de8d8b23bd004600a90d3002247b403185bd23e9004600a90d300c647d400885bf23cd004600a90d3006e02340084037802a434c03191f502ae40d427c80988023029c29291df0096147c2938509006e0054869806323ea3bc42dc91f109f213dc81a91db1cf61b2416d883f107a1e2c12680112aa6449a053c52523be0054869806323ea107c8ed84f7013316e48f8400b81ca002c7c7404186b6059c00a90d300820b2401d4037806e029c00a90d300c647d42dc85bd23e247b427780992db21c4c7ae81830c3d00de0538037002a434c03191f50b7e16e42de91e723e247b42208feb2d6e06fa053c01521a6018c8fa80a70b7a47b2053c0a700c647d4778852523be127c25391e71bb63f7a053c141013300dc81a801521a6018c8fa85bf0b7216f48f391f123da11047f580e91f1e3f7c0eb8f0b196a428a046cef101d6039406f91831f1e3f7c04c958308fe12341794037802a434c0318035a3ea16e42de91f109f247b200ac06323ea00d48f680150b76479a00ac03523da018c8fa808d035e018c0808037006a341400a91ed23ea02362da91f080f706ac7c7403783e254346ef806323ea5b64c808ab4806b029c2208035021a00dc1e94035814e1104508810100f60ac4851808d0a4e14940b2806323ea050c0e88fdf01d200d481a81af23e205ec2aa91d923be46b41e984c31b0a582c8fb915d06ba179c62840359fbe11048ef811d006e00ec0708035084a47dc13580c9235900de01b941a806b00d47ef8097049a012c06287af0f2e05648d640a780f60ac4851808d0a4a477c284806323ea479c05381d11fbe35d48ed85b701e5029e031808d0a4a01ec15893cf022a47d48ef91e7093e476438b83951d2e2cdc1dd8b0c80f7023403191f5028201ec0cc96d9036605ec4b1407b814e40d403d91e7088228448d6834f224e09a41e9407b8196428c7c78091011a14948ef850900c647d424f807b23b60b6c3d496fa80f701ec079c4f723e1032e03d819d23e101ee7c780a7011a018c8fa8571038e01ec440960f0b6e479a03dc571011a050429291df00c647d403d85b71fbe479c25395390882117c6da87572ec5029e04681410a4a477c284806323ea065c0d796d932024d3c27d91f1120236d4b5791da811b059403191f51bbe02340a2814703a25b647ef80a7206a13ec0d791db23e2032c7c797732de2129c8f38f5d23be110465e40cb811a018c6ef8165028a051c0e880a7035640d2053cfdf2146042405396d921463d7431f96e123be03e404b91f5306a032c44687d523ce1ec4b8d40a7a14604247ef80972db247d47c781ef27a63d740bb98350c7e1f5444696e10f621dc4b76408d80c647d4011810d206a02340f896ff1f1e00ac7ef80a72dda129c55040a78f5e029c8d640e980c647d4253970d23bd023608b806323ea07c404640cb82ee15540d991f0814f1eec0828159023d02366ef94b52db206cc2b48ab480c70f540e980630a465a8c4a18029022a270c2d9406381e60f540b281d30a523bc404680631f1e037407480e71fbe479c8c1943705ee12242b68d590b61018e1ea81d3235a03cc04681b30356428c81a810900c6460c05380c9869e449a031d03500aa018c6a48fdf0a1e5bfa046d1ed07aa03247c781ab01e6428c81a8109235a058404691df0096108c3cc825d04b2460c0539126811b03cc851810907aa03e48d6816102ca5c540468da10f32093413089e123ed03268d691ed02c203cc85183d502ca074c07d91df0a5a0234b9589cb0056041481a954923ce020423591db0192032c3cc40fba35a47b40b084230066012c06592d90f7a03cc85183d503a6552c81a97c70a1247b4211804b006646b40b094fe81e746b41ea81651bbe0ac4b6281970a5a0d6c8f6903523be012c21181991f1e01ec0ce8fdf01ba3fb408088c9049a0984029844323ed032e8d682590196449a078c7a3106a01a2077c1b90b8647c2046c42d011a55248f340ed82a646b204cc09901e20354aab80ed2c3e131a076c0f13125002e07580df23063f7c26280df1fbe0264075918301da479c06d8ef108fe123400540cba35a094c130915d31f647da064c04b018752248ef40b19de203a406e91e71fbe02a60ea8922814b06bc8f8408d884610a48ef83e323b50206736954a80d30f7c20f83f080cb4eec44f405d851e5832022c1bb1c8100de13480a480170bcc06a400989ba14c2000c0011bba01146d8810700123b7403480790f8a00046ee80451aba36c2004c0450012017401b8d8300ca002c7678e271e15017601b8d8301023b4c0328d5b00163b3c004843b0002377402e8d432c1e615449184831bf2075477088091dc900de2e985d5000237740228db1020e00dc02380651ab6023c3c387c50f5a1e140408ed300ba023445f96771a1610041ad82cf112a089473995bd1ca6) (ReplayFast.packedGroup 6 0x51f46ef8197002e09f41008db72c0a5fcc2728c2d0ace5b14709896d1ace373200bc0ff033a06640cb8245081e15149698507002e22cc2fc40a7833a065c1b886f7150d0296827834d239102661e783c90016011c436804182ca0f2407f960703e201049a2973d2dba0cdc6ef947d06e209946c2985d318e0912038d03b00e246ca03dc4dd0a8a103c6a5403b973a485201cc09900760d6c1e483cf03e2065ca6080392c0e4d7c121807a80730f3ca2f83cf03e20f24005808d06b607c41e783c9001600eca60807b014a09940d58197035e05a402f8fff2b7a00e490840a5864e21b204cc03b07920f3c9cc81f1035e065c3aa9503013100e6bf980392de6178204cc35b007653041e483cf001601ec955808d863221b203dc675194500ee0f8803a80e30d3c896404185620102035cca710d9011e1e7945e8077011c1e7803b2365011e1ad83c901fe0f3c01d804700d6002c03882b1295a008c08a80d1072a45548508fdd07060b943664071879e0f2401d804700d601c203ccc1d074a2daa031c70d00c6197a038ce2520dd017e1ad805e80d70d6c12192ab2c0e4e6402fcaaf14cd011e1e483cf00160c6401d805f06b60f3c1a9911d008e5e448aa802906ca52b4837406389861ca201dc05f069a00ea02fc06300be0f3c1ae902e80c7018c1e7902280c70d6c023806280d304541044063879e0f24005902f0696407202fc3cf2075011eade83192c1900562a4801480830e5419f94ac807b1bbc37b86e909ba254c1b9403b87920f3c0054039817a0b0c449982f0876031a01bc0bd0d0500d6301812280630bd494e4015a2be152483a8363235d00462228b9a80170044839800b206a041c0a7811f0f6e1f0c8d689b723b1002e0058037002241cc0858039006200548ed4031806a004483984fb23da5a9c0614015801606ac7c78091006606bc8f88039002241cc085803123ce040401a8169008e11bc01d87a30f3e1f3c0bb855523ea00f48f6844100a602c4076824d12d204b400a8796807b00c48f3800b03563e3c0d791f108de040401a8169002241cc02381552d4e10a48ef843500a602c46bc403b88de00c48f380350016004483996d52e46017c0738fdf025a04bc8c1803b23da1444b5381d51bc6477a01dc03123ce002c0089073088221cc03840398062479c00587c527761f4401c91ed088213ec27c91db23e206ac7c7809100825b5201cc00b014a1f143e8801120e6055401d8fdf007a476c21487cd10de00c48f38039086a477c289854280731f143e8801120e6055401d8fdf007a476c21480390f92002c01891e7020205a4023805300c6093496c40638fa2002c03d8041802241cc0858091016205dc2aa91f4807b0044839810b0062479c0058ef1087606ac7c78091007a47c40bb8555015247d201ec03123ce10ec00581012ab500ee005803b01ba01ea01dc097002241cc0aa87c90f621f14085800b0062479c0808169008e5a44167803b230607a48fb9505224e09a4029843b086a476c8ef803907be00f47eb87870bca45740fd82448077004483981550f62002c01891e7020205a4bb8915d1b2647dc218825f07ee01ea018c00b035e018c7ef80e30076428c008907323e200c48fa855509462c4a018d1f100c63f7c071803b2146025c020801120e613ec8ed806900623e3cb6a95350ec501a600580631fbe154c034971900f501a602080631fbe00d425085ab086e477a031c041002241cc01d90a3021612cc00581af23e2018c0ea81ab09f63e3c8ed849501225bec3cf87cf02ee154c3aa85e080c747c400890730076428c085800b23ea15540d583611f1d010600581af09663fb201ac00b032e01048f6803523ea002c2da80a4806b004483990a30216010401a91db0a12002c03191df00d206ac7c7809123e247b4008907300f21f147f693bb086a02c4b6a4069835e002a031d0a30022010401a91db07be41cc08591ed0a12002c0d781ab23e23e3c23780792c9a0ae2020c03523b6002c27c854523e2010429091df032e06ac8518f8f012211bc05880f12da90106005803723ea13e48f8803523b61424005801120e606ac7c7846f0122042c2aa96b0806b13ec005807b002200d48fa91ed0a12002c8398197214635a4052403580623e3c8f68509001600d401b843b0016004483981551de2042c04880790f8a1f249dd87b1008206bc49191f11fbe34bcc8c4041801605a40ea8fdf23b2037468596c105ba45748c180ff04ca35ec56b843b23be5af48f3403b832e002a01bc197214500d600581af1fd900c60d5800b806200d4869803723da13ec27c91db23e217148f380fd001610ac20f91f712d6477a005c03723da05ac01890d309f247c42e291e701fa1104029824d09f6476c01c8035001600448398151008e01ac416803b08be01a41f891df07ba5b3201dc03723da434c27c91f10b8a479c22096270061005600a91de806f00c407790d28063004483990d302a23e3c072804109f213f48f691db085250ec03190a30216023401b80311b82477a018c03b2f1a00c412f825123ee17cc8ae4031802200c48394037811a010427c943b23da13f48ed842921a63e3c072801120e605440238103006e144c8ef84352c2a104c26491f707ba46b422f8261060500de7c78063214600dc869408d9f1e018c85190d30022))) (q (ReplayFast.packedGroup 6 0x76e1f68a353099076610a883b101a3c3a0ead4b50e2625f20e9d8cd2b9e08f450d417f82fe033c1a1419f8b3e067a0e7c35516a1072e32b874711ba1e3c46d888f097216543e9991d17ce172c12f84310a8263920bcc6f7067204642024157817a0ec40e281c7002e049404c4155818e5f9a0a8c17f2fe9041ea4495c90bf1011e0aa8046802b041c2568015179d042e0c08b04801353040048780815f1c3c2ff4097a40a025c05790ef036e3e7407281bb215619bc0e590831b7246fa057c09721de48148558f3523ca0e0c653810b1f3a03940488a7f210653040e5835b268a48dc58b815f259a1f5c3ec87cf10524eec0bc83c107860a74b3780af089634347c1410ba15643bc8f292050706025c0dc866f0396420c0858151237e36e41af8e4d10220b3cb394097a15648140ab91e5070641140df8109194e073c3e78175012e54cc7fd41cfa1de41140df91e50fae4d9406d8e4f1c9a2a4c79682b310d9055e85590ef208a055c0e781bd1f3a039429a41cfa15643bc82281c324820f2c7278dd883973cec08694c12f8e5664c8084dd09f213ec4ca923b194e178424a80b70aad072608589b68367186c04380830d2a3dcc303840d047a00ba08fc1a1023d013602690be834f50749f585cf04ea0e7c63094ef285a3ea434e846531d5067e74988e927050636a29858f10e1061632098ba82f70e5c54b864505161c6c0a34177992e1644642416582ee31740bd816518bd05ee03093f918b505de030979718b505a616491c680c305a462f877902d2317c5809837187e4e64624803f0b2a12e462c81770b4e313c22685650c0601820bbc169299e317a0b4c165194e31720b2c165184a30fc0b48c4f0aea4cac9969243186a3bcc9ac8c5a82d330fc0b28c250eb6063437e8169186a309cba241698af2625c6248307160105960b48c350dfa05920b4cc3f1602309c62783a11df9059661f8161843a0b8a0acd48500f905567a88fcd05ae3f4a07ec0fd0b2e549a0a6c64f05160a2416a414b89761b2a09ec6e519da1c3403e41338cae113433e85911d1e12e43e9993b095e12a42e485cb04be038421286a28263112c2b984bd08e214ca097c5dd0c25048e251849f1fc1045e19c986e820f10543b940a5803209fc0cc839680330b0c3b6812f05864b4cba18123020e09fc1fc928f014a124c0c281c9038a34b49e7854709f62ad42f0917323423e948f78d7304a240144ed8018814b09fc1fc812330ce38d46f7841905861d040529513039a5d0c15892d3025e4a3c6968116825f0634234412d83020712091c2c32c0e5294c30826b302d047e0d1807c803342247d2922121f248ec0a88018820f106408341179db617845d74107b08a5292082ccc71036335a080c03d33e503fe08d83d081fb302c2c78c048027061c0c6820b002503ee09d802e81371dbc65b8cd718762fcc1d78cce80a3014404d40f9812e057cd1140f387760cd4382879080f71e0c03d40d7a5062b5203dc07b01ae1a442fb803d3102143411086cb0e620c04cf48a6a80f701ec3e340f18742002a06fc3b10151035e9eb961f0bee14bc531407b8f0600f49324047a2c2461c16c8fe6807b4fe400b832b064e0c843c18ca7007a010402380df08be01ec2d980a901ae06f40dd858101d22ad486d8fe720722a947c9407b81be19ac0238041002e1e0c19093d700f606a42c080f10e621aac2d5875903c903c6190801701be01ec02381a90b020104195803d0b562ab2077c3a90151037e3c1832b0652037c38c80630e6103b6025804922d103a605483a900be1fbc53380e315c2346457b40e39d1a3c5a06fc08701be010400b8783065600f4194832706424f5c0318bc50e623da40b783fd2d9e009c015802d13ca0a34be7814a81bf1e0c195832900c61cc4093871881bb1ce477a40cb8e72229a064c67d0d59026605e8098818b114cadc40c38e82138a054c3d3002e0f52053cb57092102961558f3c8133161c2b0408d8e7e0c5a03dc04100f616ac2bf804680f71e0c00b832b06520c84193806313ea2ac2023c32b0652011c031c54f0aa2014a023c78306561cc425d9751024e1402020c78327c500f63c187130d6900e601e8038802f005c1e78062807b0e941d08b6c80732dec1cf8c2a802f005c01c82e703e203fc0fb8053007a01040cb819d150d01060f88039007a0f3ca2f801705ce03fc0fb8053079201041b7800b008e4b4c436807b1f924b04450808d0afe12d2046c855156a178473781af249d01ee38e807b06e616cc3268ab5239a0d2c8a14047879e517c1e4801700720b9c02081f1011a002a01cc3cf28be07c41e783c9001600e40238b07074a2b349389387075a065c0ce85e1014901c65338af7077a2b82023c1f1079e0f240058039160e0e8457b4041ac0e5cf47fc401783e2026400b83cf0792002c023804100720c2418c83270152530405399db0ae2071c15980bd00e24ed42bc8d4c81530c9c18c8017079e0f24005804700820c2405380b10152660c2bc857507422c2c9308f48815315c40b280c7079e0f2400591b3069a40ecbe38545007a384c21d9084814f029c4b680a901632c641d08b5c8153029ccc183a10bd6195c46d888f0fa62c32053d1b3242206bc1a6903a802f05941e783c90082026418c8323064e031c0b282b128fa029c0b2819d0332) (q (ReplayFast.packedGroup 6 0x15d4992878d328a1efa103c67f040d0a6e14d8f46825f10ac09742ad804a028c156821a8acb180c17645638776669c976456189723ad21c6c70f0b361ca2176c73b28990a9631488e50742548c9c8838c8423164c2cb840e83231b7c36d926c825b06440139607152e060409681c3072e5f9c6d584fb0ad501961d2873504e619fc185865b25061bf4bd988db291e0a84a0e87ff111e1b643808211054a0bb449386a5040e5c8c0328e608aab0ea40c8425b83e2096a183c277077a1a243af40778cae5134cd198a9073a15d403584f700ee56c418345498dbe0a422a2c11b07b115062bc8575186514e60c584e504aa159c0bc823b0506190c29c4523860e31dc057807b183d1466992878d0e89133e05c9448860f02bc60f84cf18f60c1c32b8b0b094a31c49968c6c894b060c10543af8aa2153c26f836f0a7e4b4c29142df8b2615d440040af98e60c1c32e84cf18f602bc1a08c6d0b324e0c47493eb0e0a1bec36183a516fe0e7416f8c770f065f1436683af27c61dba057cc6d015e0c1c37e84cf18f61c14361865d18e502be2528c77015e0c1c1d2832116fe19b4269c7832821129605784cf18f631b41ad83070cae16649a3932d11d231c4447991d0c061c3c7b9872d04d6151cb7040af899e31ec1ad86cd077e217c63b95f311d22394447878d0a320e7438784cf18f60c1c63b865718da0e945bf8abd0b32134c99687d30c0631c418486d704d61cb42a3854f082602bc25295bd2ed514666e98306899f2c2c28c8c712696133c63b4519860e14643b784d518da15d43df887911ba527c63945198b52133cafc8c76899f1de42678c71288e1b3418386fd048a31b2267c70d2e5e2c2a19fc779091d00260048518851762fcc6081d2822b05140a4811519b208d43a441afa4b61494362413f8056008c09f8b90835b0cf49af8397072a1914145833f066e1c6a0d5c1f9035505360a68396835706bc0f8819703561de4a6684f30bb506ae0d680a9035606bc27d87830a82125470e84ce8a831c943c181f10356065c0d781ad002e5acc27985db0ad22ad426091c7249a48ec8f790af1f4a468434f87a08a6b2ecc2ba82cc8a6316ccc80413d8dd61c8409e44118822352a297d49f3152341a294c5a70b4a01f2293c4a30d49148e00b87668a43023c1b982e705aa0ebc172409b994e026a0bbcca702ed147e653942e8a27329c4244079994e01e201ccca7007103a665380e88a23329c37a4507994e2c7227ccca71f1913de6538f4889e3329ca9640e3994e038a277cca711bd13b6653998289d7329c76644e3994e3b4226dcca71c7d13466538bf0820b329c08244c9994e386215fcca7057d13166538dd68987329c6da44c1994e178225acca7126912b665393de894f329ccbb44a3994e5faa250cca72855127e65393fc8937329c97e4493994e50a2248cca727d1123665389368913329c4994487994e291a241cca7154d12066538a4288ff329c563447d994e2a0223ccca714f911c66538ab288df329c69b4469994e2b0a232cca7135111766538c6288a7329c615444f994e3152221cca7189511066538c08887f329c60a443d994e2cf221bcca7180510ce6538c84885f329c66f442d994e2cd2213cca715e510866538b06883f329c6474419994e2d1a20acca7192d103e6538d02881b329c691440b994e2f62204cca7188910166538c6a8807329c58b4401994e2d521fecca719e50fde6538b5887eb329c5fe43e3994e30721f0cca71a1d0f7e6538d1687bb329c65643db994e34f21eacca71a250f4e6538c66879f329c69943c9994e33da1e1cca718310f066538cfa8717329c66b4375994e34fa1b9cca717950d966538ca886c7329c6734361994e34aa1aecca71a4d0d4e6538d388697329c55b4349994e32da1a1cca719a50cee6538b268657329c6624317994e30ea183cca718f10c0e6538cce8603329c5ca42f7994e2da2179cca717690b9e6538baa85cb329c5d042db994e2b7216bcca717150b566538bc2859b329c5e342b9994e347215bcca7169d0ace6538c108563329c66442ab994e342214ecca7193d0a3607393dc85134cec57b40b1994e02c213fcca70d9a2bd457083ab15e509ae39f84eb1b45098686485c723a109764a785631f2d095e1d28ade811f095c566808f16e60974c6e8b7484bb2df45b88ca716f60966779932c811f329c5be8b7b04b22b340478b7c84b32dd42768b7084af4fe412b8b78811f2dc46538b7b0b2e1a1c98988e911d6213442b878f09be309c2bf8b6f0af2198cc9195d9280e4974201808e84af2dc45668ca716f6095c2bc857516de309c5ba4257994e2dec37e8949129a072cc188b73048a613c5ba425194264972122c5753152236c44788570cae164425c92e324d21b7c4b7422f9f4e3aec805422d994e2d1c5a48b0f01e62bfa0edcca716b9023e04781da809f085437f8478809b15cc3bb401f803e01342de804e844f130430486a0844b05c45df41d582ce0752091c7fb02463f8c25391fa841715fc463833b06720e2a103c273283a2974152420383065bd20ffc68904e6085433085cf0e6a0cc438283bf0eca23a447388ed27d623dc452881313721174a778c6107c263fc26d842b07e220c4227822703fd08063808a99229a4da20fdd59706fd07be1dd97a1250e221a098c6590261) (ReplayFast.packedGroup 6 0x53c1af837f102a205c3e193bb008e3db40cc81c9202502760f885630356153c0fc80110f065acc2c38df5156a117c3928017069a46c4836917b23965cb43db87bd0f9e1e9441b80471f120664b17909f236e29bc21592ba808f039c05940159b923ba41a68ec4802307e40b6856303e206ac00b814b002206d42bf85870b5a2ad42b2401182da005c0fc854f0296014c2b181f10356169c6fa8ab501a200544c482fd00220f341d48144802307e40b6854f00a6034400b801505fa098c00881ab076e210c4c481f12a1a21ac09185630b4e37d455a814b0152637c05b8721160a15b403580c3270a06240cc8557008d0056068812303e2158c0d5854f02da07e402985a71bea2ad400b814b002a0044131809d079a02dc0f885630356153c0b681f900a637d455a824d002e04540cc89550ace0b0c29a4115822a04641a7834d2249046681c90271fde3eaa08ad1b11fb245ec496909e816f391c6aa834d1c9502769f98152808f25542b382c309dd0056068812303e2158c0d5854f02da07e402985a71bea2ad400b8047039a04543908725079a09bc0fa8015013a071c2b3811909a200dc10f409d8a9e158c2d381f1035605b40fc80531bea2ad406881cd022a1c8439280170246011c0fa801510b652242ff814b0d3209bc04e82af040900561b786c90dce138403984130bfe005426880b7092907360ea950d0de21d2208ac36f0b6903460f885630356153c0b681f900a6169c6fa8ab5022a08c406881cd2ce6143c44883b11cd203a490a423183e2153c0fc816d00a604542b181ab0b4e37d455a801702963c1cc2a9533270a224490a803f1e8105160088e6b0b6d048e0f880252dfe005c0fc81f10ac6153c0b680530296169c0d58df50052051472f8ab5046200441198843024602a473583a90b6f3d0490a4123879a048a118c1f902da153c0298017046207c401481451cbe00b42b181ab0b4e37d455a85b5079a104c091d607024516d60f8801701520ec40748f52824700d401f81228b4f07c42b185b28acf471c826834d23dd159676d8f3e8ac71cf40f881ab299e1de438680bb0b5a1d440548e090d52066c135c6d704d615fc93095c910b5147e17383a11705126620f839f05cd054e7e0824a82971e0c0a541238ee21e0c7a08122829f054c0a7902c885b13e41e441db80ee076a1d1c3a31e190d9e5888875159d0b2e44787d3006904ae382859725160b2c44b812b06cd035e07780d70a8e100c216842100ee076c1dd843d0b2e16cc90a442d81ae01dc0ed80a9073a151c21e8703085a1bc41978f4f03aa180c1b784992a5e109a24cc22301ae151c21e807b07ee01dc0ed82410802232c97d88e7194910b603b81db01ae02a42a3851f0e9210f4381839d0e2601ec4628427048208d4b98872881af5e9406b80a900ee076c21083bb0752100a16ec077007d00362bf85011e6e068400640d785ba10049f1843d00ee076c398860301ae10b430b411f832e047a216c8e91136238c01a42dd8e1e1caa12ac4ff0d9220640dd81b917a9035e21e8595006901de9fc83f71fca1c343bc872a808709d42b14041896e112446d88d3109a215c44792672ea611dc31c862326c64d349c182dd1a161ed4751403f806a1a6c2d984b9007e10f459f87330cae29649968b3928a21dbc26385791e6a0a44323403f806a00fc36886d30086514437e8595097219f40204043807e010c37f82b6808700fc01a86fb00864c4c5a840438cae23942b48b40807f1a6c01a803f008626bc5a48347194a1304472878d00ee0eb406b4043892612e40ed8419194a13542268c7511d2239cae384cd0ae21304200817127d6055c16d82b732f63df4a7784273022108201fc0350b2a12e433e869b28a2131c79c8f35007e01060ed833b194a1964224849d11d222942008857111e49a425486a1084e0ffc7bc403fa8a219f401f8347127e24ec0e5403f8cae15e459486a90fea0e8425a4035885a159c020833f165600d459b82550b660d1ca288579163500d619f8b2b0082159c0be8741085a1ccc386803f288e1de4431939915ce2e3c2ef872715f62cc40218034867f0cfc24c8041166e19ec19f842d0082195c2b3817d0e22151cad7872d0aca2c6a19fc2550082159c2168b2d0aea62a446d889b0b4e2beca23869315ce2cc44828603067d169e42e817c84ab01042b3842d165a15d4c5488d324ce05f459b89630ed64d1c0b8934515f5010612a8041166509565998b2b0ace05f421693f9166e57ac12a45678dfa10b212ac6a9165905f621686fd0b4e0954c2b8b33085a01dc0be803f1ed505f612a817d0d262cc20bec5a704aa2c342b38ae704ee10b4c2b8b330cae05f40b895dd165a236c3428b1b0b0e055c56997b3165d159ea2382558b4e10b459b86fd0b722b9c2da8b2b0b6657ac59684df0afe61a42b397c304a916d62dc8ae70b6a16dc59845b9961a10b459b83a10666175c231858d12c6198ca288b1a8b6f169c5868919085a5f5c569928306aa2cba2dacb37161a10b41d086fd0b4e1c0434086b715ce16d49c195e711ca195c33286630a322ccc5698b1b0fbe2cb22dac58d12c664042bf85388b4f2c342168afb0b4e0eac59b45a795f62c34216944715ce0ee4bd7999d0cca198c5998ad316361dec52244459ed211147a7456da0e246ac1af91d68ad3))))) (q (q (q (ReplayFast.packedGroup 6 0x42dc8b095331f02001402a805702064264063848d03da0e0c3eb87d922b21f3c9dd8f270f3a15dc8b996e703764082081c0492a663e04167828500060164a2c8c8b28b601fc8a492eb29f6200c29c82970352456204fc049216e012c8b382850702031c84c8113013e56648b680ed8b8e45c2074c02101d20d3c89e90b30b8e44e2074c05500b2373c80a40e5a372410c1a7913481a30124025893f0bde24a2067c28503ea14aa063c05500ae367496540c392f6030c4da83bd13b9030e4bd83bf0772281205fc04b08464dcc2e540b783e21e0c01e83d6813b3bcc3a3408988de08541b9406f96322b7c37e83a280c30ec4166400f807a003a022c5cf08dd00ee38f8b92801f011401d80290b1a0f2c00b830900de003c33d83b10752022404e85470e623da430193031c460b4c45a92670eba1c14030808f0d62114a04ec3cb005200ec022806f001e0ec404483a9073a163418485ab184e131404e8603016e007405dc4bd09720d2205bc6dd0e0a1c0c24f841f0bae129a04ec67b05a622e445a883b24ce1d7438182e729de0aaa044c39d27c6374c32b867b0b1a0c2446d88d3111e499c16986a51936180c7a68089097a1dba044d96b0b55003e03780290b1a027400783cb0a0a0d94238834b073a0ec416683330bae0f0c18f808906a64e0ccdf83ce801f0f2c037809d007600a42c6839d076238ec282835b002e0c2405b8b892506236c9f5941d193a085488e90b5053e003c0728dce816f1bf418480b7063e022441087010d023bccaf340b7854a0ef45b38047181d02761d480290b1a0274184839d076202dc614808f008e059205bc70507562e2433292830dfa236caf3941d0c5a50b464e409d87a60e741d883a9059a07bc1b240898e26559436292750b3501be044870f016e02ec1d8803b0796005c037846f06e6689c358406f80760274184806f116e1f4c05f804719dd02fe3e98ba2808f1bec02340bb807602dc04e83cb002e0c241ce83b107524cdc5c683dd140a3284bd9821500de23d437e912d223a42d415088b711b60f140ae862d283a20a435282270a2a563414f40b780760c2405b408980760c2404480b786ea1bf41d883a9179232aca43863c811300ec044809d8cae196c1d88372811300ec18480890fa633bc6f4937b19e9022601d88b9116e20ec03783db08de0ec454c837280df1e341ce8dd2808b0f2c06b80450cae19745a6404587620f2c06b8309073a01bc0448045284a0ea4588408987522c52037c3cb01ae0c241ce86fd2846236c01a888f0fa62b6c5a68047842a18f2022c2cb11b500ee01e83cb07624e64a238ac525ca02ea019c6e933da140a014c3cb299a0f2c00b8047005200ec0198e41037606f46a08a9d21fe42c475390528067005c1e58047005200cc01d83a906420c9c54e921501d2017c0228167016d011684780450ef900ee0d081a91c825adc54e837c806700a40238a9d007600a4023803307965f1c82991cd069e0ec48a1960d07321d2201dc029008e00cc1e58017296a05240878ab0806700a402383cb002e0c241ce8033153a00ec2108b0516122bf403686570e063adc00e406d88422c244058afc80670f2c00b8029008e00cc54e90fe80670f2cbd280170796027400b83cb005200cc0228da906de09941ad8047076206f4258960d1c1e07b43eb87c300da040cb59832d08be5e641678ab5045d01b66068ebd087216fc847404586de0994022816b0376030a019c1a106de0f2c00b8029008e01b41d881a91cea00cc55a960d1cdd00ce08194512d6500a600b802900660c84bce40338066005c01481e303ce0f2c0d48d8d1ce900ce00b802903c60f2c0364029808e0f2c00b8029006601b60d48e408067180401981a91ce900ce0b381e927e500a602383cb002e079401481671562043c19086af0d724f543ac4029802e0794023806d028e00a40118d5f002e079402383cb017e022420e80c3037a01bc8bb8049006502fe07a83cb002e0342036c01703ca02dc07a8047079601b401680250672031c258829306e202fc374856f019e03462a280d4819f005c0f28047018e12c41e58089083a030c0de841b13be03b401940c78632091c06340bf8c9e0ce4012802d03ca12c4149820d24b209a40768bbb018610740de803300df64044ef4033a39a43fc8bb8fa702ba094c019406d802e079405b83cb00de18ec3258643125e01b2037c01703ca03d41e5806f1b0a01b2037c01703ca011c1e58089083a091c17a80cf00de277c8e690ff22ee030c0ae804904a606f47d380338066642a05bd901064e011c99b83290796005c05b80c3037602fc73740c39c82135c73a40b793be450a036c7490e26111403640b3826e078a04ed9591ce9011e1e593e2802b32642ba83dc802307c42b18015079a066c29885b3156a3d840f8856302da153c00a819b0a622ad40da81ab03f20f341c688430b6606c4029824d002e07541428e69002212ec02391b12072461c7c99213153e47f40738de4808f07c455a83b1079a03a43488221079a39ba008c1f92752004200ac56303e216cc0b6854f002202a43c181f92d66161c029824d0ac607c40d58df5156a00540ea8047206646ac838856d1f5a07ecb96404783e2158c0d5854f02da07e402980110f065acc2c38df5156a117c1268017013a40b481c90272022) (ReplayFast.packedGroup 6 0xa429282bd130e22b2014c04b208646e4025802d069e4b4c89a4027821a019cacc8f22800f0a14016802506d600140259229004e001cbe34027805a471400295331f4200c48ce800300aa0164060904b069e44f4b06828f100602b416793bb14964002012c02d000a00c4a9982850006016402580d9059e0094b86919d1f42009c626913c804f0a140258059000600b400295330062036416780252e1a46747d0960d051e200a012d18f1f3600a440140078a4a3d2c2954005800a01240168285004a009c01982cf00ae016444b828f2c1a001c029970d227a412c1a791c480a7012c0724007800a00b414280270066075c025810d000e3c8c8539229018e5e3c10b838100d1001e1428163005a009416780570066012402c8027112e0a3cb06805503da1f644198005019a001c02d970d00a644f490f829507e23e8422f80a2800b0a14013803300aa015c02d80051b2a14240f687db10d2150a002c285000a40e40eb90130a7a0124016802500660bec17c82cf00ae016444b80c7051e0e0cb0690331cee028c0de80a6800b0014019408b9bb23832041c2f507a10016002805500ae5b9a029d2d7046e2b5a024c02d050a074401282f5004e00cc0eb80550096463c84d970d233a0f4402481bb07d501266ec902680670a140e8802700964394016802505ea42fc16781d700aa016c02c8033010e021405992b3258a179487e8407004e0a140e88033010a012c872802d010e075c05992b3004a0be4721841307ce4b0c962816305ea1a6c72b85f50ce6583480f4033850a0744013804b21ca00b401282f5217e0334167805500b601640198d93086a43f40298263073642cc87080490d363f12024c05500b20122019d0bf059e00cc11b826704c64b5c87e8e5721664384024c315076a04ba019d0bf13c22b5c87e8e5721c20c5440288410c2204bc2f292ad2165009e01280cd005a0bd4167828503a2015402b804b06b604d40a082350482009c87290bf218e2784bc68e572799009e142802d004a0bd41208235028204d406682cf004e2784bc6835b00aa015c02c81ed0fba201c0198dcf22f500ce02a8059062a00cc6aa4027804e0a14016802505ea08ec09d82fb059e075c0258f23214e47f48c780a30116583406380e5036e2aea013c02d004a0bd4167805700b2012c0138f9b231e225c014c28f052a583489a4027850a075c012835b005a009c1208141059e5224bc68049213e00a47c4404986b6015402c8dce8053000c02a80570092012c96687d70fb21f3c41493bb1e4e0f1c3ce80ad0bde199c72e8a392652120a013c05500b2020a012c285004e075cac18025005a0924a4e95bd0006015402b81ed0fb24eec0148f71214a425405680c3052a0cf46af909a8053015402b81ed0fb24eec3eb87cf000a000c0ba838101863e4c895829b14ea475c0149186804f0094ac1828503ae00b402b804b0282009cb5084ab2d26429c7cd9135231e4b349678a74804f0d6c012805500b2009c041cdcf2361009e0168239050a0db41b580252b06075c003800300aa015c02d804b004e3c8c8538f9b018e4b3455d87d907624eec41980ad1cb244d4072821509ea0fcc90d4027850a05040168025004e020c20983e9050a0dac1ad805500b2557c6e78ec4804f0a140e8802d004e0f441d88239026a0d6c52f8053086a19bcb0681bb01d100ce1ad82c8804f050420b823901ea297c96d4025ab060a140e881d7005a015402590e521223dd4019826501ea29cc06a8a5f21fa431c013802521ea357c1ad813502825eac56b9703102e438487793bb08d65be2019c285005a074402590e521b6560c7ba81d7217e00cc18995bd293a42cc061829524e225144ba83bf011d00ce14281d1217e00b402590e521b6560c7ba814107a25a841ce83b10472527411f83a9006611944c8898b13622514381868705321bf4af34033a17e00cc4ba8295043642ca019d0bf077a254414a960d216500b6142802d00660744a85409f83ae5192019c049216e00b40259167050a00cca2188ad22da14940764033809200b4ac18f810096459c142805500ae075c84c9161018e07b41c087d927761e7422f80330282030ca4e861925ae45b449291648067012401695831f02012c8b3800329124594b7d916d19c65d9a016c04b0092459c0509489050a027c8b081d1216e075c84c80c7070645640149149005a00ccb86871d057900b602482cf013e0a140eb909922c2074485b80c70706456402a805703da1f74403915101420ec4025916700b2225c18a81032e0200b4087999b2211043e14a834f1f0206dc8104103a2ea1a7c8b698cb2f190286142809f026e0744081811b0141040e02482850096459c2929171216e10d408140a1813e0a1402481d721320b3c02c914901420bfc141827b021e3e04d158295043e4422087c0490096459c04f82850a4a45c48b081d1216e075c84c80c70b860e0c8b981bd22b102860249149050a027c02591670a4a45c40e890b703ae426406682cf0d2231bc8b280a11f02028c2e191730916040e2e3916c8147015c02c9557051e225a050c04b0092459c0018057259a1f649dd879d2df6117c963916c813f012c02491672a663e0404f96ff004e028405180170c6a452417f93672b3a31bcac4974d22ca125c8ba916d0d3e118204fc09f0092)) (q (ReplayFast.packedGroup 6 0x2d6c1ce8009005a2d342e7865d2c06191434b8af1067e11344d3855f0fc22c52029c009005a65445a6404b873a00b4004857526a6499c98c8213270605c41c18b53035a2c52014c029167600b4004802108ce2d6a018cef3005900a601080090aa61afc01685750e6607c40148d1509aa00c466a85871a6a173c37d995111a64d4c2ae81712bbe31a49ad8cab0742020a018c009005a1bf49c64029801200b42ba8013292e00a49958cdc8053002401685750026525c0f885530d7e1dbc29788d326a64c640b88029073a0ec41d48053191900a646e878f11b2341c2c38a65001200b403e81c3038a14f427984fb017a3b545d484b306aa0e940ec8dab191a0cbc1c940138dfa00b2004c0090d5200a2004c0210026002458a40138012004c5ad4009805200c401680210096309c02a86fd001101560168013157e33545e485790dfa26741aa8d34809707c401483b1005f060cc1d857f32025bd429498fd038a054431d864f08b215442a7812501720554162802f0432018a004c00900aa00b46468cab015e1c2c33186c3190500c60148055005a0e7401881f100420a3c0c1983b0dfa0e8465580af05c6320a014c02d168a00a402583a11929012e02e802c805300846948029168a3254bc98c0700aa00b437e8d2d176619946924029809600840148d2880970e0402a835b1db20ee4025402980aa0cd40048d010e1661ac038400980122d140048081176601640148d2900aa0d6c01683a507520604bc99607035a301c12591571a4102066968058805300a402cc0090102002464a80091a52004e02a83ab00590026c6e86a900aa13941ad87110a8e00242bf85012922530431b400980aa1c442a384e506b615ec28094c10a6e1cb400486050be2524493086d7005a06840cb80130b9a1214018825c8013151c1ad94510afe002202ac059010a6374582802d0dfa618c2bf8b152e7205f45ad8161164a173402a408580b2314c043808b010a3252045cd29005a0e845a2807111a6499c1838c070d1e348491e8ce4810f0164040d94b1689016602c808118a502169ad8b448107619402940819a0200b40108d2900fe32541d0807111a6499c516407f8752142a038c02d284a346a030c171041501660308b05004200b459d8b5b0dfa1c0cc318531162a05c419983a10d6e0e8c02c8af080cf1a1c9294061805a12943548c2715461bf46148c4318720584634405f8b1a55d2014c5a907520604014405d874a34b45d9405b850e04e202cc03315b5015e0b883a280ab00b419986fd24c205c41d18c2715b5014e0168ef30dfa015c02a805280af508c016405391b600b477983330dfa016413a8f0d00ae346c69a8b4d19d623fcbc280531a0d015e13a88d9101a236ca0e83330dfa08541aa8fa906b2660402b8bf92a9501660168ef303262ecc29a8bc915b62e7c47f89d51752014ec15805280ab00b4779805900aa2ecc9968b9e80b300b468d932d19d5015601686fd06663c3413a995f11b2203446d889b283a08541aa8fa906b2015c4e88a7932b6020463f83b318f9014e01689a316ce0d54607404b980e511c694403187423c0a016c02d00a60dd4388804b07ee00c427184eb02824c0c2c286c50dee088c1a980498a8e4a22018c02d0a8e00b4029837500960d94024803100c257044139967079100c61fb81f10062474c86482610b8614ec8ea4031805a014c1ba803106ba1624427887907ee07c402480550ae2161c109834311d21f2c0b88059037e5a7405583ed085a11ca02cc03106ba161c1a1844b005a014c1ba804b06ca06e428883cf31de0f0c18c8da480ab00b40f8804b056a0254a428125024e131c28883fb006d014e3bc93e280970fdc024803106ba00b40c0935b07a64e141d48d2d0786273c166837503fe0f3a024c03106ba16441e4403180620fda019c3b1063201246d24031b1ba00b6016802106e900b61ea803100660f0c01683d307aa0f3c025836526b60fda025c70313360ccc47488e71ebe2a440b884d506ba4984b7a9979068500ce01983f6809306641e8403380661bfc1e7403387aa511c1ba83c90d0e00b41e9935b06ca3a4416682750e060ccc39c803306ba135422683cf0b9e5732019c02d094a0f4a016c03306ea00b41fb8779332900ce01683f72f2600b41fb83d500660d742ce84d50e6a1c2c1e18689077e1d9447397cf065e25841e740338d5200b6010837507aa165c016834306b60d941dd83f70792632434384f9089223a44728857264a2334254945306a60ffc1ae870f030615fcb7986d70c862664c0c8209022209aa018c5a1079100b6010837507ee0f541b283bb005a63241e4402d91ca0f3c1b287390e16309c1ae84d5118100863bc802080531c34a37402783022a5c0a640258d36160a011c1f1003d00869f1865f0ac6007e054800f07b1001e3668acf061604044b6400580be01c2001c02d050a001400180d92886542c04f809706d622b4003804b0b8e033c8724003800600b4bf78241000a0342001c005050a5304016800700aa000ca568143010e021403f978b01a6020c00f80211246022c6e440218b8e025a00fc02d05f6390c156901e8007001414294c1005a0b3c003853d006254cc00180230226034cb7f80f7012e007c2e380211eea407c02e8bbc800f00140168285009600941b58007004e) (q (ReplayFast.packedGroup 6 0x100415b86550f29039e0ed8083012a017403d84b90b320e04276853d0a9615340d7811b08020f44380872e812b043402e807b01060e0402d857f0416151c15a80e7032e5c4404a410d821a1bdc0ed805d00f619ec041805b00ee10f451788e5250a570416d857f04160034b5b83ae821b016c463805c8217020c19981db0bae035e2cc80348107016c02e98630805016e0ed84a10106035c02d40e788060174199871309ba151c15a84ff0e5a0474092812707f6180c15b803705b601ac0ad405b88060cec0ed805d00f61c4c16e85470e5a180c07386f32706109c2008241022e1a5402c861b00b628fa073c8e927d613742c384ff056e0fb428b40d780fe0172041c1db0942017403d84190986112c29984d9087a020c42e84028107076c44795c30cf6643c12f8659097a2134c97844b00ba1cd4041842706a210042e898eb1425020e2258735077a09dc0c8867680bb01dc02e80e703b61084382808308060eec98388e9111e0cecae1860301ae5cd40b8810b11ca4a14ae082db076219ecc87830911d61e3c1e881eb24f600d2085c10b0981035e0ed84210e0a0174041840307764c1c474888f01ce0cecae1867b321e097c25e865911ca4a14ae088e71026213419a810d0722035c3188279100611dc23a857107da524429e8547025610f2086c1db08421c1402e808308060eec98388e9111e039c19d95c30cf6643c12f8603097a196447292852b82213403b8171345664bc20c810b9b7a14c2073c1db08421c1402e808308060eec98388e5250a570416d85872976055cc61842680bb020c210805d05ba076c250934711d2215c20c867b00ee00d42d8844d097212a41ff87f880bb0174ad7833a80bb1aa4041865903b619ec22f84210e0a123424484190896130425084bd0a6604c402e934700ea213444788eb085264bcae1878f01ce1d3a06bc41903b612847c887ca8107028406b400981060022081c69b0b9902de05b8008807b00f40044101b0a2002207ec4cf0011014e029800880f701ec00440f7b0e2002207ac769001103be1d3800881db0c6c00440e98d360b02072c69b08a903664e4800881ab396c00440d3a73e0022068c69b11ad033e34d8ac4819b1a6c5c340c78a1a0022016c02d001103164fe80088187633c00440b98d366732059d92d001102bea3f8008815b4d6400440a9860a0022053c8bd0011028e30a800881431e0c004409f8d22002204bc68d0011022e3368008810f1a6c34c40858d8e0022040c6cb001101c61d48d3b2c0e01e43a080210106002403881f70d52142c428807324e20e5419786eb010e0212039c19d032e0ad4008862080e31aa41d483d101de01e4041807100120084b03808129ce5e44b038d3b072a539c03c87410a1633b403985af010a1b2409e81a3068902061d483d100f2020c00480210e820cbc37583370102235c42880852c0e34ec03c80878a8e021a040c3a91a760cdc37583d100f2020c010960724e20eb419283230116162c0439947298232cc004807901022fd4b2184bd1b99022e03c83372972018c08f816f0dd61cb408f88b31031021e2d884e881070ea43c180a880f301e41d480b680f34d6cbe783a9065e1aa40c0839704e249c40108009010a06b404183e300f2302c60b86570dfa668c46d8e9317fd020e0c0839704e206b4004927101060bdc220843f0cb6067c1fa40838dfa002432b8083030249c416f8b63074a1b0c5fb40838e0a1c040414085892603f47118085181611045b18c010cf61bf41d287f4810b021c042840b086e0acc9a384d51efa239a042c6fd0aea20041a38084810f0f8c5ed8079180a374c37e8722810b1c145e84083a6b606040d68bd681031aa4213807100122bac2ba885d15c21c143244071abf6008457a40698b2215a49a8405d8cb2203a02cc71f027d0156273841080a700f4269404b82f2132a018c36b00d100b601e87608053138406240138d9e0482004c0130012652c01440098052151c2848009005a014ca4285710062012c37e85870e8e335446d88dd109a1e3c67c8f150b22648c92e85fd0b9610a40af854310d21f6c966404b8a8e52142b8938b00620024016932909ba1bf43a388d324ce012c3f49085024e06ecca38593270620841e8861b02362fea025c02d0dfa15c4016874711a64d4c0048593263205c402a804a806315c4004802d0c4a189c331865d006234d42c98059073a0e8402e96dd24e2002401681711fa2042a02ec5870a4501662c9805c80a700a40098009005a014c02c86250c4e197469a85750b2632741d0805da97a146446988e526a6156c3ae40598a8e651c30183ed001200b402c85751c5234d202cc547328e180c1f68009005a15d49968e2919d5014e1f6818f24e200c4029802d0dfa0152029d2710062014cbc98c1a80ab002401685750b261d1c4699267270601544104053801200b437e80530aea1d1c46d93eb24e22f246308d3480a700b437e935b001200b42ba87472652234c933933b1885012e004861d005900de1d88036802700242a98eff005a002402580290026014c5ad8efd006901561d481ac80a700b400485750e96234c9a98053162a0cfc226855f02e249c456d868b00a9014e01680090aea0cfc0298055a88e2bc2029c009005a27545a6404b805a00242ba802900a6236c46993530096) (ReplayFast.packedGroup 6 0x592002c6fd039500060198007000a2b7c941893f00020ea40e78b18800300cc003800515be4a0c46d825700322c2419880010016028401a806f02e2015c9308b2880af001c00c800515be00cc12b928311b6000400580a1006a2c640d38b50806b00cc39993892b5e2bd4594830b040d001600c9387000e2c2400c83b1006a00cc58c80b100ae2ca4a5d80bd15ea0014cce80a680af00cc37e80070cc615e4a2682d111b62bd4426888f0632637c161808b015612f45a88e8308e617742bf9122806b0ec400c8007006a002c35480b0806b001c5848019076200d401986fd00ae093c02c874711b6223c01f80a080b300cc331822b1651015e0038af500662c64002999d014100d6107828f000e00cc37e8733059e4e24a5d8b1901622ca4000800b0cc615e4a2688db11b22134447880d06ae0dec05080350cfa09443e9403f806600d401f8e8f0083151c360401980320ec40038adf0082001c0198b090dfa0cc45a4857529a21c8c59f88db27d62d445bb94ee808300cc0038b490aea2b7ca6888dd0f1e24ec469935311b6223c49f88570082028200cc0190142014e0038b49000e00cc2ba85eb11ba1e3c49d88d326a6236c447893f10ae010200cc033000e006412b800a803300cc0038b490aea014c58c80570cae17ac46d888f075a2ca425e801906120c64352867f00e100660038b49006615d42f588db109a195c1d68b29097a64bc05585b10031015e0038053163200f42d880a501dd014e0788032808304cc01a400780661d6c37e8085012a015c02c800709ee2c3c116874b0ea6236c57593eb2fae559456a860329de2d02003c05900ae021401986fd00ce1d2c46992670082001c029807b0eb600cc13f87530511014e042805700b2019c02080330dfa014c567866500c22bdc382805c80c300cc056956480a7021402b805900ce01040038033075600d403d8097007a00cc047821d014602840598af8800f00cc32b86fd0e9623743c788d324ce236c44780350b32639c74784b90fa61b0c9a386030b9607ac003956512162bdc047801302c9001e3ad8033000e1d4c565890700262bb2020c0330dfa0164033874b00ae1d6c03083ab0ea6014c405806b02060102035c06d2fae2ba2020c67b0066195c46d888f006a16640208af906a22b92029c0570116014a030c28f00661bf4042806080cf021401986fd00d60e941d0806180c2148c2c0808280c301dc0194059810a00cc02c806100d60e84033406180b200cc2bc8057010a018403383ab010e2be4beb8ae50fd2195c03d408780b201842b8808382ae061ca5497ad08760ec404c8eb30079019e1d880830969018602c8033010a1bf40308acf096a1994941945124c2236c588818703164faca77860300ce1b3469297b300f62bda033c0570eb6074c2d9406180b200cc2bc805700c2244c568928306aa2c82030c33300660eac37e945124c216347b18ef302e2175c46d847b0746223c138862d011e2b2c9c780d880b300cc04a80850eb613dc587891f0666258c2eb8aeb010e2b5494183551681015e04a808500661bf402b870100ce01ac02c80d315a90166019809500ae1c04033808500d601642bc80af013e0ccc1d586fd00c202a40b883a300f6023a054c0330af202a456880d38cca017204fc3332a5e027c57598f715c902be0198059010a019c03580570e021a0404a86fd159e2c3c25a86653326514204fc0330dfa0ccca9783a31595019e02b8701012a021401986fd0eb6019c27b8b0f066654bc57580870e96234c93389632705021ea5d84c080cf015c380808500661d6c02c85790762019c1d083332a5e01840808ae50ce202ba030c03307421c0437e806080cf1cfc29194a92f5a19c4a5d8aef010e02ba02cc057010a00cc06b938311ca1e34a5e949f07422c4202bc0d7010a0d041998095168600cc37e82a500b215e459184df013e528c02b8ad880b302140198341054a17b41d083330bae0694494809516861bf43a588db11ba223c3c7806715b20c6402c8657006a635474784b90fa610c42e5825f01d651a2033c033010a0d041d080d300ce00d2069c03307420eac581892900f6004c5a54095810a025401a40ad8c060d9a04fc5ed29762c8a04ac0331dfa4cb41d0865d1621021601986a9010a00d412c80330dfa2b5433283a50d861c1403f8afe810b0214ba186a915fe00d401985752e864cac92180ad15f1021635480330dfa1d6c382803512c61a1c3ae88e50f1a51341d684c1293e2c82041c6710e8602ba03bc2e30069018632b805d8d8600d202dc7ab325d016613d873f013e034c04580f5010a54cc33c964301ed00ce02e81db00b6020c019839d00f60ec416d833304ea016421e8ca511ca4a140304059810600cc1d882db04ea0ccc1ce805b00ba0164030c061071d0166019805b00ba01641ce810b084e1c4c08b845b1d72163403d83b105b6196c0ed867b104a209c44788ed06a24e0c200403381060e0402d805d03b60254276807700d600cc105407783b6020c04a838109da016c03b80e7087a04341e88011001b137c006410d83b6017403d867b145e020c246848906320b6ccdf82b681cf017404a81db010601ec1c084ed006a039c08683d106120c6416d82750cb61f4c45b87f1285a0ada086c03500ba07e40fb92db00ba01ec0ed86030b36)))) (q (q (ReplayFast.packedGroup 6 0x2ffa067c021190d032601085aa818f008464c40c580422802061c021181502fe0108c56817b008467440b780421012059c02107c502c601083de815f00841ee40ad80420f6a054c02106e5029e0108360814b00845d140a380422eda050c0211759027e0108ca08137008467740998042304a04bc0211a3d02561ce83d0812307640b2403d86121f4c01e408b8d1e5594392939a8113309c0004087800200be1d881f1005d021624892930935020e25f81ec810309d413b82f680f712641d2851e80e301c42274077882a207c20f4045808a15aa038c59f081101be219841f068205dc25c87070bd20a7202bc0790d99012e2c38604808b04943104035897a1efc2c88548805b112433e86570e6663ac4c080931039006601083dd0e7200640168001094a0f7c1e085952e22002425e8361020a16aca298f350d4d00660048021001a0d84082801907ba0f042899711006a0002021c69500b900d60f88035008a164422584bd0e7211a41488877110a1f2c2e485cb02e6057c021827705de22a4075830d017d010e39c865934460324a0383ed10a65a7493581b903760e1c1c28f8a806b164425e87390cb248d4797948521da0a441f6815f10ee032495087cb04ee687a00cc5470042002425e853d07be00d40168713003100d60048361020a0632016c02107be00b4000818300125bd41e0803507b613c4444403588b2190c2bf870f13321b5c0838209024a216a016c009097a00841ee865906c204142c7945309aa498c43b8857005a18b413b82750f56501c1e0402d8896514c43b83dd0e72144cc05846e80231124225836280130024008802107150046010802d0a460024011803507622e5cb9b8a25002100d601685230012008cb9b88db111e195c00081f107a20c243e98cb8805b008c000800900d634b403c8b972f66332a011c0a1004500961ac82a7330204240488d6a8047008c000401186aa332a004c001001200441d480b6801300b4012800100121bf400880271a5a271ccb188e50f1a02741d284ee805b1aa400840258b26640a008c01100020024012802d0ede05042a384dd12ae03a403d402d8022002437e807b0cf6195c3fa40258742148a00cc57f0dae12942d9804a8023148c00483ab00ae148c00483a1000207c4008854118663be461740118022166461740118012000437e83a10bae2f34617801100321b0c32e8164803300f438187010ede30dc05093150146030a008cc2f0d0e002437e8657122e1dd43fa87011baa1dbc61b86030b4a0a2a004c00900de01ea006d8dd0001002618b80190e0a0024006867b260e23a44478011004a00046969793006a01c2012c31700320cac382930711ca23a44478001004a651c3018077069100960f89285062e006429195c106020ec4992875b0ede01f42b8993b06910026006832b00120c5c05093d7007a148c012876f0e22123c2a384dd1772180c06382b104aa1ac4180402580321624432859301421c1426a80c5060606541a44019804e0eec291400d801a0ac4050803d062e1d6c01280810c06031c05183030d0202143b7859700320c04076809a804b021c050802d004a0ec407e888d0e61009618083170692020c3b7804300a60092021c39d0752010c2914083807a02840618082810f0ac41a486870b32028418b8603018e037c1808019a9de1ac4445852324ce0064cb6408581aa020e98a8000801b0c5c0068711069216649a388e9111e0044396860300ef128cc8e400d862e1d6c3b78ca511ca4a1426f857f0d520044291800d077607c4ab995c10a520ec4180406f80de01cc195406f802201dc037876e80ef154c96d87130eb6137400081410fee161411185f325120c0a037c07f194a239c26a87030a462a4415840118eb614f42a8854f0a8e1dbc00885970e06329447388e510c24a14037807306564dbc09482e10a46000429f830109b60894a534073894a0002037c76f194a239494288e7062e1dbc39a806f065613547be82b080df0c5c35485230776570418083b1005e000201ac301098a0c2c05d86a4804f00049ad80198752014c00c8025807a02841eb4019806a49c40358021000201e400c8025011e0efc1b94025804a0064b03802100d600d4938839500021aa403c83970c8a1bac03782430bf6009c20283db08de022437f968e804f0efc22e844f02ca164c100402580d6014c01a927100020f44b0380d1019e09b46fb81df02f62e6200cd607004201ac029803524e20e5400086a900f20e5c32282710dd60cbc3a0806f04860344067801900e65d946fb826d025a077c0f2802512f206fc29684fd004d01ce2fd8073077e5ecc0b240738cae19fcbd98ded0926347c0b28d310dfa0e9494182290e12425c46d98f511b1006604783bf176e1bf400c406f80a60f42036c97901a20f42035d7930001019e71182d509921e541724061824e078202ec4b90cfa215c447949280b3195c2ba85690b2212e4c8f40578666148a029c1f1000100fe6968000806b06040004017802e008401a40178762161c05e801707f2055c13e828100e500d61d88587017a381c0938125006e153c1fd81588067078c0004019848a2e8a003c37306160f8a000c021000e00640588033000201ec37e99a311b6223c01f40198032618c0004019800201ec010805280030084000400b86aa) (q (ReplayFast.packedGroup 6 0x1aa42cb8703005200741848033184e15fc10180092e22111c32180390036178c2404039830610cc02b86390182023200dc5970e0600a400e830f0cf63294474888f0d42097c4738861000207c439a827531d606447188f2f0b86147400d851a8067000400882e5194a23a42cb8029184e080c00486430c66019a015cca511d2165c2848011000200ac1858c2704061294004864305ca18cc088402b994a23a444780290cf6388c35240118066012401c821100160d8c01580108067012401994bb002100ce005806b082a0004024844f0072103c3818211005207c433d80328093002c01c840f194a11f423c807f082a012417999bf05710126000800b0072103c65288e9111e00a40f8867b1b8a0ae418486550d4900e600081f1001619ec01c807f02824c0c2c28415065e088c0248441010a09dc1de86f30efe23a40b887ff05e2077a024c0010072161411193030dee002c0a087110d1e01242064039805200040f8800b0cf6113c382849b06c60044015806b29761054019c2f30cb6628400e8309012900ae00584410056002c227870526d223a444787d30caa0ae2015c00b0616005c17940118016113c382849b26d2239c40988e9111e215c1b18479005200040f8867b0e6a0024b88865926c6004431c95d92b8603841ff84250c06097c015844101c649a416c88a50dc238c4b698368805700a40058f73081a02d415c4029801612e41b1801f897a0224004400b800200ac32b8553265a164c2ba83770012002c2c381f106b601fc021801701922e0408a91ef001e4682005c02b0b260ddc00485750cae4cb40058553003e015c01483bf0dfa32fa014cc21004e048437e83111881007e32b8381002e2e040798463179d002e015865700d6007c01480330b2615d41bb800929762e043a680f3011e26ec0054033805600a400f806b18421c1437e82de8053195c996401f805607c400f859306ee0024389811702fe03ec2c380b90052022c2a382bc805700e403f802b008610cc25c844d03e2154c20f80c900ee133442b81711782212a015c1f10cf600ac6e28309002e002405d852708960132015c0390066016c389811703e2154c02e806f05ce032432d82753182067c07d83e100560edc0d98d4704b501be226871302821a3c2a3804b0c0a4b6c26285710c066484299405d8e2610bc0a0868f0a8e13742c2846d07f9016e019803900b6010c217405b807200cc2cf833300fe010c21b807b0bad010e38981410a8e03a47e540338e061674021805b089a00ca02dc2e50daa0fd2019cca511ce218447488570a12154c064859d0e0607c433d947b099a15c40b881e500660304ac18129038a4dbc1ce85c10232212c1fa40438a1200e433d804328f615cc004817f007214240218713022e167438181f10aa6329426688e702e22184086812926de14f405c40438e26045c0f88553002200240bf8587017203ec00f808b057a00a201cc55300b6126c02e80390a12329447488e5250a010c037844d05ca503c204406f994a239c43085530a120324381849b00d607c433d947b099a15c40b8810d02524dbc29e8f1b077601c2021c06b0aa610cc16b844d0cb601bc38780428073016c02e8553093601ac33d803908a6107c21982d7268e151c25c865b11d2223c36086a080bb0ec4a5d8319001202ec6d28659089615cc055992f109a14ca01cc5530936016c33d8039011e0b94173870507764d1c19a844d0972151c26e88590b1223a447380c1272a223c40984a907fe255c09483690446651c22882fc807319ec13a8039313e102201cc2750cb6154c24d805b00d619ec39a844d033e0204221845d0e22137434a83330072017447484570eba15c436786d901221e6a040c2750cb619ec25c87052ba600741ce8075861264c2033c2d5093a0b9202dc0e300ce102c02b83f50e0a167cc6888e911ca213442b92852b820bdc00b80090cb212dc02d863880e3110c22984d515220592033c0e30aa619ec39a80670db61b64382840900e21134cb488e911ca0afc42b888f264a63649348009114a005c711406781c619ec98288e90ffe223c040807500ce196c18587d3081222bc1fe4075851e005c004844b0cb219ec98288eb0f1e239499288e9111e21342a9873500e90206071867b260a23ac3c788e5264a23a4447884d0aa61cd4040828f002e002432c844b00eb126c05d8573026219dcc8795c3300a01d42e58477006a10ac36f830d02be024c243828c8103154c090849b01c619ec98288e5250a046c13b80810666047c3bf406d819200cc780806c82431c3c0f887411a5a06041d481ad00da0432071c02701c5047e47388e90cf61cd41cf81930ab2258208dc59308a6015c16b81ff053902061998081071103ee07d8b9080ef164c2a9867b11d201dc2ba864682330ccc2eb411582d243e205fc0bf07de030a089c017001103c607886cd30be033a05cc5870089008601080b8800f0084003401580420052088c0210a41038e01080e280fb008403e410580420412087c0211bd104360108bbe821700844ef410980421fda083c0210959040e010898e8203008452740fd80422a2207bc021150903d6010897081e300845c640ef804211fa076c02108dd039e0108c6481bf008460b40d9804226c206bc021135903560108c9081a7008467040d18042) (ReplayFast.packedGroup 6 0x3600280030016006403f806b004e0ea405b80b3000234b40c080a9000e06b413982e901590016001800b01d9000e00580050dfa000c006824501350036008800b0006001437e82452f660292001c00b0022000c37e80d901ae00142ba809d11b6234c46e8857111e4d4c3c7813301a100160068001184e003c46d888f0002003400484bd0016195c00286a9000615e401080b50b9e23743c788d30e7e07c4008801d2aea080c26f857f0e1e363c081971101e2163422390ed226e149ccb280cb0b92057c4ac400f8022002c00686a9020e374a006c0030022002c06180a32f66025a002c00b0002129403f80110146000c061830b0051000e006806b0022002c08386570dfa374c46d88d911a65074406929b001e028c06394a704ea0ccc001845f004a085404b40038022002c006800f0146195c03581071ba6236c44780bd0fa60c3c25c867d11a64a6c06394a7000a03f400081f10006151c16780092e224cf47948e310b7a03e4018400f80d6004400581071ba6234c9a988db10ae000400d800f059e005406780a50026043cacf801f0012069c04d401f8006151c015401380d6004400581071ba6234c94d82cf11b6215c9a98015019e0294a5383330aea236437e800103e2000c2a3873331da007c009862f118616fc2dd8e368027004400580a500d6033c08081070026026a00fc06b0022002c08380030082375200ac5750cae19f425c8069089a01642c884af01f2157a006c00d000700440058001000615d42bc8009002a309c0514015801600440358001000615e400481071ba6309c002c575002a03f41aa8096800701ac008800b020e195c3a688d326a64a6c00f800302e200b42ae80c7294e028a001c00103e2007c0858011001603240f280c1000600bc07a80a1000a0292017c02f003e01ac008800b020e195c3a688dd0f1e236ca0e827532fa00cc25c803111a900ce0058355013500c632b874d11b6223c42b800b0cfa12e474787d3095e168c12f8431089a057c07b9372805f01ac00580c501aa0014067401f8afe00040c1801f01ca5bca00fc0012aea00040c181f10036003c03580110016041c16786570b1a007c854919521da480c2d180eb02be687c29e8051237a07746dd402d820e0284a5380d4803701ac008800b020e014c32b801b001215e43a688db111e0f44184803d00d6004400580cf014a011c04d4029818e011c04b401b8036014c1e8857d0b0e01f200dcdbd000200b4c6e806b0022002c08380530c0664c407f8309063e0c7430d8029020a043c47940118002006c1d899311d220c9419180110076050498185852526162c02a86f702125c1496d401180363a4408183b100fe64c418480310022002c06a80d30742158200dc0010762240c00d80011a5a00c432b800b004100b609381f28043059404f82d10131006e0898031293e236c42683b10cae12f400d862b08ee02ac081810f06320edcacf9860803b195c005834101be0b44073401b80361bec32b82ed0c0600440058dbd01a5006e018949f11b6223cc8783090df6195c176860b11a64d4c42685cf000234b400883b10e66002c01a925d015600b46f780d5262a031a008c0310dfa195c00580870e8e236c469884d26a60044a5d8009058e514c07e81cb0179004637e86570e8e234c9339353010e0ec4005801100fe005c00484bd28a6008406183a10cfe000403a8eb480231bf432b874711a6499c9a9803f010e195c00580170012514c05f80208017004401780310762007400d865700161bf41a38033004e32243f4800112063002019c0110dfa00bc0188347003a006c32b800b29420c446238cff00fe5f5c64487e9180100c62bc8112805f007400d800b000207c401780310b2e00cc5c2807f00d6009c1d481812f9e1bac036403380623294472878d25060042018c02f0002007400d8011001632245d2806b004e019403c402f8036007400580110cae0e04283867b0dfa1fd45d28dd314aa0d5467e401d8112002400885790cf600040f8801d07a20c24c87888f00be191a00ec001097a00442bc839d1016677c46d88dd109a223c3c795c300be172c2e4815f0862150c9e080828037003400d80010016010c00e802717a6308c1df8056803b0034000804300160074c7395f31879007600e8009002215e42ec401d803600342a384dd0b0e546427f83e5024e04941fd80370002010c2aa8011001619ec28380cd003a2f4c0fe401d8022002c61180570dfa29c200dc01b0012007418e831f0053162c26e85872a3252140308dbc803b151c014858d000201ac00d80092976002c0bf800d0022195c33d802f05fa061400e8031047a02e200ec2230e2217bc1ff801d1f9500c60f88bb1068207f41dd827518a2050450681de805f00a4000801b00121c440ee802b2b3e012a015c17f017100a600081f1003600240bf85470b0e0f9402287f90cde567cba6401d806233b200dc01b0022236c37e944c8037223c02095c280230004008802f003a006c01480110d52107c33d802b088601ecc50402b80e60042014c00131ba004200ec01b00020044014873505ce4a4cc2998730b4a023c2b880092e220b94382859926d23cd414888e8803700040088183005200ac00d86530c4e196c26282f705520b9434a95c705a9006e0158ca511d2215c42680110002))) (q (ReplayFast.packedGroup 3 0xc005800d0162135439b80050dfe19542e7828f042a0004057807f00d6009c05b80b3000e3df4385833104e61fcc3fe86e311560a8cba4896f2a71000600282150016000c00680b109aa1bfc2e780ef07020ccc1cf82eb003202b42c380011076203406e81d929de0d641bc80b70dee180c304860b11924b6c06d806304721d22000c00300160e0400c845f073e09d400282150aa6003432a87f310461acc15399812b82529c05596f902e200043d381f1105604340e08669078d003600280030016003400780af0666005c2c3854709ba54640548107290a04741f6804e801f00041d4800d2c0e34ec54b85470575) (q (ReplayFast.packedGroup 1 0x1aa400580030002029c04480188003000c00580010152001400b8018800b000c0058005000202a437f800d0162173c03f83ad016e00241988b5e8003) (ReplayFast.packedGroup 0 0x46000c0058001014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37860 : (runProg 6 (evenMask 217) (s37860,get4 s37860 0) p37860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h48 h64 h78 h90 h92 h95 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37860 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,Z7028,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z4417,(R Z7782 u95 95),(R u65 Z840 65)⟩,⟨Z1770,Z5277,Z1770,Z1770⟩,⟨Z2665,Z6270,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z169 68),Z3759,Z7279,(R u68 Z169 68)⟩,⟨(R u117 Z1059 117),Z4643,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1957,(R Z5537 u103 103),Z1957,Z1957⟩,⟨(R u53 Z2817 53),Z6438,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4050 u15 15),Z7491,(R u68 Z378 68)⟩,⟨Z1178,(R (R Z4960 u15 15) u114 114),Z1178,Z1178⟩,⟨(R (R u106 Z2185 106) u122 122),Z5792,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u57 Z3010 57),(R Z6592 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4198,Z7649,(R u78 Z628 78)⟩,⟨Z1447,(R Z5104 u103 103),Z1447,Z1447⟩,⟨(R u78 Z2383 78),(R Z6058 u92 92),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u96 Z3305 96),Z6815,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,Z7104,(R u65 Z27 65)⟩,⟨(R (R Z916 u90 90) u114 114),Z4508,Z7812,(R (R Z916 u90 90) u114 114)⟩,⟨(R u4 Z1825 4),(R Z5420 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2710 124),Z6310,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3795,(R (R Z7352 u64 64) u92 92),(R u65 Z213 65)⟩,⟨Z1098,Z4695,Z1098,Z1098⟩,⟨Z1984,(R Z5576 u114 114),Z1984,Z1984⟩,⟨(R Z2880 u64 64),Z6484,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4092 u15 15),Z7525,(R u78 Z467 78)⟩,⟨(R u96 Z1217 96),(R (R Z4996 u15 15) u114 114),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2220,Z5828,Z2220,Z2220⟩,⟨(R u124 Z3084 124),Z6642,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z684 78),Z4238,Z7682,(R u78 Z684 78)⟩,⟨(R u26 Z1507 26),(R Z5146 u103 103),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2418,(R Z6100 u64 64),Z2418,Z2418⟩,⟨Z3373,Z6875,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3645,Z7152,(R u68 (R u65 Z65 65) 68)⟩,⟨Z961,(R Z4540 u103 103),(R Z7841 u64 64),Z961⟩,⟨(R u68 Z1862 68),(R Z5459 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2743 117),Z6338,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z281,Z3835,(R Z7433 u64 64),Z281⟩,⟨Z1122,Z4720,Z1122,Z1122⟩,⟨(R u48 Z2047 48),Z5678,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2905,(R Z6518 u92 92),Z2905,Z2905⟩⟩,⟨⟨Z538,(R Z4120 u15 15),(R Z7563 u64 64),Z538⟩,⟨(R Z1282 u90 90),(R (R Z5030 u15 15) u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u48 Z2249 48),Z5903,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6669 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4336,(R (R Z7722 u64 64) u92 92),(R u78 Z700 78)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5183,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u48 Z2465 48),Z6148,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3420,Z6946,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3719,Z7223,(R u4 Z153 4)⟩,⟨(R u4 Z990 4),Z4604,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1928,Z5499,Z1928,Z1928⟩,⟨(R u53 Z2760 53),Z6379,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3880,Z7465,(R u4 Z340 4)⟩,⟨Z1141,(R Z4922 u15 15),Z1141,Z1141⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5724 u103 103),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2927 57),Z6553,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4167 u114 114),(R Z7602 u95 95),(R u4 Z566 4)⟩,⟨Z1348,Z5059,Z1348,Z1348⟩,⟨Z2321,Z5998,Z2321,Z2321⟩,⟨(R Z3234 u64 64),(R Z6708 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z753,Z4374,Z7754,Z753⟩,⟨(R u1 Z1677 1),Z5226,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2582,Z6206,Z2582,Z2582⟩,⟨Z3488,(R Z7002 u95 95),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,Z7034,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R Z4472 u103 103),(R Z7787 u95 95),(R u65 Z851 65)⟩,⟨Z1788,Z5290,Z1788,Z1788⟩,⟨Z2678,Z6278,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z173 68),Z3763,Z7287,(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),Z4647,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1964,Z5551,Z1964,Z1964⟩,⟨(R u53 Z2821 53),(R Z6450 u92 92),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4056 u15 15),Z7498,(R u1 Z392 1)⟩,⟨Z1182,(R Z4965 u15 15),Z1182,Z1182⟩,⟨Z2189,(R Z5805 u114 114),Z2189,Z2189⟩,⟨(R u57 Z3014 57),Z6606,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4210 u103 103),(R (R Z7659 u64 64) u95 95),(R u78 Z633 78)⟩,⟨Z1469,Z5111,Z1469,Z1469⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6074,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3323,(R Z6836 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3606,(R Z7117 u64 64),(R u65 Z31 65)⟩,⟨Z935,(R Z4518 u103 103),Z7824,Z935⟩,⟨(R u4 Z1833 4),Z5427,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),Z6318,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z225,Z3803,Z7384,Z225⟩,⟨Z1102,Z4704,Z1102,Z1102⟩,⟨Z1998,Z5582,Z1998,Z1998⟩,⟨(R Z2885 u64 64),(R Z6491 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z493,(R Z4103 u15 15),(R Z7533 u95 95),Z493⟩,⟨(R u96 Z1226 96),(R Z5001 u15 15),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2228,Z5834,Z2228,Z2228⟩,⟨(R u124 (R (R Z3100 u92 92) u122 122) 124),Z6653,(R u124 (R (R Z3100 u92 92) u122 122) 124),(R u124 (R (R Z3100 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u78 Z688 78),Z4247,(R Z7691 u92 92),(R u78 Z688 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5161,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2446,Z6114,Z2446,Z2446⟩,⟨Z3380,Z6895,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3671,(R Z7162 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z968,(R Z4548 u103 103),Z7846,Z968⟩,⟨(R u53 Z1874 53),(R Z5475 u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2748 117),(R Z6346 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3841,(R Z7444 u95 95),(R Z306 u15 15)⟩,⟨Z1126,Z4732,Z1126,Z1126⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5696 u114 114),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z2909,(R (R Z6530 u64 64) u92 92),Z2909,Z2909⟩⟩,⟨⟨Z544,Z4129,Z7575,Z544⟩,⟨(R u26 Z1296 26),(R Z5035 u15 15),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u106 Z2272 106),Z5958,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3180 u64 64),Z6678,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z704 78),Z4349,(R (R Z7729 u64 64) u92 92),(R u78 Z704 78)⟩,⟨(R u96 Z1646 96),Z5189,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R u48 Z2475 48) u64 64),Z6160,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3427,Z6965,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3727,(R Z7237 u64 64),(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),Z4616,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1935,Z5505,Z1935,Z1935⟩,⟨(R u117 Z2781 117),Z6392,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3884,(R Z7473 u64 64),(R u4 Z347 4)⟩,⟨Z1151,(R Z4928 u15 15),Z1151,Z1151⟩,⟨(R u121 Z2125 121),(R Z5731 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2937 121),Z6560,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4171,(R Z7617 u64 64),(R u68 Z583 68)⟩,⟨Z1367,Z5071,Z1367,Z1367⟩,⟨Z2344,Z6010,Z2344,Z2344⟩,⟨(R Z3259 u95 95),Z6734,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R Z757 u95 95),(R Z4380 u103 103),Z7759,(R Z757 u95 95)⟩,⟨(R u65 Z1700 65),Z5231,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,Z6222,Z2634,Z2634⟩,⟨Z3503,(R (R Z7008 u64 64) u95 95),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3570,Z7050,(R u1 Z16 1)⟩,⟨(R u26 Z875 26),(R Z4490 u114 114),(R (R Z7793 u64 64) u95 95),(R u26 Z875 26)⟩,⟨Z1805,(R Z5301 u114 114),Z1805,Z1805⟩,⟨(R Z2691 u60 60),Z6294,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u1 Z180 1),Z3780,Z7304,(R u1 Z180 1)⟩,⟨Z1079,(R Z4678 u114 114),Z1079,Z1079⟩,⟨Z1969,Z5558,Z1969,Z1969⟩,⟨(R u117 Z2836 117),Z6462,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4068 u15 15),Z7506,(R u65 Z421 65)⟩,⟨(R Z1203 u32 32),(R (R Z4973 u15 15) u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2196,Z5810,Z2196,Z2196⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6618,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z639,Z4219,(R Z7672 u64 64),Z639⟩,⟨Z1473,Z5130,Z1473,Z1473⟩,⟨(R u48 Z2403 48),Z6082,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3341,(R Z6850 u95 95),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z7131,Z35⟩,⟨Z944,(R Z4524 u103 103),Z7830,Z944⟩,⟨(R u4 Z1838 4),Z5445,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),Z6325,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3809,(R Z7396 u64 64),(R Z253 u14 14)⟩,⟨Z1113,Z4708,Z1113,Z1113⟩,⟨Z2003,(R Z5655 u103 103),Z2003,Z2003⟩,⟨Z2897,(R (R Z6498 u92 92) u95 95),Z2897,Z2897⟩⟩,⟨⟨Z517,(R Z4108 u15 15),(R Z7545 u64 64),Z517⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5007 u15 15) u103 103),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2236,(R Z5856 u114 114),Z2236,Z2236⟩,⟨(R u124 (R (R Z3104 u92 92) u122 122) 124),Z6658,(R u124 (R (R Z3104 u92 92) u122 122) 124),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u78 Z692 78),Z4251,(R (R Z7702 u92 92) u95 95),(R u78 Z692 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5167,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R (R Z2451 u103 103) u112 112),Z6129,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3386,Z6913,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3680,Z7170,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z976 4),(R Z4552 u103 103),(R Z7852 u64 64),(R u4 Z976 4)⟩,⟨(R u53 Z1891 53),Z5483,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2752 117),(R Z6358 u92 92),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z328,Z3868,Z7450,Z328⟩,⟨Z1130,(R Z4909 u15 15),Z1130,Z1130⟩,⟨(R Z2082 u112 112),Z5701,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2915 57),Z6538,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4135,(R Z7585 u92 92),(R u4 Z551 4)⟩,⟨(R u26 Z1303 26),(R (R Z5046 u15 15) u114 114),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z5972,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨(R Z3205 u122 122),Z6690,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z736,Z4355,(R Z7735 u95 95),Z736⟩,⟨(R u96 (R (R Z1653 u92 92) u95 95) 96),Z5213,(R u96 (R (R Z1653 u92 92) u95 95) 96),(R u96 (R (R Z1653 u92 92) u95 95) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6174,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3443,Z6978,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3733,Z7254,(R u68 Z161 68)⟩,⟨Z1023,(R Z4628 u114 114),Z1023,Z1023⟩,⟨Z1945,Z5524,Z1945,Z1945⟩,⟨(R u117 Z2788 117),(R Z6406 u92 92),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3914,(R Z7478 u64 64),(R u68 Z361 68)⟩,⟨Z1155,(R Z4933 u15 15),Z1155,Z1155⟩,⟨(R u106 Z2164 106),(R Z5743 u103 103),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2941 121),(R Z6568 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z599,Z4185,Z7624,Z599⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5091 u103 103),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2348,Z6022,Z2348,Z2348⟩,⟨(R u124 Z3291 124),Z6776,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),Z4392,(R Z7765 u64 64),(R u96 (R u78 Z787 78) 96)⟩,⟨(R Z1734 u42 42),Z5250,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2645,Z6234,Z2645,Z2645⟩,⟨Z3528,(R Z7015 u64 64),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3583,Z7089,(R u65 Z23 65)⟩,⟨Z891,Z4496,Z7797,Z891⟩,⟨(R Z1816 u103 103),Z5308,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2699,Z6304,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z202 65),Z3787,Z7329,(R u65 Z202 65)⟩,⟨Z1092,(R Z4690 u114 114),Z1092,Z1092⟩,⟨Z1974,Z5565,Z1974,Z1974⟩,⟨(R Z2857 u103 103),Z6472,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4079 u15 15) u103 103),(R Z7516 u92 92),(R u65 Z430 65)⟩,⟨(R u96 Z1210 96),(R Z4978 u15 15),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2209,(R Z5823 u114 114),Z2209,Z2209⟩,⟨(R u121 Z3038 121),Z6630,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4230 u114 114),(R Z7677 u64 64),(R u78 Z680 78)⟩,⟨Z1498,(R Z5140 u103 103),Z1498,Z1498⟩,⟨(R u48 Z2409 48),Z6094,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3355,Z6863,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3639,(R Z7142 u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨Z952,(R Z4535 u103 103),(R Z7836 u64 64),Z952⟩,⟨(R u68 Z1854 68),Z5450,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2739 117),Z6330,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3828,Z7428,(R u78 Z268 78)⟩,⟨Z1117,Z4716,Z1117,Z1117⟩,⟨(R u48 Z2038 48),(R Z5662 u103 103),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2901,(R Z6510 u92 92),Z2901,Z2901⟩⟩,⟨⟨Z529,(R Z4116 u15 15),Z7554,Z529⟩,⟨(R u121 Z1276 121),(R Z5021 u15 15),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2240,Z5864,Z2240,Z2240⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6663,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4326 u103 103),(R Z7715 u92 92),(R u78 Z696 78)⟩,⟨Z1564,(R Z5178 u114 114),Z1564,Z1564⟩,⟨(R u48 Z2458 48),Z6142,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3413,Z6940,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3686,Z7198,(R u4 Z146 4)⟩,⟨(R u4 Z984 4),(R Z4598 u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1914 117),(R Z5494 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2756 53),Z6370,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z333 u103 103),Z3876,(R Z7457 u95 95),(R Z333 u103 103)⟩,⟨Z1135,(R Z4916 u15 15),Z1135,Z1135⟩,⟨(R u57 Z2100 57),(R Z5717 u103 103),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2920 57),Z6546,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4154,Z7594,(R u4 Z560 4)⟩,⟨(R u26 Z1313 26),(R Z5052 u15 15),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2313,(R Z5986 u92 92),Z2313,Z2313⟩,⟨(R Z3209 u122 122),(R Z6700 u64 64),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z744,Z4365,(R (R Z7740 u64 64) u95 95),Z744⟩,⟨(R u96 (R (R Z1657 u92 92) u95 95) 96),Z5220,(R u96 (R (R Z1657 u92 92) u95 95) 96),(R u96 (R (R Z1657 u92 92) u95 95) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6186,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3470,(R Z6989 u92 92),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3739,(R (R Z7264 u64 64) u95 95),(R u68 Z165 68)⟩,⟨(R u53 Z1043 53),Z4635,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1949,Z5530,Z1949,Z1949⟩,⟨(R u53 Z2807 53),Z6418,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3958,Z7483,(R u68 Z371 68)⟩,⟨Z1167,(R Z4954 u15 15),Z1167,Z1167⟩,⟨(R u106 Z2175 106),(R Z5749 u103 103),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z6578 u95 95),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4194,(R Z7632 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨(R Z1393 u95 95),Z5098,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u48 Z2362 48),Z6042,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u124 (R u96 Z3297 96) 124),Z6796,(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4407,(R (R Z7775 u64 64) u95 95),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u106 Z1743 106),(R (R Z5262 u103 103) u114 114),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2660,Z6253,Z2660,Z2660⟩,⟨Z3536,Z7023,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3546,(R Z7030 u64 64),(R u1 Z8 1)⟩,⟨(R u65 Z843 65),Z4418,(R Z7783 u95 95),(R u65 Z843 65)⟩,⟨Z1776,Z5283,Z1776,Z1776⟩,⟨Z2666,Z6272,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z170 68),Z3760,Z7280,(R u68 Z170 68)⟩,⟨(R u117 Z1062 117),Z4644,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1961,(R Z5538 u103 103),Z1961,Z1961⟩,⟨(R u53 Z2818 53),Z6440,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4052 u15 15),(R Z7492 u95 95),(R u68 Z379 68)⟩,⟨(R Z1179 u95 95),(R Z4961 u15 15),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R (R u106 Z2186 106) u122 122),Z5794,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 Z3011 57),(R Z6594 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4199,(R Z7651 u64 64),(R u78 Z629 78)⟩,⟨Z1450,Z5106,Z1450,Z1450⟩,⟨(R u78 Z2384 78),Z6061,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u124 (R u96 Z3308 96) 124),Z6823,(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R Z7106 u64 64),(R u65 Z28 65)⟩,⟨Z917,Z4510,Z7819,Z917⟩,⟨(R u4 Z1827 4),Z5423,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2715 u114 114),Z6312,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u65 Z214 65),Z3799,(R Z7361 u64 64),(R u65 Z214 65)⟩,⟨Z1099,Z4701,Z1099,Z1099⟩,⟨Z1986,Z5577,Z1986,Z1986⟩,⟨(R Z2881 u64 64),Z6486,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4098 u15 15) u114 114),Z7527,(R u106 Z470 106)⟩,⟨(R u96 Z1219 96),(R Z4997 u15 15),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2222,Z5830,Z2222,Z2222⟩,⟨(R u124 Z3086 124),Z6644,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z685 78),Z4239,(R Z7684 u64 64),(R u78 Z685 78)⟩,⟨Z1509,(R Z5147 u103 103),Z1509,Z1509⟩,⟨Z2439,Z6106,Z2439,Z2439⟩,⟨Z3375,(R Z6877 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z7155,Z88⟩,⟨Z964,(R Z4545 u103 103),(R Z7842 u64 64),Z964⟩,⟨(R u68 Z1863 68),(R Z5460 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2744 117),Z6340,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3837,(R Z7438 u92 92),(R Z302 u15 15)⟩,⟨Z1123,Z4729,Z1123,Z1123⟩,⟨Z2053,Z5679,Z2053,Z2053⟩,⟨Z2906,(R Z6522 u92 92),Z2906,Z2906⟩⟩,⟨⟨Z540,Z4122,(R Z7565 u64 64),Z540⟩,⟨(R u26 Z1290 26),(R Z5031 u15 15),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R (R Z2266 u42 42) u60 60),Z5914,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3158,(R Z6670 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z701 78),Z4338,(R Z7723 u92 92),(R u78 Z701 78)⟩,⟨(R (R Z1576 u15 15) u32 32),Z5185,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u48 Z2467 48),Z6152,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3422,Z6953,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3721,Z7224,(R u4 Z154 4)⟩,⟨(R u68 Z999 68),Z4606,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1929,Z5501,Z1929,Z1929⟩,⟨(R u53 Z2761 53),Z6382,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3881,Z7466,(R u4 Z341 4)⟩,⟨Z1143,(R Z4923 u15 15),Z1143,Z1143⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5726 u103 103) u114 114),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2929 57),Z6554,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4168 u114 114),(R (R Z7604 u64 64) u95 95),(R u68 Z574 68)⟩,⟨Z1349,Z5065,Z1349,Z1349⟩,⟨Z2325,Z6002,Z2325,Z2325⟩,⟨(R Z3235 u64 64),(R Z6710 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z754 u95 95),Z4376,Z7755,(R Z754 u95 95)⟩,⟨(R u65 Z1689 65),Z5227,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z6210,Z2585,Z2585⟩,⟨Z3498,(R Z7003 u95 95),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3551,(R Z7035 u64 64),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z4478,(R Z7788 u95 95),(R u65 Z854 65)⟩,⟨Z1789,Z5291,Z1789,Z1789⟩,⟨Z2679,Z6282,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z174 68),Z3775,(R Z7289 u64 64),(R u68 Z174 68)⟩,⟨(R u117 Z1069 117),Z4648,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1965,Z5554,Z1965,Z1965⟩,⟨(R u53 Z2822 53),Z6453,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4063 u15 15),(R Z7500 u64 64),(R u1 Z398 1)⟩,⟨Z1186,(R Z4967 u15 15),Z1186,Z1186⟩,⟨Z2191,(R Z5806 u114 114),Z2191,Z2191⟩,⟨(R u57 Z3015 57),Z6608,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4211 u103 103),Z7661,(R u78 Z634 78)⟩,⟨Z1470,Z5113,Z1470,Z1470⟩,⟨(R u78 Z2394 78),Z6077,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3327,(R Z6839 u95 95),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,(R Z7122 u92 92),(R u65 Z32 65)⟩,⟨Z938,(R Z4520 u103 103),(R Z7826 u64 64),Z938⟩,⟨(R u4 Z1834 4),Z5429,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),Z6320,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z228,Z3805,Z7385,Z228⟩,⟨Z1103,Z4705,Z1103,Z1103⟩,⟨Z1999,Z5583,Z1999,Z1999⟩,⟨Z2892,(R Z6492 u64 64),Z2892,Z2892⟩⟩,⟨⟨Z503,(R Z4104 u15 15),(R Z7536 u95 95),Z503⟩,⟨(R u96 Z1228 96),(R (R Z5003 u15 15) u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2230,Z5837,Z2230,Z2230⟩,⟨(R u124 (R (R Z3101 u92 92) u122 122) 124),Z6654,(R u124 (R (R Z3101 u92 92) u122 122) 124),(R u124 (R (R Z3101 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u78 Z689 78),Z4248,(R Z7694 u92 92),(R u78 Z689 78)⟩,⟨(R u96 Z1530 96),Z5163,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6118,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3382,Z6898,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3674,Z7164,(R u4 (R u1 Z92 1) 4)⟩,⟨Z969,(R Z4549 u103 103),(R Z7847 u64 64),Z969⟩,⟨(R u53 Z1879 53),Z5479,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2749 117),(R Z6348 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z310,Z3854,Z7447,Z310⟩,⟨Z1127,(R Z4904 u15 15),Z1127,Z1127⟩,⟨(R Z2079 u103 103),(R Z5697 u114 114),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2910,(R Z6533 u95 95),Z2910,Z2910⟩⟩,⟨⟨Z545,Z4130,Z7576,Z545⟩,⟨(R u26 Z1299 26),(R (R Z5042 u15 15) u114 114),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u124 Z2276 124),Z5962,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3181 u64 64),Z6680,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z732,Z4350,(R Z7730 u92 92),Z732⟩,⟨(R u96 Z1647 96),Z5192,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R u48 Z2478 48) u64 64),Z6162,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3428,Z6967,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3729,(R Z7244 u92 92),(R u4 Z158 4)⟩,⟨(R u68 Z1012 68),Z4618,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1937,Z5508,Z1937,Z1937⟩,⟨(R u117 Z2782 117),Z6394,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3885,Z7474,(R u4 Z351 4)⟩,⟨Z1152,(R Z4929 u15 15),Z1152,Z1152⟩,⟨(R u121 Z2126 121),(R (R Z5739 u103 103) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2938 121),Z6561,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4174,Z7619,(R u68 Z587 68)⟩,⟨Z1381,Z5072,Z1381,Z1381⟩,⟨Z2345,Z6014,Z2345,Z2345⟩,⟨(R Z3260 u95 95),Z6742,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z758,Z4386,Z7760,Z758⟩,⟨Z1706,Z5233,Z1706,Z1706⟩,⟨Z2635,Z6224,Z2635,Z2635⟩,⟨Z3505,Z7009,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z7065,(R u1 Z18 1)⟩,⟨(R u26 Z879 26),(R Z4491 u114 114),(R Z7794 u95 95),(R u26 Z879 26)⟩,⟨(R Z1813 u103 103),(R Z5302 u114 114),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2692 u60 60),Z6296,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u1 Z181 1),Z3782,(R Z7306 u64 64),(R u1 Z181 1)⟩,⟨Z1087,(R Z4679 u114 114),Z1087,Z1087⟩,⟨Z1971,Z5561,Z1971,Z1971⟩,⟨(R u117 Z2843 117),Z6469,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4075 u15 15),Z7509,(R u65 Z424 65)⟩,⟨Z1205,(R Z4974 u15 15),Z1205,Z1205⟩,⟨Z2198,Z5812,Z2198,Z2198⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6620,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z641,Z4220,Z7673,Z641⟩,⟨(R Z1495 u95 95),(R Z5132 u114 114),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u48 Z2404 48),Z6086,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3351,(R Z6853 u95 95),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3633,Z7134,(R u4 (R u1 Z36 1) 4)⟩,⟨Z947,(R (R Z4530 u103 103) u114 114),(R Z7831 u64 64),Z947⟩,⟨(R u68 Z1848 68),Z5446,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),Z6326,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3823,Z7408,(R Z254 u14 14)⟩,⟨Z1114,Z4713,Z1114,Z1114⟩,⟨Z2030,(R (R Z5657 u103 103) u114 114),Z2030,Z2030⟩,⟨Z2898,(R (R Z6500 u92 92) u95 95),Z2898,Z2898⟩⟩,⟨⟨(R Z518 u15 15),(R Z4113 u15 15),Z7546,(R Z518 u15 15)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5008 u15 15) u103 103),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2237,(R Z5858 u114 114),Z2237,Z2237⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6660,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4252,(R (R (R Z7704 u64 64) u92 92) u95 95),(R u78 Z693 78)⟩,⟨(R u96 Z1541 96),Z5168,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2452 u103 103) u112 112),Z6130,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3388,Z6914,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3682,(R Z7171 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z978 4),Z4590,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),Z5484,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,Z6361,Z2753,Z2753⟩⟩,⟨⟨(R Z329 u103 103),Z3873,(R Z7452 u64 64),(R Z329 u103 103)⟩,⟨Z1131,(R (R Z4910 u15 15) u103 103),Z1131,Z1131⟩,⟨Z2083,Z5703,Z2083,Z2083⟩,⟨(R u57 Z2916 57),Z6541,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4142,(R Z7586 u92 92),(R u4 Z554 4)⟩,⟨(R u26 Z1305 26),(R Z5047 u15 15),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2295,Z5974,Z2295,Z2295⟩,⟨(R Z3206 u122 122),Z6692,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z738,Z4356,(R Z7736 u95 95),Z738⟩,⟨(R u96 (R (R Z1654 u92 92) u95 95) 96),Z5214,(R u96 (R (R Z1654 u92 92) u95 95) 96),(R u96 (R (R Z1654 u92 92) u95 95) 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6176,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3445,Z6979,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3735,(R Z7256 u64 64),(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),Z4629,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1946,(R Z5526 u114 114),Z1946,Z1946⟩,⟨(R u117 Z2789 117),Z6409,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3915,Z7479,(R u68 Z365 68)⟩,⟨Z1158,(R Z4935 u15 15),Z1158,Z1158⟩,⟨(R u106 Z2166 106),(R Z5745 u103 103),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2942 121),(R Z6570 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z619,Z4186,Z7627,Z619⟩,⟨(R (R Z1390 u92 92) u95 95),Z5093,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u48 Z2350 48),(R Z6026 u64 64),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3292,Z6789,Z3292,Z3292⟩⟩,⟨⟨(R u96 Z790 96),(R Z4398 u114 114),Z7766,(R u96 Z790 96)⟩,⟨(R Z1736 u42 42),Z5256,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2649,Z6236,Z2649,Z2649⟩,⟨Z3530,Z7018,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3585,Z7092,(R u65 Z24 65)⟩,⟨(R Z911 u90 90),Z4498,Z7800,(R Z911 u90 90)⟩,⟨(R Z1817 u103 103),Z5309,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 Z2700 124),(R Z6306 u92 92),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3789,Z7340,(R u65 Z206 65)⟩,⟨Z1093,(R Z4692 u114 114),Z1093,Z1093⟩,⟨Z1975,(R Z5572 u114 114),Z1975,Z1975⟩,⟨Z2859,Z6474,Z2859,Z2859⟩⟩,⟨⟨Z436,(R (R Z4080 u15 15) u103 103),(R Z7520 u92 92),Z436⟩,⟨Z1212,(R (R Z4991 u15 15) u103 103),Z1212,Z1212⟩,⟨Z2210,(R Z5824 u114 114),Z2210,Z2210⟩,⟨(R u121 Z3039 121),Z6632,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4233,Z7678,(R u78 Z681 78)⟩,⟨(R Z1499 u95 95),(R (R Z5142 u103 103) u114 114),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2412,(R Z6097 u64 64),Z2412,Z2412⟩,⟨Z3357,Z6866,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3641,(R (R Z7144 u64 64) u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨Z954,(R Z4536 u103 103),Z7837,Z954⟩,⟨(R u68 Z1857 68),Z5452,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),Z6332,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3829,Z7429,(R u78 Z269 78)⟩,⟨Z1119,Z4717,Z1119,Z1119⟩,⟨(R u48 Z2039 48),Z5672,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2902,(R Z6512 u92 92),Z2902,Z2902⟩⟩,⟨⟨Z531,(R Z4117 u15 15),(R Z7556 u64 64),Z531⟩,⟨(R u121 Z1277 121),(R Z5025 u15 15),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2241,Z5865,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6664,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4327 u103 103),(R Z7718 u92 92),(R u78 Z697 78)⟩,⟨Z1566,(R Z5179 u114 114),Z1566,Z1566⟩,⟨(R u48 Z2459 48),Z6144,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3415,Z6941,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3689,Z7199,(R u4 Z147 4)⟩,⟨(R u4 Z986 4),(R Z4600 u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1917 117),(R Z5495 u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2757 53),Z6374,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z334,Z3877,(R Z7458 u95 95),Z334⟩,⟨Z1136,(R Z4917 u15 15),Z1136,Z1136⟩,⟨(R u57 Z2102 57),(R (R Z5719 u103 103) u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2921 57),Z6548,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4156,Z7595,(R u4 Z561 4)⟩,⟨Z1341,(R Z5053 u15 15),Z1341,Z1341⟩,⟨Z2316,Z5989,Z2316,Z2316⟩,⟨Z3211,Z6702,Z3211,Z3211⟩⟩,⟨⟨Z746,Z4366,(R Z7747 u64 64),Z746⟩,⟨(R u96 (R Z1658 u92 92) 96),Z5221,(R u96 (R Z1658 u92 92) 96),(R u96 (R Z1658 u92 92) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6190 u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3471,(R Z6990 u92 92),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3741,Z7269,(R u68 Z166 68)⟩,⟨(R u117 Z1053 117),Z4636,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1950,Z5531,Z1950,Z1950⟩,⟨(R u53 Z2808 53),Z6422,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3959,(R Z7485 u64 64),(R u68 Z372 68)⟩,⟨Z1174,(R (R Z4955 u15 15) u103 103),Z1174,Z1174⟩,⟨(R u106 Z2177 106),(R Z5752 u103 103),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2951 57),(R Z6582 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4195,(R Z7640 u92 92),(R (R Z623 u14 14) u15 15)⟩,⟨(R u26 Z1396 26),Z5100,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u106 Z2379 106),Z6046,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u96 Z3299 96),Z6800,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z811,Z4408,(R Z7776 u95 95),Z811⟩,⟨(R u106 Z1749 106),(R Z5264 u103 103),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2661,Z6254,Z2661,Z2661⟩,⟨Z3538,Z7024,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3547,Z7031,(R u1 Z9 1)⟩,⟨(R u65 Z845 65),Z4419,(R Z7784 u95 95),(R u65 Z845 65)⟩,⟨Z1782,Z5284,Z1782,Z1782⟩,⟨Z2667,Z6274,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z171 68),Z3761,(R Z7282 u64 64),(R u68 Z171 68)⟩,⟨(R u117 Z1064 117),Z4645,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1962,(R Z5540 u103 103),Z1962,Z1962⟩,⟨(R u53 Z2819 53),Z6442,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z387,(R Z4054 u15 15),Z7494,Z387⟩,⟨(R Z1180 u95 95),(R Z4962 u15 15),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R (R u106 Z2187 106) u122 122),Z5795,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z3012 57),(R (R Z6598 u64 64) u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4200,(R Z7656 u95 95),(R u78 Z631 78)⟩,⟨Z1455,Z5107,Z1455,Z1455⟩,⟨(R u106 Z2391 106),Z6062,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3317,Z6826,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,Z7112,(R u65 Z29 65)⟩,⟨Z922,Z4511,Z7820,Z922⟩,⟨(R u4 Z1828 4),(R Z5425 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),(R Z6314 u95 95),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3800,(R Z7367 u95 95),(R u65 Z218 65)⟩,⟨Z1100,Z4702,Z1100,Z1100⟩,⟨Z1990,Z5579,Z1990,Z1990⟩,⟨(R Z2883 u64 64),(R Z6489 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z4100 u15 15) u114 114),Z7528,(R u106 (R u78 Z473 78) 106)⟩,⟨(R u96 Z1222 96),(R Z4998 u15 15),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2224,Z5831,Z2224,Z2224⟩,⟨(R u124 Z3095 124),Z6646,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z686 78),Z4240,(R Z7686 u64 64),(R u78 Z686 78)⟩,⟨(R u26 Z1518 26),Z5157,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2440,Z6110,Z2440,Z2440⟩,⟨Z3376,Z6878,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3649,Z7160,(R u4 (R u1 Z89 1) 4)⟩,⟨Z966,(R Z4546 u103 103),Z7843,Z966⟩,⟨(R u68 Z1864 68),(R Z5462 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2745 117),Z6342,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3839,(R Z7439 u92 92),(R Z303 u15 15)⟩,⟨Z1124,Z4730,Z1124,Z1124⟩,⟨Z2072,Z5685,Z2072,Z2072⟩,⟨Z2907,(R Z6524 u92 92),Z2907,Z2907⟩⟩,⟨⟨Z541,Z4123,(R Z7567 u92 92),Z541⟩,⟨(R u26 Z1293 26),(R Z5032 u15 15),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u106 Z2270 106),Z5923,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3175,(R Z6672 u64 64),Z3175,Z3175⟩⟩,⟨⟨(R u78 Z702 78),Z4340,(R Z7724 u92 92),(R u78 Z702 78)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5186,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u48 Z2469 48),Z6154,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3424,Z6957,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3722,(R Z7226 u64 64),(R u4 Z155 4)⟩,⟨(R u68 Z1002 68),Z4607,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1931,Z5502,Z1931,Z1931⟩,⟨(R u53 Z2762 53),Z6386,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3882,Z7471,(R u4 Z345 4)⟩,⟨Z1146,(R Z4925 u15 15),Z1146,Z1146⟩,⟨(R u121 Z2121 121),(R Z5728 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2935 121),Z6557,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4169,Z7609,(R u68 Z577 68)⟩,⟨Z1358,(R Z5067 u114 114),Z1358,Z1358⟩,⟨Z2336,Z6006,Z2336,Z2336⟩,⟨Z3237,Z6725,Z3237,Z3237⟩⟩,⟨⟨(R Z755 u95 95),(R Z4378 u103 103),Z7756,(R Z755 u95 95)⟩,⟨(R u65 Z1692 65),(R Z5229 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6214,Z2613,Z2613⟩,⟨Z3500,(R Z7005 u95 95),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,(R Z7036 u64 64),(R u1 Z14 1)⟩,⟨Z859,Z4482,(R (R Z7790 u64 64) u95 95),Z859⟩,⟨Z1794,(R Z5298 u114 114),Z1794,Z1794⟩,⟨Z2689,Z6284,Z2689,Z2689⟩⟩,⟨⟨Z175,Z3776,Z7290,Z175⟩,⟨Z1070,(R Z4673 u114 114),Z1070,Z1070⟩,⟨Z1966,Z5555,Z1966,Z1966⟩,⟨(R u117 Z2833 117),Z6454,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4064 u15 15),(R Z7501 u92 92),(R u65 Z415 65)⟩,⟨Z1189,(R (R Z4968 u15 15) u103 103),Z1189,Z1189⟩,⟨Z2193,Z5807,Z2193,Z2193⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6610,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4212 u103 103),(R Z7666 u64 64),(R u78 Z635 78)⟩,⟨Z1471,Z5114,Z1471,Z1471⟩,⟨Z2401,Z6078,Z2401,Z2401⟩,⟨Z3331,Z6845,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R Z7125 u92 92),(R u65 Z33 65)⟩,⟨Z940,(R Z4521 u103 103),Z7827,Z940⟩,⟨(R u4 Z1836 4),Z5430,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),Z6322,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3806,(R Z7387 u64 64),(R Z249 u14 14)⟩,⟨Z1107,Z4706,Z1107,Z1107⟩,⟨Z2000,Z5586,Z2000,Z2000⟩,⟨Z2893,(R Z6493 u92 92),Z2893,Z2893⟩⟩,⟨⟨(R Z514 u15 15),(R Z4106 u15 15),(R (R Z7538 u64 64) u95 95),(R Z514 u15 15)⟩,⟨Z1231,(R (R Z5004 u15 15) u103 103),Z1231,Z1231⟩,⟨Z2233,(R Z5853 u114 114),Z2233,Z2233⟩,⟨(R u124 (R (R Z3102 u92 92) u122 122) 124),Z6656,(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u78 Z690 78),Z4249,(R (R Z7696 u64 64) u92 92),(R u78 Z690 78)⟩,⟨(R u78 Z1534 78),Z5164,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2449 u103 103) u112 112),Z6122,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3384,Z6899,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3675,Z7167,(R u68 (R u65 Z115 65) 68)⟩,⟨Z970,(R Z4550 u103 103),Z7849,Z970⟩,⟨(R u53 Z1885 53),Z5480,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2750 117),Z6350,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z315,Z3861,Z7448,Z315⟩,⟨Z1128,(R Z4906 u15 15),Z1128,Z1128⟩,⟨(R (R Z2080 u103 103) u112 112),Z5698,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨Z2911,(R Z6534 u95 95),Z2911,Z2911⟩⟩,⟨⟨Z546,Z4131,(R (R Z7579 u92 92) u95 95),Z546⟩,⟨(R u26 Z1300 26),(R (R Z5043 u15 15) u114 114),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u124 Z2278 124),Z5966,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3182 u64 64),Z6682,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z733,Z4352,(R (R Z7731 u64 64) u92 92),Z733⟩,⟨(R u96 Z1648 96),Z5210,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z6166 u64 64),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3430,Z6968,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3730,(R Z7245 u92 92),(R u68 Z159 68)⟩,⟨(R u68 Z1015 68),Z4620,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1939,(R Z5521 u103 103),Z1939,Z1939⟩,⟨(R u117 Z2783 117),(R Z6398 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3886,Z7475,(R u4 Z352 4)⟩,⟨Z1153,(R (R Z4931 u15 15) u114 114),Z1153,Z1153⟩,⟨(R u121 Z2128 121),(R (R Z5741 u103 103) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2939 121),Z6562,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4175,Z7620,(R u68 Z590 68)⟩,⟨Z1387,Z5088,Z1387,Z1387⟩,⟨Z2346,Z6018,Z2346,Z2346⟩,⟨(R Z3261 u95 95),Z6745,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4388,(R Z7762 u64 64),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1712,Z5234,Z1712,Z1712⟩,⟨Z2636,Z6226,Z2636,Z2636⟩,⟨Z3506,Z7010,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,Z7079,(R u65 Z20 65)⟩,⟨(R u26 Z882 26),Z4493,(R (R Z7795 u64 64) u95 95),(R u26 Z882 26)⟩,⟨(R Z1814 u103 103),Z5305,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 Z2697 124),Z6298,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u1 Z182 1),Z3783,Z7317,(R u1 Z182 1)⟩,⟨Z1088,(R Z4680 u114 114),Z1088,Z1088⟩,⟨Z1972,Z5562,Z1972,Z1972⟩,⟨(R u117 Z2845 117),Z6470,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4076 u15 15),Z7510,(R u65 Z427 65)⟩,⟨(R Z1207 u32 32),(R Z4975 u15 15),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2204,Z5813,Z2204,Z2204⟩,⟨(R u121 Z3036 121),Z6622,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z651,Z4222,Z7674,Z651⟩,⟨(R Z1496 u95 95),Z5136,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u48 Z2406 48),Z6090,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3352,(R (R Z6855 u64 64) u95 95),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3635,(R Z7136 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z948,(R Z4533 u103 103),Z7833,Z948⟩,⟨(R u68 Z1851 68),(R Z5448 u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),Z6328,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3826,(R Z7410 u64 64),(R u78 Z262 78)⟩,⟨Z1115,Z4714,Z1115,Z1115⟩,⟨(R u48 Z2032 48),(R Z5658 u103 103),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2899,(R Z6502 u92 92),Z2899,Z2899⟩⟩,⟨⟨Z525,(R Z4114 u15 15),Z7549,Z525⟩,⟨(R u57 Z1248 57),(R (R Z5010 u15 15) u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,(R Z5859 u114 114),Z2238,Z2238⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6661,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4315,(R Z7706 u92 92),(R u78 Z694 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5170,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u48 Z2455 48),(R Z6136 u95 95),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3390,(R Z6916 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3683,(R Z7179 u95 95),(R u4 Z144 4)⟩,⟨(R u4 Z980 4),Z4591,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1905 117),Z5486,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2754 53),Z6362,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z330 u103 103),Z3874,(R Z7455 u95 95),(R Z330 u103 103)⟩,⟨Z1132,(R Z4913 u15 15),Z1132,Z1132⟩,⟨(R u57 Z2095 57),Z5704,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),Z6542,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4143,(R (R Z7587 u64 64) u92 92),(R u4 Z555 4)⟩,⟨(R u26 Z1308 26),(R Z5049 u15 15),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2299,Z5978,Z2299,Z2299⟩,⟨(R Z3207 u122 122),Z6694,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z740,Z4362,(R Z7737 u95 95),Z740⟩,⟨(R u96 (R (R Z1655 u92 92) u95 95) 96),(R Z5216 u114 114),(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u96 (R (R Z1655 u92 92) u95 95) 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6178,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3446,(R Z6981 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3737,(R Z7261 u95 95),(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),Z4630,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1947,Z5527,Z1947,Z1947⟩,⟨(R Z2805 u114 114),Z6410,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3931 u103 103),Z7480,(R u68 Z366 68)⟩,⟨Z1161,(R Z4936 u15 15),Z1161,Z1161⟩,⟨(R u106 Z2171 106),(R Z5746 u103 103),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2943 121),(R Z6574 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4187,Z7630,(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1391 u92 92),Z5094,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u48 Z2351 48),Z6030,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u96 Z3294 96),Z6790,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u96 Z792 96),(R Z4400 u114 114),(R Z7767 u64 64),(R u96 Z792 96)⟩,⟨(R Z1737 u42 42),Z5257,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2658,Z6238,Z2658,Z2658⟩,⟨Z3531,(R Z7021 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3586,(R Z7094 u64 64),(R u65 Z25 65)⟩,⟨(R (R Z914 u90 90) u114 114),Z4499,Z7805,(R (R Z914 u90 90) u114 114)⟩,⟨Z1818,Z5312,Z1818,Z1818⟩,⟨(R u124 Z2701 124),(R Z6308 u92 92),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3793,(R Z7342 u64 64),(R u65 Z208 65)⟩,⟨Z1096,Z4693,Z1096,Z1096⟩,⟨Z1976,(R Z5573 u114 114),Z1976,Z1976⟩,⟨Z2866,Z6478,Z2866,Z2866⟩⟩,⟨⟨Z440,(R Z4088 u15 15),(R (R Z7521 u64 64) u92 92),Z440⟩,⟨(R u96 Z1213 96),(R Z4993 u15 15),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2212,(R Z5826 u114 114),Z2212,Z2212⟩,⟨(R u121 Z3040 121),Z6634,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4234,Z7679,(R u78 Z682 78)⟩,⟨Z1500,(R Z5143 u103 103),Z1500,Z1500⟩,⟨Z2413,(R Z6098 u64 64),Z2413,Z2413⟩,⟨Z3359,Z6871,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3642,Z7146,(R u68 (R u65 Z63 65) 68)⟩,⟨Z956,(R Z4538 u103 103),(R Z7839 u64 64),Z956⟩,⟨(R u68 Z1859 68),(R Z5456 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),Z6334,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3830,Z7430,(R u78 Z274 78)⟩,⟨Z1120,Z4718,Z1120,Z1120⟩,⟨(R u48 Z2044 48),Z5675,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2903,(R Z6514 u92 92),Z2903,Z2903⟩⟩,⟨⟨Z532,(R Z4118 u15 15),Z7558,Z532⟩,⟨(R u121 Z1279 121),(R Z5027 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z5868,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6666,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4328 u103 103),(R Z7719 u92 92),(R u78 Z698 78)⟩,⟨Z1568,(R Z5181 u114 114),Z1568,Z1568⟩,⟨(R u48 Z2461 48),Z6145,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3417,Z6942,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3690,(R Z7201 u64 64),(R u4 Z149 4)⟩,⟨(R u4 Z987 4),Z4601,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1919 u103 103),(R Z5497 u114 114),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2758 53),Z6377,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3878,(R (R Z7460 u64 64) u95 95),(R u4 Z335 4)⟩,⟨Z1137,(R Z4919 u15 15),Z1137,Z1137⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5721 u103 103),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2922 57),Z6549,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4158,(R Z7596 u64 64),(R u4 Z563 4)⟩,⟨Z1346,(R Z5056 u15 15),Z1346,Z1346⟩,⟨Z2318,Z5990,Z2318,Z2318⟩,⟨(R Z3232 u64 64),Z6704,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z749,Z4367,Z7751,Z749⟩,⟨Z1659,Z5223,Z1659,Z1659⟩,⟨Z2576,Z6193,Z2576,Z2576⟩,⟨Z3472,(R (R Z6991 u64 64) u92 92),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3756,Z7275,(R u68 Z167 68)⟩,⟨(R u117 Z1056 117),Z4641,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1951,(R Z5534 u103 103),Z1951,Z1951⟩,⟨(R u53 Z2809 53),Z6426,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3967,Z7486,(R u68 Z373 68)⟩,⟨(R Z1176 u95 95),(R Z4957 u15 15),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2180 106),(R Z5790 u114 114),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 (R u26 Z2953 26) 57),(R Z6586 u95 95),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4196,(R Z7641 u92 92),(R u78 Z626 78)⟩,⟨(R u26 Z1397 26),Z5101,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u106 Z2380 106),Z6050,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u124 Z3301 124),Z6803,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4414,(R Z7779 u95 95),(R u1 Z814 1)⟩,⟨(R Z1761 u114 114),(R Z5266 u103 103),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2662,Z6262,Z2662,Z2662⟩,⟨Z3539,(R Z7026 u64 64),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3548,(R Z7033 u64 64),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),Z4420,(R (R Z7786 u64 64) u95 95),(R u65 Z849 65)⟩,⟨Z1787,Z5288,Z1787,Z1787⟩,⟨Z2669,Z6276,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z172 68),Z3762,(R Z7286 u64 64),(R u68 Z172 68)⟩,⟨(R u117 Z1065 117),Z4646,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1963,(R Z5541 u103 103),Z1963,Z1963⟩,⟨(R u53 Z2820 53),(R Z6446 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4055 u15 15),Z7495,(R u1 Z389 1)⟩,⟨(R Z1181 u95 95),(R Z4964 u15 15),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z5803 u114 114),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 Z3013 57),Z6602,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4206,(R Z7657 u95 95),(R u78 Z632 78)⟩,⟨Z1461,(R Z5109 u114 114),Z1461,Z1461⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6070,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3319,(R Z6828 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,Z7115,(R u65 Z30 65)⟩,⟨Z928,Z4512,(R Z7822 u64 64),Z928⟩,⟨(R u4 Z1831 4),Z5426,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),(R Z6316 u95 95),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3801,Z7380,(R u65 Z219 65)⟩,⟨Z1101,Z4703,Z1101,Z1101⟩,⟨Z1995,Z5580,Z1995,Z1995⟩,⟨(R Z2884 u64 64),(R Z6490 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4101 u15 15),(R Z7530 u64 64),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u96 Z1223 96),(R Z5000 u15 15),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2225,Z5833,Z2225,Z2225⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z6650 u64 64),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u78 Z687 78),Z4246,(R Z7687 u64 64),(R u78 Z687 78)⟩,⟨(R u96 Z1528 96),(R Z5159 u114 114),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2443,Z6112,Z2443,Z2443⟩,⟨Z3378,(R Z6882 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3651,Z7161,(R u4 (R u1 Z90 1) 4)⟩,⟨Z967,(R Z4547 u103 103),(R Z7845 u64 64),Z967⟩,⟨Z1871,Z5473,Z1871,Z1871⟩,⟨(R u117 Z2747 117),Z6344,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z304,Z3840,(R Z7441 u92 92),Z304⟩,⟨Z1125,Z4731,Z1125,Z1125⟩,⟨(R (R Z2077 u103 103) u112 112),Z5686,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2908,(R Z6526 u92 92),Z2908,Z2908⟩⟩,⟨⟨Z543,Z4124,Z7574,Z543⟩,⟨(R u26 Z1294 26),(R Z5034 u15 15),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z5954,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R Z3179 u64 64),Z6674,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4346 u114 114),(R Z7727 u92 92),(R u78 Z703 78)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5188,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u48 Z2472 48),Z6158,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3425,(R Z6958 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3726,Z7235,(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),Z4614,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1933,Z5504,Z1933,Z1933⟩,⟨(R u53 Z2763 53),Z6390,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3883,Z7472,(R u4 Z346 4)⟩,⟨Z1150,(R (R Z4926 u15 15) u103 103),Z1150,Z1150⟩,⟨(R u121 Z2123 121),(R Z5730 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2936 121),Z6558,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4170,Z7615,(R u68 Z581 68)⟩,⟨Z1364,Z5069,Z1364,Z1364⟩,⟨Z2342,Z6008,Z2342,Z2342⟩,⟨Z3258,(R Z6730 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z756 u95 95),(R Z4379 u103 103),(R Z7758 u64 64),(R Z756 u95 95)⟩,⟨(R u65 Z1698 65),Z5230,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z6218,Z2623,Z2623⟩,⟨Z3501,(R Z7006 u95 95),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,Z7043,(R u1 Z15 1)⟩,⟨Z864,Z4484,(R Z7791 u95 95),Z864⟩,⟨Z1799,(R Z5299 u114 114),Z1799,Z1799⟩,⟨(R Z2690 u60 60),(R Z6290 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u1 Z176 1),Z3778,(R Z7291 u64 64),(R u1 Z176 1)⟩,⟨Z1076,(R Z4674 u114 114),Z1076,Z1076⟩,⟨Z1968,Z5557,Z1968,Z1968⟩,⟨(R u117 Z2834 117),(R Z6458 u95 95),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4066 u15 15),Z7502,(R u65 Z418 65)⟩,⟨Z1198,(R Z4971 u15 15),Z1198,Z1198⟩,⟨Z2194,Z5809,Z2194,Z2194⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6614,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z637,Z4218,Z7670,Z637⟩,⟨Z1472,Z5129,Z1472,Z1472⟩,⟨(R u48 Z2402 48),Z6080,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,(R Z6847 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R (R Z7127 u64 64) u92 92),(R u65 Z34 65)⟩,⟨Z941,(R Z4522 u103 103),(R Z7829 u64 64),Z941⟩,⟨(R u4 Z1837 4),(R Z5443 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2731 53),Z6324,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3808,Z7392,(R Z250 u14 14)⟩,⟨Z1108,Z4707,Z1108,Z1108⟩,⟨Z2001,(R Z5654 u103 103),Z2001,Z2001⟩,⟨Z2895,(R Z6494 u92 92),Z2895,Z2895⟩⟩,⟨⟨(R Z515 u15 15),(R Z4107 u15 15),Z7540,(R Z515 u15 15)⟩,⟨Z1235,(R (R (R Z5006 u15 15) u103 103) u114 114),Z1235,Z1235⟩,⟨Z2235,(R Z5855 u114 114),Z2235,Z2235⟩,⟨(R u124 (R Z3103 u92 92) 124),Z6657,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u78 Z691 78),Z4250,(R (R Z7701 u92 92) u95 95),(R u78 Z691 78)⟩,⟨(R u78 Z1536 78),(R Z5166 u114 114),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2450 u112 112),(R Z6126 u92 92),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3385,(R Z6900 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3677,(R Z7169 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z973 4),(R Z4551 u103 103),(R Z7850 u64 64),(R u4 Z973 4)⟩,⟨(R u53 Z1888 53),(R Z5482 u114 114),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2751 117),Z6354,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z321,Z3866,Z7449,Z321⟩,⟨Z1129,(R Z4907 u15 15),Z1129,Z1129⟩,⟨(R (R Z2081 u103 103) u112 112),Z5700,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z2914 57),Z6537,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4134,(R Z7584 u92 92),(R u4 Z548 4)⟩,⟨(R u26 Z1302 26),(R (R Z5045 u15 15) u114 114),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z5970,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3183,(R Z6686 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z735,Z4354,(R Z7733 u95 95),Z735⟩,⟨(R u96 Z1652 96),(R Z5211 u103 103),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6170,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3441,(R Z6970 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3732,(R (R Z7247 u64 64) u92 92),(R u68 Z160 68)⟩,⟨(R Z1018 u92 92),(R Z4626 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1942,Z5523,Z1942,Z1942⟩,⟨(R u117 Z2787 117),Z6402,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3907,Z7476,(R u4 Z353 4)⟩,⟨Z1154,(R Z4932 u15 15),Z1154,Z1154⟩,⟨(R u106 Z2163 106),(R (R Z5742 u103 103) u114 114),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2940 121),(R Z6565 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z595 u92 92),Z4182,(R Z7622 u64 64),(R Z595 u92 92)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5090,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2347,Z6020,Z2347,Z2347⟩,⟨(R Z3263 u95 95),Z6761,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u78 Z786 78),Z4390,Z7763,(R u78 Z786 78)⟩,⟨Z1724,Z5249,Z1724,Z1724⟩,⟨Z2639,(R Z6230 u64 64),Z2639,Z2639⟩,⟨Z3527,Z7013,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3582,Z7087,(R u65 Z22 65)⟩,⟨Z887,Z4494,(R (R Z7796 u64 64) u95 95),Z887⟩,⟨Z1815,Z5306,Z1815,Z1815⟩,⟨Z2698,Z6302,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z186 1),Z3786,Z7322,(R u1 Z186 1)⟩,⟨Z1090,(R Z4686 u114 114),Z1090,Z1090⟩,⟨Z1973,Z5564,Z1973,Z1973⟩,⟨(R u117 Z2847 117),Z6471,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4078 u15 15) u103 103),(R Z7511 u64 64),(R u65 Z428 65)⟩,⟨(R Z1208 u32 32),(R Z4977 u15 15),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2207,Z5816,Z2207,Z2207⟩,⟨(R u121 Z3037 121),(R Z6626 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4224,Z7675,(R u78 Z679 78)⟩,⟨(R Z1497 u95 95),Z5137,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u48 Z2407 48),Z6092,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3353,Z6860,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3637,(R Z7139 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨Z950,(R Z4534 u103 103),Z7834,Z950⟩,⟨(R u68 Z1853 68),Z5449,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),Z6329,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3827,Z7420,(R u78 Z263 78)⟩,⟨Z1116,Z4715,Z1116,Z1116⟩,⟨Z2033,(R Z5661 u103 103),Z2033,Z2033⟩,⟨Z2900,(R Z6508 u92 92),Z2900,Z2900⟩⟩,⟨⟨Z526,(R Z4115 u15 15),Z7553,Z526⟩,⟨(R u121 Z1274 121),(R (R Z5011 u15 15) u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2239,(R Z5862 u114 114),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6662,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4322,(R Z7709 u92 92),(R u78 Z695 78)⟩,⟨(R u78 Z1546 78),Z5171,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u48 Z2456 48),Z6138,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3412,(R Z6931 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3684,Z7185,(R u4 Z145 4)⟩,⟨(R u4 Z982 4),Z4592,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),Z5487,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),(R Z6366 u95 95),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z332 u103 103),Z3875,(R Z7456 u95 95),(R Z332 u103 103)⟩,⟨Z1134,(R (R Z4915 u15 15) u114 114),Z1134,Z1134⟩,⟨(R u57 Z2099 57),Z5707,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2918 57),Z6545,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4146 u103 103),(R Z7588 u95 95),(R u4 Z557 4)⟩,⟨(R u26 Z1310 26),(R Z5050 u15 15),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2310,Z5982,Z2310,Z2310⟩,⟨Z3208,(R Z6698 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z742,Z4364,(R Z7738 u95 95),Z742⟩,⟨(R u96 (R Z1656 u95 95) 96),Z5217,(R u96 (R Z1656 u95 95) 96),(R u96 (R Z1656 u95 95) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6182,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3469,(R Z6986 u92 92),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3738,(R Z7262 u95 95),(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),Z4632,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1948,Z5528,Z1948,Z1948⟩,⟨Z2806,(R Z6414 u95 95),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z367 68),Z3954,(R Z7482 u64 64),(R u68 Z367 68)⟩,⟨Z1165,(R Z4952 u15 15),Z1165,Z1165⟩,⟨(R u106 Z2173 106),(R Z5748 u103 103),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2944 121),(R Z6577 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4188,(R Z7631 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5096 u114 114),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2356,Z6034,Z2356,Z2356⟩,⟨(R u124 Z3295 124),(R Z6792 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4406,(R Z7768 u64 64),(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1738 u42 42),(R Z5260 u103 103),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2659,Z6242,Z2659,Z2659⟩,⟨Z3534,Z7022,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R Z7098 u95 95),(R u65 Z26 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z4506,Z7809,(R (R Z915 u90 90) u114 114)⟩,⟨(R u4 Z1822 4),Z5419,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2709 124),Z6309,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3794,(R Z7350 u92 92),(R u65 Z212 65)⟩,⟨Z1097,Z4694,Z1097,Z1097⟩,⟨Z1982,(R Z5575 u114 114),Z1982,Z1982⟩,⟨Z2878,Z6482,Z2878,Z2878⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4091 u15 15),Z7523,(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 Z1216 96),(R Z4994 u15 15),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2219,(R Z5827 u114 114),Z2219,Z2219⟩,⟨(R u121 Z3041 121),Z6638,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4236,(R Z7681 u64 64),(R u78 Z683 78)⟩,⟨(R u26 Z1505 26),(R Z5144 u103 103),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2415,(R Z6099 u64 64),Z2415,Z2415⟩,⟨Z3372,Z6874,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3644,(R Z7151 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z958,(R Z4539 u103 103),Z7840,Z958⟩,⟨(R u68 Z1860 68),(R (R Z5458 u103 103) u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),Z6336,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z277,Z3833,Z7431,Z277⟩,⟨Z1121,Z4719,Z1121,Z1121⟩,⟨Z2046,Z5676,Z2046,Z2046⟩,⟨Z2904,(R Z6516 u92 92),Z2904,Z2904⟩⟩,⟨⟨Z535,(R Z4119 u15 15),Z7561,Z535⟩,⟨(R u121 Z1280 121),(R Z5028 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2247 48),Z5871,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6668,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4334,(R Z7720 u92 92),(R u78 Z699 78)⟩,⟨Z1571,(R Z5182 u114 114),Z1571,Z1571⟩,⟨(R u48 Z2463 48),Z6146,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3418,(R Z6945 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3691,Z7212,(R u4 Z152 4)⟩,⟨(R u4 Z989 4),Z4602,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1924,(R Z5498 u114 114),Z1924,Z1924⟩,⟨(R u53 Z2759 53),Z6378,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3879,Z7461,(R u4 Z339 4)⟩,⟨Z1138,(R Z4920 u15 15),Z1138,Z1138⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5723 u103 103),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2926 57),Z6550,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4166 u114 114),(R Z7601 u95 95),(R u4 Z564 4)⟩,⟨Z1347,Z5058,Z1347,Z1347⟩,⟨Z2319,(R Z5994 u95 95),Z2319,Z2319⟩,⟨(R Z3233 u64 64),(R Z6706 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z752 u95 95),Z4368,(R Z7753 u64 64),(R Z752 u95 95)⟩,⟨(R u1 Z1663 1),(R Z5224 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,Z6202,Z2581,Z2581⟩,⟨Z3486,(R Z7000 u64 64),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3758,(R Z7277 u64 64),(R u68 Z168 68)⟩,⟨(R u117 Z1058 117),Z4642,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,(R (R Z5536 u103 103) u114 114),Z1954,Z1954⟩,⟨(R u53 Z2810 53),Z6434,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3971,(R Z7487 u64 64),(R u68 Z377 68)⟩,⟨(R Z1177 u95 95),(R Z4958 u15 15),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R u106 Z2183 106) u122 122),Z5791,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 (R u26 Z2955 26) 57),(R Z6590 u95 95),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u78 Z627 78),Z4197,(R (R Z7642 u64 64) u92 92),(R u78 Z627 78)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5103,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6054,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u124 (R u96 Z3303 96) 124),(R Z6805 u64 64),(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩,⟨⟨Z833,Z4416,(R (R Z7781 u64 64) u95 95),Z833⟩,⟨Z1765,(R Z5267 u103 103),Z1765,Z1765⟩,⟨Z2663,Z6266,Z2663,Z2663⟩,⟨Z3540,Z7027,Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37860 ok37860)
