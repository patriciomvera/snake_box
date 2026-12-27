import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s27984 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 837765192095219717) (lf 7969930289725995352120) (lf 90117)) (node (lf 12416524455) (lf 6862972516317008347180) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 102262903668794) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 1044959922616074328) (lf 1728691) (lf 1728691))) (node (node (lf 1646737) (lf 963872583764852794) (lf 1646737) (lf 1646737)) (node (lf 855780697969049742) (lf 94566322470956) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 52232775721031) (lf 981902374833176662) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244303) (lf 5903633721598635327502) (lf 3244303) (lf 3244303))) (node (node (lf 1728659) (lf 8926511200) (lf 1728659) (lf 1728659)) (node (lf 66524279136281) (lf 1026916380874407982) (lf 66524279136281) (lf 66524279136281)) (node (lf 1576312652513886294) (lf 1022418280012775438) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3195205) (lf 990910675210141716) (lf 3195205) (lf 3195205))) (node (node (lf 1564823) (lf 102258474139676) (lf 1564823) (lf 1564823)) (node (lf 4765294659) (lf 6443139126) (lf 4765294659) (lf 4765294659)) (node (lf 909387) (lf 1022424878693253158) (lf 909387) (lf 909387)) (node (lf 3375485) (lf 8191210140623480274976) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1597573) (lf 95665833492487) (lf 990899682912272446) (lf 1597573)) (node (lf 12550774955) (lf 94563637575724) (lf 12550774955) (lf 12550774955)) (node (lf 121509793800333) (lf 112158239785036) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147495) (lf 8191020978444014092300) (lf 8121147495) (lf 8121147495))) (node (node (lf 24740957921293) (lf 102262903357445) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 981880382318624814) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 119855089713242) (lf 135804653068487) (lf 135804653068487)) (node (lf 3522845) (lf 7969786151448175050766) (lf 3522845) (lf 3522845))) (node (node (lf 1237015) (lf 126452763705446) (lf 1237015) (lf 1237015)) (node (lf 12819341499) (lf 837768493180338228) (lf 12819341499) (lf 12819341499)) (node (lf 1876195) (lf 1022435872601735188) (lf 1876195) (lf 1876195)) (node (lf 3490133) (lf 6936723451720333836310) (lf 3490133) (lf 3490133))) (node (node (lf 11208532131) (lf 1026922976333217820) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878448541828) (lf 119855089664054) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8389501029) (lf 1022420481854636088) (lf 8389501029) (lf 8389501029)) (node (lf 98964972404764) (lf 990895283120865316) (lf 98964972404764) (lf 98964972404764)))) (node (node (node (lf 1155205) (lf 98964972994612) (lf 1044956073788506192) (lf 1155205)) (node (lf 90673421238057828838834188) (lf 837764097012875308) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122059750981830) (lf 112158508515404) (lf 122059750981830) (lf 122059750981830)) (node (lf 13872496542763149099064) (lf 6493992581253686394892) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1187983) (lf 9060483156) (lf 1187983) (lf 1187983)) (node (lf 33538930286613) (lf 7896125293534955274286) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426865689) (lf 8456700000) (lf 66526426865689) (lf 66526426865689)) (node (lf 3457325) (lf 7969669061156398088212) (lf 3457325) (lf 3457325))) (node (node (lf 3825475609) (lf 918828887084204060) (lf 3825475609) (lf 3825475609)) (node (lf 68723570745373) (lf 963869284760207412) (lf 68723570745373) (lf 68723570745373)) (node (lf 108203214782563847118798918) (lf 138003474464790) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440993) (lf 999920073622405142) (lf 3440993) (lf 3440993))) (node (node (lf 125906229469349) (lf 6443139100) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416071) (lf 918836584202731578) (lf 5436416071) (lf 5436416071)) (node (lf 1941713) (lf 124809335242812) (lf 1941713) (lf 1941713)) (node (lf 8053293063) (lf 990895283255083046) (lf 8053293063) (lf 8053293063)))) (node (node (node (lf 335889) (lf 125353251864630) (lf 335889) (lf 335889)) (node (lf 8707709976289488437388) (lf 963864886579478572) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 126450683084884) (lf 5839167571) (lf 5839167571)) (node (lf 14093884496544365527102) (lf 7010609501709550452748) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14026940559) (lf 117656670683222) (lf 14026940559) (lf 14026940559)) (node (lf 9002857884217955877012) (lf 963865985822670894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558312547387064394) (lf 1022408384273760268) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3211577) (lf 7010591491709087449108) (lf 3211577) (lf 3211577))) (node (node (lf 119859250872458) (lf 1026916379263352860) (lf 119859250872458) (lf 119859250872458)) (node (lf 12819325103) (lf 963872580610506806) (lf 12819325103) (lf 12819325103)) (node (lf 66527500738633) (lf 1044959918857977888) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457387) (lf 8191147090228696973344) (lf 3457387) (lf 3457387))) (node (node (lf 1035920284480454790) (lf 125351037239324) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564335817) (lf 8043744288718243676218) (lf 14564335817) (lf 14564335817)) (node (lf 679987) (lf 1022439174357893188) (lf 679987) (lf 679987)) (node (lf 918828890909671468) (lf 8191237171017337569328) (lf 918828890909671468) (lf 918828890909671468))))) (node (node (node (node (lf 286727) (lf 95666437783598) (lf 8191327247407931654200) (lf 286727)) (node (lf 15637749925) (lf 783720901484331052) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531386380) (lf 1026922977944174650) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8121131109) (lf 1044959923018727518) (lf 8121131109) (lf 8121131109))) (node (node (lf 7379454317793767374980) (lf 102263507648570) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11215841098488869093392) (lf 6862999539014284247086) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151174) (lf 117656200675414) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178773) (lf 6493974567954688507918) (lf 3178773) (lf 3178773))) (node (node (lf 46731190542357) (lf 125353252028516) (lf 46731190542357) (lf 46731190542357)) (node (lf 94300641405253634983526424) (lf 95665834098734) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1827031) (lf 138003474399246) (lf 1827031) (lf 1827031)) (node (lf 3211591) (lf 6493974572352735019030) (lf 3211591) (lf 3211591))) (node (node (lf 1827007) (lf 119852807667740) (lf 1827007) (lf 1827007)) (node (lf 14161600707) (lf 8322187318) (lf 14161600707) (lf 14161600707)) (node (lf 614443) (lf 124809335062566) (lf 614443) (lf 614443)) (node (lf 3473789) (lf 990910676015448096) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1204363) (lf 95665967710215) (lf 8191291221909447508030) (lf 1204363)) (node (lf 11745452171) (lf 1026915279751790636) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 963882476886474828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523800663) (lf 7674521151578461880332) (lf 8523800663) (lf 8523800663))) (node (node (lf 81000833945388945089052676) (lf 102263507894330) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557187603) (lf 95665833558062) (lf 3557187603) (lf 3557187603)) (node (lf 9076798002144061571222) (lf 1026940570130219098) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277089) (lf 7010609502809062080526) (lf 3277089) (lf 3277089))) (node (node (lf 10256777044238889312262) (lf 8926494840) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12550824107) (lf 837768495059386420) (lf 12550824107) (lf 12550824107)) (node (lf 1876069) (lf 1044959918052671508) (lf 1876069) (lf 1876069)) (node (lf 3227993) (lf 990893083158052886) (lf 3227993) (lf 3227993))) (node (node (lf 12013854883) (lf 102263037575196) (lf 12013854883) (lf 12013854883)) (node (lf 12027664485213765386246) (lf 8053850166) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8389500973) (lf 1022425979412856888) (lf 8389500973) (lf 8389500973)) (node (lf 8925921308) (lf 8191327236412815376420) (lf 8925921308) (lf 8925921308)))) (node (node (node (lf 122887) (lf 98965107228724) (lf 122887) (lf 122887)) (node (lf 103915460059277) (lf 918828890037256236) (lf 103915460059277) (lf 103915460059277)) (node (lf 122059348295822) (lf 117654187327572) (lf 122059348295822) (lf 122059348295822)) (node (lf 1007675) (lf 6936723446222775697420) (lf 1007675) (lf 1007675))) (node (node (lf 1140973581) (lf 8926494804) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 918829989817319470) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103972048106303450790821912) (lf 125352782266468) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3457327) (lf 7674566191972782178324) (lf 3457327) (lf 3457327))) (node (node (lf 12416393367) (lf 94564442800156) (lf 12416393367) (lf 12416393367)) (node (lf 103916399665325) (lf 981883683269722164) (lf 103916399665325) (lf 103916399665325)) (node (lf 128108608413863) (lf 1022408385615937568) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391845) (lf 6789149504627947126816) (lf 3391845) (lf 3391845))) (node (node (lf 8412526037914533249156) (lf 8322187292) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 8412634134196832010298) (lf 5973286981) (lf 5973286981)) (node (lf 15638077617) (lf 1022431477373730878) (lf 15638077617) (lf 15638077617)) (node (lf 8455946245) (lf 990906278371524646) (lf 8455946245) (lf 8455946245)))) (node (node (node (lf 79791760605869320014184452) (lf 8321941509) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 981879284820557868) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134467) (lf 125352379449428) (lf 14430134467) (lf 14430134467)) (node (lf 3514795) (lf 8191201122429109239820) (lf 3514795) (lf 3514795))) (node (node (lf 14027071633) (lf 1026940568519524357) (lf 14027071633) (lf 14027071633)) (node (lf 31339772796951) (lf 8412697177994545545262) (lf 31339772796951) (lf 31339772796951)) (node (lf 14967070923) (lf 1022424876948422668) (lf 14967070923) (lf 14967070923)) (node (lf 3359035) (lf 8191183112428646236180) (lf 3359035) (lf 3359035))) (node (node (lf 33537050976269) (lf 95665967710236) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564857) (lf 1035930175722176566) (lf 1564857) (lf 1564857)) (node (lf 13282196222757233557544) (lf 1022420480512458788) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3391859) (lf 7969822190140798730272) (lf 3391859) (lf 3391859))) (node (node (lf 2751782949) (lf 8456503324) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 963872582892437562) (lf 6107537483) (lf 6107537483)) (node (lf 2007267) (lf 124809335324742) (lf 2007267) (lf 2007267)) (node (lf 1026915281966759980) (lf 990910677089189936) (lf 1026915281966759980) (lf 1026915281966759980))))) (node (node (node (node (lf 548875) (lf 981880382318559239) (lf 990900782289698876) (lf 548875)) (node (lf 8560118009301034123428) (lf 8043591158634331406380) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082829) (lf 1035930177333149754) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389566549) (lf 7969633027961332547596) (lf 8389566549) (lf 8389566549))) (node (node (lf 1155211) (lf 1026922978548154426) (lf 1155211) (lf 1155211)) (node (lf 11879702701) (lf 8486313017503677579310) (lf 11879702701) (lf 11879702701)) (node (lf 122610110882003) (lf 1026938371241181270) (lf 122610110882003) (lf 122610110882003)) (node (lf 3293461) (lf 7674566188674247294990) (lf 3293461) (lf 3293461))) (node (node (lf 83418980840614172431630340) (lf 125352782102533) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622745) (lf 963869282075590708) (lf 12416622745) (lf 12416622745)) (node (lf 53332287299617) (lf 1022408384810631188) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457357) (lf 7674566193072293806102) (lf 3457357) (lf 3457357))) (node (node (lf 53328528777233) (lf 8053506076) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042086981) (lf 1026938369496236086) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941675) (lf 1022424879364341808) (lf 1941675) (lf 1941675)) (node (lf 3383707) (lf 6789194542823244169252) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 918833288956182580) (lf 1044956072580546622) (lf 1597587)) (node (lf 1417261) (lf 94566456148012) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 981896875395989580) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986667575) (lf 6493974566855176880140) (lf 7986667575) (lf 7986667575))) (node (node (lf 918813498284261508) (lf 112159112527948) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170899) (lf 7896044228741662457902) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 1035947769519194202) (lf 1777753) (lf 1777753)) (node (lf 3227941) (lf 8191201123528620867598) (lf 3227941) (lf 3227941))) (node (node (lf 1253401) (lf 8926511224) (lf 1253401) (lf 1253401)) (node (lf 33539064504349) (lf 963869282075836468) (lf 33539064504349) (lf 33539064504349)) (node (lf 107598678076771388835266596) (lf 1022418280549646358) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440987) (lf 990895282181341206) (lf 3440987) (lf 3440987))) (node (node (lf 29140078370853) (lf 112156629106716) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 125352379449398) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941677) (lf 138003474743352) (lf 1941677) (lf 1941677)) (node (lf 102258473926663) (lf 990888686185218086) (lf 102258473926663) (lf 102258473926663)))) (node (node (node (lf 1171591) (lf 8926167094) (lf 1171591) (lf 1171591)) (node (lf 103915728511117) (lf 94564443127852) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513262256791027728) (lf 117656066375764) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 14020088513050675347516) (lf 7969786150348663422988) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214731789) (lf 117656804655190) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447573) (lf 95663954755630) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564376728) (lf 126452293927014) (lf 14564376728) (lf 14564376728)) (node (lf 3260721) (lf 8560009907512451268628) (lf 3260721) (lf 3260721))) (node (node (lf 14563877013) (lf 810743593928343580) (lf 14563877013) (lf 14563877013)) (node (lf 34638576148527) (lf 98964503003188) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076843046387410583718) (lf 1022421579755667488) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359079) (lf 990883188224344096) (lf 3359079) (lf 3359079))) (node (node (lf 88858040197222780681601030) (lf 117655797940252) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047159881) (lf 963872580610719802) (lf 7047159881) (lf 7047159881)) (node (lf 958563) (lf 124809335259198) (lf 958563) (lf 958563)) (node (lf 783720902088310828) (lf 990893084902883376) (lf 783720902088310828) (lf 783720902088310828)))) (node (node (node (lf 1384583) (lf 8926511158) (lf 1384583) (lf 1384583)) (node (lf 97318524510375) (lf 94566053838892) (lf 97318524510375) (lf 97318524510375)) (node (lf 48933972369477) (lf 126452159529044) (lf 48933972369477) (lf 48933972369477)) (node (lf 3227913) (lf 8560172032700990390284) (lf 3227913) (lf 3227913))) (node (node (lf 3422724115) (lf 119855089664005) (lf 3422724115) (lf 3422724115)) (node (lf 34638307680295) (lf 981880384734838830) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832845004) (lf 120955675107340) (lf 14832845004) (lf 14832845004)) (node (lf 3506491) (lf 7969840197942238478356) (lf 3506491) (lf 3506491))) (node (node (lf 10478020867438799912972) (lf 963869282075574300) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1548473) (lf 112155823800374) (lf 1548473) (lf 1548473)) (node (lf 15638241481) (lf 1022435873675477028) (lf 15638241481) (lf 15638241481)) (node (lf 3252619) (lf 7674692299359418548256) (lf 3252619) (lf 3252619))) (node (node (lf 3288670245) (lf 125352782102556) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 8412697184591615311930) (lf 13758980291) (lf 13758980291)) (node (lf 2023651) (lf 124809335406672) (lf 2023651) (lf 2023651)) (node (lf 94567060701228) (lf 7010609525898806263864) (lf 94567060701228) (lf 94567060701228))))) (node (node (node (node (lf 77978150488493595035746308) (lf 95665565057029) (lf 990910677894496316) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 810742498980167724) (lf 3959808043) (lf 3959808043)) (node (lf 114912724033677) (lf 963882476215369804) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852433461) (lf 6936642381429482881036) (lf 7852433461) (lf 7852433461))) (node (node (lf 11476787339) (lf 1035930175722176519) (lf 11476787339) (lf 11476787339)) (node (lf 11879686289) (lf 837765192095285294) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415303) (lf 117656066654294) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277079) (lf 6936723447322287325198) (lf 3277079) (lf 3277079))) (node (node (lf 83572884127876) (lf 126452763689062) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751533025091634) (lf 98964502659124) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1585320401054597152) (lf 1022421578950361108) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3375445) (lf 8560009908611962896406) (lf 3375445) (lf 3375445))) (node (node (lf 10625756950164750401552) (lf 102260219002908) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 125907840311491) (lf 119853210615862) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056363) (lf 1022435874480783408) (lf 2056363) (lf 2056363)) (node (lf 3506559) (lf 6936804524210208047140) (lf 3506559) (lf 3506559)))) (node (node (node (lf 106501) (lf 981883683739484212) (lf 990910678565584966) (lf 106501)) (node (lf 33538124849165) (lf 837764095133827116) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966988999) (lf 112158508318796) (lf 14966988999) (lf 14966988999)) (node (lf 66527500640313) (lf 7674566187574735667212) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1215980696489771014) (lf 112159246762060) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 33538930286643) (lf 8486340039101441851438) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526963769431) (lf 125352647884896) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227943) (lf 990910674807488526) (lf 3227943) (lf 3227943))) (node (node (lf 5972893719) (lf 783720896249823260) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860061) (lf 8043744285419708792884) (lf 68723570860061) (lf 68723570860061)) (node (lf 8707908163813707907236) (lf 1022425977131155478) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277151) (lf 990900779739562006) (lf 3277151) (lf 3277151))) (node (node (lf 88255274414891845003001860) (lf 112158508154908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503909063) (lf 126452293746742) (lf 15503909063) (lf 15503909063)) (node (lf 8523735143) (lf 1022431477239513148) (lf 8523735143) (lf 8523735143)) (node (lf 9060483100) (lf 8560118003799113007142) (lf 9060483100) (lf 9060483100)))) (node (node (node (lf 204807) (lf 6442893317) (lf 204807) (lf 204807)) (node (lf 8707709976289488486564) (lf 94566456393772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712273) (lf 119854821228628) (lf 1712273) (lf 1712273)) (node (lf 69826438225983) (lf 7231952416195958210572) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5436088337) (lf 1035945571099918422) (lf 5436088337) (lf 5436088337)) (node (lf 6936804533563976614036) (lf 95665833803822) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1794139) (lf 1022398488668962828) (lf 1794139) (lf 1794139)) (node (lf 3522869) (lf 6936723450620822208532) (lf 3522869) (lf 3522869))) (node (node (lf 1794195) (lf 95663149137948) (lf 1794195) (lf 1794195)) (node (lf 1432179320012849198) (lf 98964503199796) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 57731273498697) (lf 1022435873407041568) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309929) (lf 7231916398394055458848) (lf 3309929) (lf 3309929))) (node (node (lf 96218610196643) (lf 1026940568519524380) (lf 96218610196643) (lf 96218610196643)) (node (lf 15638012103) (lf 1035930175722389562) (lf 15638012103) (lf 15638012103)) (node (lf 974931) (lf 1022425980218163268) (lf 974931) (lf 974931)) (node (lf 94566925910060) (lf 7969840213335401267248) (lf 94566925910060) (lf 94566925910060)))) (node (node (node (lf 1384581) (lf 918836587491065914) (lf 1384581) (lf 1384581)) (node (lf 96218744414351) (lf 1026915281362780204) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308436063486623764) (lf 8456732756) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3195149) (lf 999920072951316492) (lf 3195149) (lf 3195149))) (node (node (lf 12013707411) (lf 119855223881735) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 95665833902126) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332690034775) (lf 1044959917515800588) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309887) (lf 990896381558767636) (lf 3309887) (lf 3309887))) (node (node (lf 1826977) (lf 1035926877187244060) (lf 1826977) (lf 1826977)) (node (lf 1515697) (lf 112158508154934) (lf 1515697) (lf 1515697)) (node (lf 893027) (lf 1022413883576811558) (lf 893027) (lf 893027)) (node (lf 3449251) (lf 8560136014899087638560) (lf 3449251) (lf 3449251))) (node (node (lf 7046832169) (lf 8322482204) (lf 7046832169) (lf 7046832169)) (node (lf 1794251) (lf 981886981804605498) (lf 1794251) (lf 1794251)) (node (lf 2056403) (lf 120960775381080) (lf 2056403) (lf 2056403)) (node (lf 95661135872005) (lf 990895284463042616) (lf 95661135872005) (lf 95661135872005)))))) (node (node (node (node (node (lf 286725) (lf 837765197128482862) (lf 990906279579484216) (lf 286725)) (node (lf 15637749927) (lf 8043564137036567134252) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 102263037886522) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224480056518695862450) (lf 124809469722718) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1384601) (lf 963872580610506759) (lf 1384601) (lf 1384601)) (node (lf 855780147877691534) (lf 94566456688684) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 52232775720983) (lf 981902374967394390) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260687) (lf 6124994650483552600078) (lf 3260687) (lf 3260687))) (node (node (lf 1220629) (lf 8456503303) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 1026916381008625710) (lf 66524279119913) (lf 66524279119913)) (node (lf 14967070935) (lf 1022424877082640398) (lf 14967070935) (lf 14967070935)) (node (lf 3293509) (lf 8191327227616722354196) (lf 3293509) (lf 3293509))) (node (node (lf 1826967) (lf 112155286749212) (lf 1826967) (lf 1826967)) (node (lf 5570601027) (lf 125351037141046) (lf 5570601027) (lf 5570601027)) (node (lf 909355) (lf 1022425978204897318) (lf 909355) (lf 909355)) (node (lf 3391869) (lf 7969876233336327274528) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1138823) (lf 95666572329006) (lf 990900782423916606) (lf 1138823)) (node (lf 11611234443) (lf 963864884029079596) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 112158508220492) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147479) (lf 8559955859918876213260) (lf 8121147479) (lf 8121147479))) (node (node (lf 42333143965709) (lf 102263507877946) (lf 42333143965709) (lf 42333143965709)) (node (lf 3691421747) (lf 95663954509870) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 119855223930970) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178785) (lf 990888684574605326) (lf 3178785) (lf 3178785))) (node (node (lf 10256632912558071889926) (lf 126452293746695) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12685107379) (lf 8412553066105004310580) (lf 12685107379) (lf 12685107379)) (node (lf 1892579) (lf 120956211978260) (lf 1892579) (lf 1892579)) (node (lf 3359063) (lf 990883187553255446) (lf 3359063) (lf 3359063))) (node (node (lf 11476967587) (lf 1035930175722176540) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878649892996) (lf 119855223881782) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315693645) (lf 1022421581366280248) (lf 7315693645) (lf 7315693645)) (node (lf 98959536390151) (lf 8191201135623248773156) (lf 98959536390151) (lf 98959536390151)))) (node (node (node (lf 1220741) (lf 98964502642693) (lf 999920078051590232) (lf 1220741)) (node (lf 97318390292645) (lf 837764097147093036) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362766901390) (lf 112158642733132) (lf 114362766901390) (lf 114362766901390)) (node (lf 1024123) (lf 6936714439023520940044) (lf 1024123) (lf 1024123))) (node (node (lf 1171595) (lf 125353251864660) (lf 1171595) (lf 1171595)) (node (lf 31339638464533) (lf 8043699246124900122670) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769417) (lf 8456732768) (lf 66526963769417) (lf 66526963769417)) (node (lf 3506477) (lf 990874391325884436) (lf 3506477) (lf 3506477))) (node (node (lf 5972959257) (lf 94563637493788) (lf 5972959257) (lf 5972959257)) (node (lf 11658617006051033448476) (lf 981883681256456244) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 108203214782563847118798886) (lf 1022439171270885398) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490145) (lf 6493992592248802672672) (lf 3490145) (lf 3490145))) (node (node (lf 125906229502117) (lf 125351037141020) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286983) (lf 7896125300132025040954) (lf 5973286983) (lf 5973286983)) (node (lf 1941681) (lf 138003474776124) (lf 1941681) (lf 1941681)) (node (lf 9060679708) (lf 8191201136722760400934) (lf 9060679708) (lf 9060679708)))) (node (node (node (lf 598033) (lf 125351036895239) (lf 598033) (lf 598033)) (node (lf 1433647) (lf 963864886713696300) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 8053850196) (lf 6107603027) (lf 6107603027)) (node (lf 115457101795695841518534718) (lf 7674692288364302270476) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805715085) (lf 117656804900950) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424645268) (lf 963865986091106350) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967087323) (lf 1022413881831981068) (lf 14967087323) (lf 14967087323)) (node (lf 3227961) (lf 7231952420594004721684) (lf 3227961) (lf 3227961))) (node (node (lf 18143888187405) (lf 1035923578652311580) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564861) (lf 981886979388424246) (lf 1564861) (lf 1564861)) (node (lf 66527500738601) (lf 1022408385884373028) (lf 66527500738601) (lf 66527500738601)) (node (lf 3285391) (lf 8560081971703559094304) (lf 3285391) (lf 3285391))) (node (node (lf 1035923583082487942) (lf 126450683084828) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638077641) (lf 963872581281824826) (lf 15638077641) (lf 15638077641)) (node (lf 111830139851395718072385586) (lf 1044959921273897028) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 94566926155820) (lf 7969930285327948841008) (lf 94566926155820) (lf 94566926155820))))) (node (node (node (node (lf 548871) (lf 95666572001326) (lf 999920075904106552) (lf 548871)) (node (lf 12416589993) (lf 783720901618548780) (lf 12416589993) (lf 12416589993)) (node (lf 12249124496039062568972) (lf 1026922978078392378) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8121131093) (lf 5903597691702104670220) (lf 8121131093) (lf 8121131093))) (node (node (lf 1138699) (lf 102261024309255) (lf 1138699) (lf 1138699)) (node (lf 1369121227842879504) (lf 7896017207143898185774) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 103367511432038939215151126) (lf 8486529212276024311894) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195157) (lf 6789122473134578204686) (lf 3195157) (lf 3195157))) (node (node (lf 46732801187861) (lf 125352647884805) (lf 46732801187861) (lf 46732801187861)) (node (lf 11511308765289750265880) (lf 95665968316462) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332690018385) (lf 1022399588717477908) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260743) (lf 6789122477532624715798) (lf 3260743) (lf 3260743))) (node (node (lf 999903581619536014) (lf 6442893340) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 8338874188302428700867) (lf 8456405046) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133264657432618) (lf 1044959919260631078) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3506557) (lf 8191327234213792120864) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1335435) (lf 95666572345390) (lf 990910678028714046) (lf 1335435)) (node (lf 12550758563) (lf 1035922479140749356) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 963882478497087564) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523800631) (lf 7969669056758351577100) (lf 8523800631) (lf 8523800631))) (node (node (lf 81000834017453136398098436) (lf 102263037575175) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3959873587) (lf 95665967775790) (lf 3959873587) (lf 3959873587)) (node (lf 9076770979996205891734) (lf 1026940570264436826) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326241) (lf 7674692289463813898254) (lf 3326241) (lf 3326241))) (node (node (lf 14429659287) (lf 8322482183) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150620029098) (lf 837768495193604148) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 57731139018789) (lf 1022405086409916438) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277145) (lf 7010609507207108591638) (lf 3277145) (lf 3277145))) (node (node (lf 12013887651) (lf 112155823800348) (lf 12013887651) (lf 12013887651)) (node (lf 12027736542807803314182) (lf 8322285622) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315497005) (lf 1022431476971077688) (lf 7315497005) (lf 7315497005)) (node (lf 9060139036) (lf 999920074561929252) (lf 9060139036) (lf 9060139036)))) (node (node (node (lf 188423) (lf 102263507337270) (lf 188423) (lf 188423)) (node (lf 103915728511141) (lf 918828890305691692) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 1026938369496236116) (lf 1712209) (lf 1712209)) (node (lf 2056411) (lf 7010510422517748121612) (lf 2056411) (lf 2056411))) (node (node (lf 2214731791) (lf 9060712532) (lf 2214731791) (lf 2214731791)) (node (lf 103916265447603) (lf 918829989951537198) (lf 103916265447603) (lf 103916265447603)) (node (lf 103972048137830297584074776) (lf 125352782299236) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3178801) (lf 7969714097152671875092) (lf 3178801) (lf 3178801))) (node (node (lf 14563877015) (lf 94566053412892) (lf 14563877015) (lf 14563877015)) (node (lf 12685058221) (lf 1026919677798645812) (lf 12685058221) (lf 12685058221)) (node (lf 1108013067185963206) (lf 1022413883174158368) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3424613) (lf 6936723457217891975200) (lf 3424613) (lf 3424613))) (node (node (lf 8412526040113556504708) (lf 8456405020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028805) (lf 918836586618650682) (lf 7047028805) (lf 7047028805)) (node (lf 1712305) (lf 972881979761164350) (lf 1712305) (lf 1712305)) (node (lf 8926511132) (lf 990910676418101286) (lf 8926511132) (lf 8926511132)))) (node (node (node (lf 1106053) (lf 8926494774) (lf 1106053) (lf 1106053)) (node (lf 34637770711055) (lf 981879285088993324) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 125352647884884) (lf 14430134419) (lf 14430134419)) (node (lf 3383707) (lf 8560136003903971360780) (lf 3383707) (lf 3383707))) (node (node (lf 7674638256168252850316) (lf 1026940568519524359) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930791) (lf 8486484154289517969454) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956933029675210) (lf 1022425976460066828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391803) (lf 7010609506107596963860) (lf 3391803) (lf 3391803))) (node (node (lf 1279055281669775380) (lf 98959670804508) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 1564849) (lf 102262634922038) (lf 1564849) (lf 1564849)) (node (lf 15638257893) (lf 1022421580024102948) (lf 15638257893) (lf 15638257893)) (node (lf 3424627) (lf 990893083829141536) (lf 3424627) (lf 3424627))) (node (node (lf 3288670247) (lf 1035953265466703900) (lf 3288670247) (lf 3288670247)) (node (lf 6107521091) (lf 963872583160873018) (lf 6107521091) (lf 6107521091)) (node (lf 2007251) (lf 1022439174492110918) (lf 2007251) (lf 2007251)) (node (lf 94566926450732) (lf 8191327243009885143088) (lf 94566926450732) (lf 94566926450732))))) (node (node (node (node (lf 286739) (lf 981880385338818606) (lf 7969930291925018607676) (lf 286739)) (node (lf 1400875) (lf 810742497369554988) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 102262903865402) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389566517) (lf 990869992742436876) (lf 8389566517) (lf 8389566517))) (node (node (lf 11476770955) (lf 1026922976333217799) (lf 11476770955) (lf 11476770955)) (node (lf 11879702701) (lf 810743598491795502) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748167) (lf 1035945570093285462) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162391) (lf 7969714093854136991758) (lf 3162391) (lf 3162391))) (node (node (lf 83418980840616371656237060) (lf 125353252077668) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716906541208) (lf 98962489393204) (lf 101716906541208) (lf 101716906541208)) (node (lf 1585320401457315920) (lf 1022413882368851988) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244369) (lf 7969714098252183502870) (lf 3244369) (lf 3244369))) (node (node (lf 1297054836503805968) (lf 8321941532) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 97926090784102505085681668) (lf 117655797940278) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859787) (lf 1022425978875985968) (lf 1859787) (lf 1859787)) (node (lf 3408255) (lf 6936768495413189017636) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597603) (lf 98964972666932) (lf 990910678431367236) (lf 1597603)) (node (lf 33538393350181) (lf 7527109346167288709164) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027415751) (lf 981896877275037772) (lf 14027415751) (lf 14027415751)) (node (lf 16577781975) (lf 6789122472035066576908) (lf 16577781975) (lf 16577781975))) (node (node (lf 918828891447050372) (lf 112158508154887) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550824099) (lf 8043618181331607306286) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348821) (lf 119855089909850) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260709) (lf 990896381156114446) (lf 3260709) (lf 3260709))) (node (node (lf 1677910037) (lf 8456699911) (lf 1677910037) (lf 1677910037)) (node (lf 68723570860085) (lf 98962489638964) (lf 68723570860085) (lf 68723570860085)) (node (lf 128108474179749) (lf 1022420479572934678) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473755) (lf 8191201127926667378710) (lf 3473755) (lf 3473755))) (node (node (lf 55528894341157) (lf 1026932871938015260) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430036163) (lf 125352647884854) (lf 14430036163) (lf 14430036163)) (node (lf 15906676941) (lf 1044959920468590648) (lf 15906676941) (lf 15906676941)) (node (lf 102263641554972) (lf 8560081975002093977638) (lf 102263641554972) (lf 102263641554972)))) (node (node (node (lf 1237127) (lf 9060384822) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 1026915279752036396) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712333) (lf 117656200593492) (lf 1712333) (lf 1712333)) (node (lf 1711436586065756220) (lf 990888684440387596) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 3288473613) (lf 1026938369496236039) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 1026916379263664174) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311374549144) (lf 8456732792) (lf 119311374549144) (lf 119311374549144)) (node (lf 3309873) (lf 6493992585651732906004) (lf 3309873) (lf 3309873))) (node (node (lf 14563942553) (lf 95661135872028) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705591) (lf 1026919679543509044) (lf 69823216705591) (lf 69823216705591)) (node (lf 1108012517094375590) (lf 1022424878290599968) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408231) (lf 8560036935707285307424) (lf 3408231) (lf 3408231))) (node (node (lf 88859811084653856798556166) (lf 117656066375708) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 981886979388637242) (lf 13490512069) (lf 13490512069)) (node (lf 958547) (lf 138003474792510) (lf 958547) (lf 958547)) (node (lf 783720902222528556) (lf 8560118009296671146032) (lf 783720902222528556) (lf 783720902222528556)))) (node (node (node (lf 1646727) (lf 8456159239) (lf 1646727) (lf 1646727)) (node (lf 97318524510351) (lf 94566322274348) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933972369429) (lf 126452293746772) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260681) (lf 990906276626694156) (lf 3260681) (lf 3260681))) (node (node (lf 5570207763) (lf 119855089664007) (lf 5570207763) (lf 5570207763)) (node (lf 34638307581975) (lf 1026916379263762478) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832845004) (lf 124809334849548) (lf 14832845004) (lf 14832845004)) (node (lf 3522875) (lf 990895282047123476) (lf 3522875) (lf 3522875))) (node (node (lf 1319063) (lf 981883680853491740) (lf 1319063) (lf 1319063)) (node (lf 1548465) (lf 963882476215304246) (lf 1548465) (lf 1548465)) (node (lf 15638241449) (lf 124809335046180) (lf 15638241449) (lf 15638241449)) (node (lf 3375481) (lf 7969840204539308245024) (lf 3375481) (lf 3375481))) (node (node (lf 3825541157) (lf 126451891093532) (lf 3825541157) (lf 3825541157)) (node (lf 14698520779) (lf 8486484160886587736122) (lf 14698520779) (lf 14698520779)) (node (lf 2023635) (lf 138003474939984) (lf 2023635) (lf 2023635)) (node (lf 94566926499884) (lf 7231970454783723536440) (lf 94566926499884) (lf 94566926499884))))) (node (node (node (node (lf 1138821) (lf 95666438078510) (lf 8191327249606954909756) (lf 1138821)) (node (lf 3959775267) (lf 810742499248603180) (lf 3959775267) (lf 3959775267)) (node (lf 130306960662733) (lf 112156629172300) (lf 130306960662733) (lf 130306960662733)) (node (lf 16443547829) (lf 7010429357724455305228) (lf 16443547829) (lf 16443547829))) (node (node (lf 1400971) (lf 1035930177937129530) (lf 1400971) (lf 1400971)) (node (lf 1450157) (lf 918829986595913774) (lf 1450157) (lf 1450157)) (node (lf 119311441649815) (lf 117656200872022) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293463) (lf 990883187016384526) (lf 3293463) (lf 3293463))) (node (node (lf 810731505810817156) (lf 126452159528967) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104751533025091626) (lf 7527109350565335220276) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1859683) (lf 1022424877485293588) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 7969732112650693017622) (lf 3391829) (lf 3391829))) (node (node (lf 1319065) (lf 963872580610506780) (lf 1319065) (lf 1319065)) (node (lf 918844288368394372) (lf 1026940568519524406) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1663147) (lf 124809335144496) (lf 1663147) (lf 1663147)) (node (lf 3539327) (lf 7010591500505180471332) (lf 3539327) (lf 3539327)))) (node (node (node (lf 172037) (lf 981883680853491719) (lf 999920076843630662) (lf 172037)) (node (lf 90673421238059478307651620) (lf 8412553061706957799468) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027382927) (lf 112158642536524) (lf 14027382927) (lf 14027382927)) (node (lf 13872496543863466164312) (lf 990879888347234316) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 9961448974183116652550) (lf 6443139077) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638579237) (lf 837765196256067630) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526426882121) (lf 125352782102624) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309863) (lf 999920073085534222) (lf 3309863) (lf 3309863))) (node (node (lf 2214797333) (lf 810742494416699420) (lf 2214797333) (lf 2214797333)) (node (lf 33538661785629) (lf 963869282746941492) (lf 33538661785629) (lf 33538661785629)) (node (lf 9003074083391570215076) (lf 1022431474689376278) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3318163) (lf 990906277297782806) (lf 3318163) (lf 3318163))) (node (node (lf 99517413499043) (lf 112158642372636) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466154191170060422) (lf 8322482230) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927727) (lf 972880880249536572) (lf 7449927727) (lf 7449927727)) (node (lf 125353386082332) (lf 7010609516003201613862) (lf 125353386082332) (lf 125353386082332)))) (node (node (node (lf 204805) (lf 6442893319) (lf 204805) (lf 204805)) (node (lf 8707655931444491223180) (lf 8043744281021662281772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027432137) (lf 119855089664084) (lf 14027432137) (lf 14027432137)) (node (lf 14093884496544902529118) (lf 7969822179145682452492) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5436219409) (lf 117655797940229) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759972) (lf 95665968021550) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765696389844703002698) (lf 1022399588180606988) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3424567) (lf 990883187419037716) (lf 3424567) (lf 3424567))) (node (node (lf 1532043) (lf 963865983540641820) (lf 1532043) (lf 1532043)) (node (lf 12819325103) (lf 98964503232564) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498665) (lf 124809335013408) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342697) (lf 7674638256163890004000) (lf 3342697) (lf 3342697))) (node (node (lf 127005338427555) (lf 119854821228572) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399365) (lf 102262635135034) (lf 14027399365) (lf 14027399365)) (node (lf 974899) (lf 1022431477776384068) (lf 974899) (lf 974899)) (node (lf 94567060127788) (lf 990895283926171696) (lf 94567060127788) (lf 94567060127788)))) (node (node (node (lf 1646725) (lf 918836583665713159) (lf 1646725) (lf 1646725)) (node (lf 855780697969082534) (lf 1026915281496997932) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 12544308434414017740820) (lf 981902372954128470) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3244301) (lf 1044956069225103372) (lf 3244301) (lf 3244301))) (node (node (lf 14161191059) (lf 126452897726560) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 95665968119854) (lf 1515577) (lf 1515577)) (node (lf 69825498701915) (lf 1022405085873045518) (lf 69825498701915) (lf 69825498701915)) (node (lf 3350935) (lf 7969930269934786052116) (lf 3350935) (lf 3350935))) (node (node (lf 10805764239) (lf 98964099989532) (lf 10805764239) (lf 10805764239)) (node (lf 1515681) (lf 112158642372662) (lf 1515681) (lf 1515681)) (node (lf 893003) (lf 1022418281623388198) (lf 893003) (lf 893003)) (node (lf 3473785) (lf 7674701306558673305632) (lf 3473785) (lf 3473785))) (node (node (lf 7046897705) (lf 8456699932) (lf 7046897705) (lf 7046897705)) (node (lf 1663115) (lf 1026922976333529146) (lf 1663115) (lf 1663115)) (node (lf 2056371) (lf 124809335472216) (lf 2056371) (lf 2056371)) (node (lf 95666437537838) (lf 8191201146618365050936) (lf 95666437537838) (lf 95666437537838)))))) (node (node (node (node (node (lf 90119) (lf 837765192095219719) (lf 8191291218610912624696) (lf 90119)) (node (lf 11879653541) (lf 783720899605282860) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 8486529196882861523002) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007157) (lf 138003609256030) (lf 2007157) (lf 2007157))) (node (node (lf 1646745) (lf 981886982274367546) (lf 1646745) (lf 1646745)) (node (lf 1450033) (lf 94566456721452) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1035945568885276758) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293455) (lf 7305586271203111387150) (lf 3293455) (lf 3293455))) (node (node (lf 29139004465171) (lf 9060728928) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279119897) (lf 1035923580129165358) (lf 66524279119897) (lf 66524279119897)) (node (lf 14967070935) (lf 1022431474152505358) (lf 14967070935) (lf 14967070935)) (node (lf 3342661) (lf 999920073488187412) (lf 3342661) (lf 3342661))) (node (node (lf 1564815) (lf 5637586972) (lf 1564815) (lf 1564815)) (node (lf 13356277955) (lf 126450682986550) (lf 13356277955) (lf 13356277955)) (node (lf 811083) (lf 1022431475763118118) (lf 811083) (lf 811083)) (node (lf 3416479) (lf 990899680899006496) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204359) (lf 95665967710213) (lf 7969930293024530235454) (lf 1204359)) (node (lf 11745452195) (lf 981879282806997036) (lf 11745452195) (lf 11745452195)) (node (lf 130306960629901) (lf 112158642438220) (lf 130306960629901) (lf 130306960629901)) (node (lf 8121147447) (lf 5903633720499123699724) (lf 8121147447) (lf 8121147447))) (node (node (lf 42334217805837) (lf 102262903357447) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959857203) (lf 1026916379263418414) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 8486529214475047567450) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211553) (lf 6936804512115580141582) (lf 3211553) (lf 3211553))) (node (node (lf 10256777027746147745798) (lf 126452897923174) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12685107371) (lf 8486340042399976734772) (lf 12685107371) (lf 12685107371)) (node (lf 1859779) (lf 124809334915092) (lf 1859779) (lf 1859779)) (node (lf 3424599) (lf 6936804516513626652694) (lf 3424599) (lf 3424599))) (node (node (lf 12013838499) (lf 102262634922012) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 125351037239350) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 882806688678707256) (lf 7315693613) (lf 7315693613)) (node (lf 98965106622492) (lf 990900780679086116) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 1351813) (lf 98964973010996) (lf 1044956074325377112) (lf 1351813)) (node (lf 97318390292621) (lf 7896125292435443646508) (lf 97318390292621) (lf 97318390292621)) (node (lf 122059750981774) (lf 112158642765900) (lf 122059750981774) (lf 122059750981774)) (node (lf 1040507) (lf 7010501415318493364236) (lf 1040507) (lf 1040507))) (node (node (lf 1433743) (lf 8926462036) (lf 1433743) (lf 1433743)) (node (lf 33538661720085) (lf 918829987938271278) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769369) (lf 1035953267077333092) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522861) (lf 6789122476433113088020) (lf 3522861) (lf 3522861))) (node (node (lf 5973155865) (lf 963864884028997660) (lf 5973155865) (lf 5973155865)) (node (lf 12685107381) (lf 981883682867068980) (lf 12685107381) (lf 12685107381)) (node (lf 108203214755541699262988326) (lf 1044959918186889238) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3514795) (lf 7010501426313609642016) (lf 3514795) (lf 3514795))) (node (node (lf 6641602578041397330052) (lf 126450682986524) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028807) (lf 8043699252721969889338) (lf 7047028807) (lf 7047028807)) (node (lf 1908945) (lf 1044959920737026108) (lf 1908945) (lf 1908945)) (node (lf 8926494748) (lf 990896382766727206) (lf 8926494748) (lf 8926494748)))) (node (node (node (lf 335897) (lf 126452763508790) (lf 335897) (lf 335897)) (node (lf 34637904994343) (lf 981879283209945132) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107619411) (lf 8322285652) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 7969840193544191967244) (lf 3162371) (lf 3162371))) (node (node (lf 11879456909) (lf 119853210615813) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930803) (lf 963865986225324078) (lf 34638441930803) (lf 34638441930803)) (node (lf 14832853203) (lf 1022418279878557708) (lf 14832853203) (lf 14832853203)) (node (lf 3277113) (lf 7969822183543728963604) (lf 3277113) (lf 3277113))) (node (node (lf 33537319477269) (lf 95665565057052) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819308721) (lf 102261024309302) (lf 12819308721) (lf 12819308721)) (node (lf 13282128667113555558440) (lf 1022413883442593828) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3482023) (lf 6936804522011184791584) (lf 3482023) (lf 3482023))) (node (node (lf 1035923583015338118) (lf 8053850140) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143177) (lf 8412679170193105797178) (lf 15638143177) (lf 15638143177)) (node (lf 2023669) (lf 1022431477910601798) (lf 2023669) (lf 2023669)) (node (lf 981879285827190828) (lf 990906279042613296) (lf 981879285827190828) (lf 981879285827190828))))) (node (node (node (node (lf 155659) (lf 981880382318559237) (lf 990896384243122236) (lf 155659)) (node (lf 15637815465) (lf 6862999537914772619308) (lf 15637815465) (lf 15637815465)) (node (lf 12249124497688531337228) (lf 1035930176930496570) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8121131061) (lf 6493893502061884063756) (lf 8121131061) (lf 8121131061))) (node (node (lf 1006739467) (lf 102263641866298) (lf 1006739467) (lf 1006739467)) (node (lf 1369121227842846736) (lf 8043591159733843034158) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 103367511405016791359471638) (lf 1026938370838528086) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227925) (lf 6936696425724523053070) (lf 3227925) (lf 3227925))) (node (node (lf 83417800140907063963435012) (lf 125353252061284) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11511308765289616048152) (lf 95665968349230) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332690018337) (lf 1022405086275698708) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293511) (lf 6936696430122569564182) (lf 3293511) (lf 3293511))) (node (node (lf 1318945) (lf 125351036895260) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 981902372551442486) (lf 1613893) (lf 1613893)) (node (lf 1941731) (lf 1022418282294476848) (lf 1941731) (lf 1941731)) (node (lf 3539325) (lf 999920074293493792) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597579) (lf 98964972421172) (lf 8191327250706466537534) (lf 1597579)) (node (lf 12550758539) (lf 94566053494828) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 963882478765523020) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986798679) (lf 990874390789013516) (lf 7986798679) (lf 7986798679))) (node (node (lf 112711552835723) (lf 112159112200268) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550840499) (lf 7527109347266800336942) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061472918) (lf 1035947769116541018) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178789) (lf 7969840194643703595022) (lf 3178789) (lf 3178789))) (node (node (lf 14429642899) (lf 9060712568) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 8043699249423435006004) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280644) (lf 1022408384944848918) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359067) (lf 7674692293861860409366) (lf 3359067) (lf 3359067))) (node (node (lf 8338730055520019054755) (lf 963882476215304220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 8456503350) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941733) (lf 1022435875017654328) (lf 1941733) (lf 1941733)) (node (lf 102258473926661) (lf 6789194543922755797030) (lf 102258473926661) (lf 102258473926661)))) (node (node (node (lf 319495) (lf 102258474139655) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 918828890439909420) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632368042000) (lf 1035945568885194836) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056379) (lf 7969741114352389636108) (lf 2056379) (lf 2056379))) (node (node (lf 3288473615) (lf 8926511188) (lf 3288473615) (lf 3288473615)) (node (lf 103915996995749) (lf 963865983540953134) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564376776) (lf 126452159676518) (lf 14564376776) (lf 14564376776)) (node (lf 3211569) (lf 990879888884105236) (lf 3211569) (lf 3211569))) (node (node (lf 10805780629) (lf 94566321848348) (lf 10805780629) (lf 10805780629)) (node (lf 103916332548268) (lf 98964100350004) (lf 103916332548268) (lf 103916332548268)) (node (lf 1108013067185963174) (lf 1022418281220735008) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3457381) (lf 7231871362397781671968) (lf 3457381) (lf 3457381))) (node (node (lf 1368103) (lf 981902372551442460) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 918836586887086138) (lf 5973352521) (lf 5973352521)) (node (lf 129757943038128) (lf 1022435875420307518) (lf 129757943038128) (lf 129757943038128)) (node (lf 8455946247) (lf 8191327237512327004198) (lf 8455946247) (lf 8455946247)))) (node (node (node (lf 1187975) (lf 9060712502) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169894) (lf 981879285223211052) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569923) (lf 125352782102612) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 990896381021896716) (lf 3178761) (lf 3178761))) (node (node (lf 1204243) (lf 1035947767908483079) (lf 1204243) (lf 1204243)) (node (lf 34638441930775) (lf 981880384332185646) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832845004) (lf 1022431474018287628) (lf 14832845004) (lf 14832845004)) (node (lf 3440955) (lf 7231970434992514236436) (lf 3440955) (lf 3440955))) (node (node (lf 1279055281669775372) (lf 837768490630152220) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 1564833) (lf 102262903357494) (lf 1564833) (lf 1564833)) (node (lf 15638257865) (lf 1022424878559035428) (lf 15638257865) (lf 15638257865)) (node (lf 3506547) (lf 8191183119025716002848) (lf 3506547) (lf 3506547))) (node (node (lf 3825541159) (lf 125352379449372) (lf 3825541159) (lf 3825541159)) (node (lf 6107521035) (lf 963872583295090746) (lf 6107521035) (lf 6107521035)) (node (lf 2007219) (lf 1044959921408114758) (lf 2007219) (lf 2007219)) (node (lf 94567060668460) (lf 999920075367235632) (lf 94567060668460) (lf 94567060668460))))) (node (node (node (node (lf 548883) (lf 95666572099630) (lf 990906279847919676) (lf 548883)) (node (lf 3154485291) (lf 8412526040109193527340) (lf 3154485291) (lf 3154485291)) (node (lf 121509793849485) (lf 102263038083130) (lf 121509793849485) (lf 121509793849485)) (node (lf 7852564565) (lf 6124985642184786214924) (lf 7852564565) (lf 7852564565))) (node (node (lf 13624254603) (lf 1035930175722176517) (lf 13624254603) (lf 13624254603)) (node (lf 1450159) (lf 810743598760230958) (lf 1450159) (lf 1450159)) (node (lf 122610110881991) (lf 1035945570361720918) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211543) (lf 990879888481452046) (lf 3211543) (lf 3211543))) (node (node (lf 99516071190675) (lf 125352782102535) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 98964100005940) (lf 1531963) (lf 1531963)) (node (lf 1585320401457315872) (lf 1022418280415428628) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260753) (lf 990879889018322966) (lf 3260753) (lf 3260753))) (node (node (lf 10625756950164750401552) (lf 8456159260) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 97926681079912863791333380) (lf 117656066375734) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859755) (lf 1022431476434206768) (lf 1859755) (lf 1859755)) (node (lf 3441023) (lf 990888686051000356) (lf 3441023) (lf 3441023)))) (node (node (node (lf 7158066364012550996100) (lf 963869285229969460) (lf 999920076709412932) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 7896044227642150830124) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989003) (lf 981896877409255500) (lf 14966989003) (lf 14966989003)) (node (lf 16577773782) (lf 7010483400919983849484) (lf 16577773782) (lf 16577773782))) (node (node (lf 918828891648401540) (lf 112159246745676) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824083) (lf 837765194645454894) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882133) (lf 119855224127578) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309861) (lf 8191237152325639897102) (lf 3309861) (lf 3309861))) (node (node (lf 2214797335) (lf 8926511228) (lf 2214797335) (lf 2214797335)) (node (lf 33539064438813) (lf 98964100251700) (lf 33539064438813) (lf 33539064438813)) (node (lf 9003074085041039229124) (lf 1022421579084578838) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490139) (lf 990896381692985366) (lf 3490139) (lf 3490139))) (node (node (lf 88253503491431971867082756) (lf 1035940071326973980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503777987) (lf 125352782102582) (lf 15503777987) (lf 15503777987)) (node (lf 15906676909) (lf 1022421581634715708) (lf 15906676909) (lf 15906676909)) (node (lf 117656804573212) (lf 6936804525309719674918) (lf 117656804573212) (lf 117656804573212)))) (node (node (node (lf 1368199) (lf 117656670355510) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 94566053740588) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432081) (lf 119853210615892) (lf 14027432081) (lf 14027432081)) (node (lf 1711436586065690684) (lf 8191147079233580695564) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5435957261) (lf 1026938371845161046) (lf 5435957261) (lf 5435957261)) (node (lf 134702591025301) (lf 1035923578652622894) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311374549144) (lf 124807724097604) (lf 119311374549144) (lf 119311374549144)) (node (lf 3391797) (lf 7010501419716539875348) (lf 3391797) (lf 3391797))) (node (node (lf 14564139161) (lf 837765192095219740) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705583) (lf 1035926878798266420) (lf 69823216705583) (lf 69823216705583)) (node (lf 1908841) (lf 1022425977802244128) (lf 1908841) (lf 1908841)) (node (lf 3424615) (lf 6789194540624220913696) (lf 3424615) (lf 3424615))) (node (node (lf 88859811120682653817520134) (lf 117656200593436) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399367) (lf 102261024522298) (lf 14027399367) (lf 14027399367)) (node (lf 958515) (lf 999903577525436478) (lf 958515) (lf 958515)) (node (lf 810742499852582956) (lf 7010609521500759752752) (lf 810742499852582956) (lf 810742499852582956)))) (node (node (node (lf 1187973) (lf 9060728886) (lf 1187973) (lf 1187973)) (node (lf 97318524477583) (lf 94566456492076) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933972254741) (lf 8322482260) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293449) (lf 990910674673270796) (lf 3293449) (lf 3293449))) (node (node (lf 10134659219) (lf 119855828140122) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 1035923578652721198) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810636) (lf 138003474382860) (lf 1810636) (lf 1810636)) (node (lf 3195197) (lf 8191201126827155750932) (lf 3195197) (lf 3195197))) (node (node (lf 1319055) (lf 98962489376796) (lf 1319055) (lf 1319055)) (node (lf 1548449) (lf 981896874993221686) (lf 1548449) (lf 1548449)) (node (lf 1049465172316979368) (lf 138003474579492) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3408249) (lf 990895282852429856) (lf 3408249) (lf 3408249))) (node (node (lf 7046766629) (lf 126452159528988) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 981886981401952314) (lf 13758980235) (lf 13758980235)) (node (lf 2023603) (lf 1022439175163199568) (lf 2023603) (lf 2023603)) (node (lf 94567060717612) (lf 7674692312553558081592) (lf 94567060717612) (lf 94567060717612))))) (node (node (node (node (lf 1204357) (lf 95665833492485) (lf 999920076172542012) (lf 1204357)) (node (lf 11745468587) (lf 810742499382820908) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301325) (lf 1026932871938080844) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023543) (lf 7674512144379207122956) (lf 2023543) (lf 2023543))) (node (node (lf 1663115) (lf 102263507845178) (lf 1663115) (lf 1663115)) (node (lf 1450153) (lf 95663149203502) (lf 1450153) (lf 1450153)) (node (lf 135804250415255) (lf 117656200904790) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326231) (lf 6936768483318561112078) (lf 3326231) (lf 3326231))) (node (node (lf 98966046916740) (lf 126452897906790) (lf 98966046916740) (lf 98966046916740)) (node (lf 11585104750433446281258) (lf 7896044232040197341236) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 827491) (lf 1022425976996937748) (lf 827491) (lf 827491)) (node (lf 3424597) (lf 990882088041611286) (lf 3424597) (lf 3424597))) (node (node (lf 1319057) (lf 981886979388424220) (lf 1319057) (lf 1319057)) (node (lf 8412634141899923931268) (lf 1035947767908483126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1126029664382959786) (lf 138003474677808) (lf 1126029664382959786) (lf 1126029664382959786)) (node (lf 8926494727) (lf 990893084097576996) (lf 8926494727) (lf 8926494727)))) (node (node (node (lf 303109) (lf 1026919680013271092) (lf 990910679236673616) (lf 303109)) (node (lf 90673421184014633310388236) (lf 8486340038001930223660) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14966988943) (lf 1035940072803582028) (lf 14966988943) (lf 14966988943)) (node (lf 13872496543863466164280) (lf 8191075021639542636556) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1215997189231337478) (lf 8926265428) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 31339638579221) (lf 837765196524503086) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769429) (lf 126452159529056) (lf 66526963769429) (lf 66526963769429)) (node (lf 3375405) (lf 5903633724897170210836) (lf 3375405) (lf 3375405))) (node (node (lf 3825410069) (lf 94561624227868) (lf 3825410069) (lf 3825410069)) (node (lf 68723570810925) (lf 963869284357554228) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 1022435872735952918) (lf 1892455) (lf 1892455)) (node (lf 3375457) (lf 990910675344359446) (lf 3375457) (lf 3375457))) (node (node (lf 125906229436579) (lf 117653516222492) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 8456699958) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 1022435875286089788) (lf 8523735087) (lf 8523735087)) (node (lf 126452897726492) (lf 7674692302657953431590) (lf 126452897726492) (lf 126452897726492)))) (node (node (node (lf 335877) (lf 9060483126) (lf 335877) (lf 335877)) (node (lf 8707709976289488486540) (lf 963864884700430380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027432081) (lf 119855223881812) (lf 14027432081) (lf 14027432081)) (node (lf 14093884496544902529086) (lf 990893082486964236) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 9731956877) (lf 117656804851798) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759956) (lf 8043744282121173909550) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558312547588464722) (lf 1022405085738827788) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 3473719) (lf 990888684977258516) (lf 3473719) (lf 3473719))) (node (node (lf 1794187) (lf 981880382318559260) (lf 1794187) (lf 1794187)) (node (lf 1564859) (lf 918836583665713206) (lf 1564859) (lf 1564859)) (node (lf 66527500755017) (lf 138003474546720) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359083) (lf 7969786161343779700768) (lf 3359083) (lf 3359083))) (node (node (lf 783718705347707014) (lf 119855089664028) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270277) (lf 102262903570490) (lf 14564270277) (lf 14564270277)) (node (lf 811091) (lf 1022435875822960708) (lf 811091) (lf 811091)) (node (lf 837764097616855084) (lf 8191201142220318539824) (lf 837764097616855084) (lf 837764097616855084)))) (node (node (node (lf 1253521) (lf 102263507550266) (lf 1253521) (lf 1253521)) (node (lf 792729753094504590) (lf 1035922480617537580) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12544308436063486509076) (lf 8486484176279750525014) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3162383) (lf 6051198666989325418510) (lf 3162383) (lf 3162383))) (node (node (lf 1237139) (lf 9060712544) (lf 1237139) (lf 1237139)) (node (lf 66524279136309) (lf 8486529190285791756334) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825498701911) (lf 1022408384407977998) (lf 69825498701911) (lf 69825498701911)) (node (lf 3547567) (lf 990906277163565076) (lf 3547567) (lf 3547567))) (node (node (lf 14966595727) (lf 98964368424988) (lf 14966595727) (lf 14966595727)) (node (lf 1450145) (lf 117653516222518) (lf 1450145) (lf 1450145)) (node (lf 892971) (lf 1022420480646676518) (lf 892971) (lf 892971)) (node (lf 3187075) (lf 7969849211738563002400) (lf 3187075) (lf 3187075))) (node (node (lf 11342766245) (lf 8456732700) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 1035930175722487866) (lf 14698504387) (lf 14698504387)) (node (lf 1859795) (lf 138003475005528) (lf 1859795) (lf 1859795)) (node (lf 95661135872007) (lf 990896383974686776) (lf 95661135872007) (lf 95661135872007)))))) (node (node (node (node (node (lf 155655) (lf 837765197262700590) (lf 990910677626060856) (lf 155655)) (node (lf 12416524453) (lf 8412499018511429255212) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386436) (lf 1026922977675739194) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389599349) (lf 127558584336488) (lf 8389599349) (lf 8389599349))) (node (node (lf 1646761) (lf 102261024309253) (lf 1646761) (lf 1646761)) (node (lf 11215841098488869093392) (lf 810743594062610478) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641372183) (lf 117656066457686) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 990874390923231246) (lf 3326223) (lf 3326223))) (node (node (lf 46731190509587) (lf 1035953267547095140) (lf 46731190509587) (lf 46731190509587)) (node (lf 11511025036863824265240) (lf 1035923580263383086) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1827035) (lf 124809334865934) (lf 1827035) (lf 1827035)) (node (lf 3162439) (lf 6051252714582900473878) (lf 3162439) (lf 3162439))) (node (node (lf 1826959) (lf 117653515976732) (lf 1826959) (lf 1826959)) (node (lf 13624713411) (lf 8053751862) (lf 13624713411) (lf 13624713411)) (node (lf 811051) (lf 1022435873809694758) (lf 811051) (lf 811051)) (node (lf 3441021) (lf 990906277968871456) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1335431) (lf 95666438127662) (lf 990906279982137406) (lf 1335431)) (node (lf 12550791339) (lf 94564442882092) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132676) (lf 8043744298613848326220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523800679) (lf 6936651388628737638412) (lf 8523800679) (lf 8523800679))) (node (node (lf 80999653353768227677749252) (lf 102263642095674) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557187619) (lf 95665565122606) (lf 3557187619) (lf 3557187619)) (node (lf 8191327264458147414166) (lf 1026940569861783642) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244321) (lf 990893082621181966) (lf 3244321) (lf 3244321))) (node (node (lf 84023517546404981246148614) (lf 8322482181) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819325099) (lf 837768494790950964) (lf 12819325099) (lf 12819325099)) (node (lf 1859747) (lf 138003474448404) (lf 1859747) (lf 1859747)) (node (lf 3178841) (lf 7969822184643240591382) (lf 3178841) (lf 3178841))) (node (node (lf 11476983971) (lf 102262903357468) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 126450683084854) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389501005) (lf 1022424879901212728) (lf 8389501005) (lf 8389501005)) (node (lf 3624108037) (lf 990910676283883556) (lf 3624108037) (lf 3624108037)))) (node (node (node (lf 1613957) (lf 98964502642695) (lf 1044957174105440350) (lf 1613957)) (node (lf 95119232770189) (lf 918828888426643500) (lf 95119232770189) (lf 95119232770189)) (node (lf 122059750949006) (lf 981902372551442516) (lf 122059750949006) (lf 122059750949006)) (node (lf 1007707) (lf 8191093036038052151308) (lf 1007707) (lf 1007707))) (node (node (lf 1187857) (lf 8053751815) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 8412634127599762243630) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103971162662587912732344344) (lf 125352648048740) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3440943) (lf 7010483405318030360596) (lf 3440943) (lf 3440943))) (node (node (lf 10268893333) (lf 981879282806915100) (lf 10268893333) (lf 10268893333)) (node (lf 12685107373) (lf 981883683135504436) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563297027211302) (lf 1022407286104293408) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375461) (lf 990882088712699936) (lf 3375461) (lf 3375461))) (node (node (lf 8412490009117514285188) (lf 8053751836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416069) (lf 918836585008037946) (lf 5436416069) (lf 5436416069)) (node (lf 1908913) (lf 1022424880303865918) (lf 1908913) (lf 1908913)) (node (lf 9060712476) (lf 8191237165519779430438) (lf 9060712476) (lf 9060712476)))) (node (node (node (lf 598041) (lf 8926462006) (lf 598041) (lf 598041)) (node (lf 26941189316623) (lf 8412697176895033917484) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698602707) (lf 8456503380) (lf 14698602707) (lf 14698602707)) (node (lf 3416479) (lf 990895281510252556) (lf 3416479) (lf 3416479))) (node (node (lf 14026940557) (lf 119853210615815) (lf 14026940557) (lf 14026940557)) (node (lf 31339772796967) (lf 981880382721572910) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853195) (lf 1022421578413490188) (lf 14832853195) (lf 14832853195)) (node (lf 3309881) (lf 990893083023835156) (lf 3309881) (lf 3309881))) (node (node (lf 33537319477261) (lf 95665833492508) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819308705) (lf 1026922976333217846) (lf 12819308705) (lf 12819308705)) (node (lf 13282196222757367775272) (lf 1022418281489170468) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3359091) (lf 7674674284960909033504) (lf 3359091) (lf 3359091))) (node (node (lf 1384489) (lf 8322285596) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 8486466146488078221370) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 1022435875957178438) (lf 2056437) (lf 2056437)) (node (lf 94567060471852) (lf 8191291214212866113584) (lf 94567060471852) (lf 94567060471852))))) (node (node (node (node (lf 286731) (lf 981880385204600878) (lf 8191210156016643063868) (lf 286731)) (node (lf 15637881001) (lf 7896017206044386557996) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082885) (lf 1035930177198932026) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389566565) (lf 7674485122781442850828) (lf 8389566565) (lf 8389566565))) (node (node (lf 9597722763) (lf 1026922976333217797) (lf 9597722763) (lf 9597722763)) (node (lf 1369121227708629008) (lf 810743596881182766) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 103367511432038939215052822) (lf 1026938371106963542) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3277077) (lf 7231844330904412749838) (lf 3277077) (lf 3277077))) (node (node (lf 83418980732527781374738436) (lf 125352647884807) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416622761) (lf 837768490630168628) (lf 12416622761) (lf 12416622761)) (node (lf 53332689952801) (lf 1022407285298987028) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342663) (lf 7231844335302459260950) (lf 3342663) (lf 3342663))) (node (node (lf 53328528777241) (lf 126450682740764) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042054213) (lf 117654187327542) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941707) (lf 1022421580829409328) (lf 1941707) (lf 1941707)) (node (lf 3359103) (lf 1044956070567280672) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335443) (lf 837768495663366196) (lf 999920076306759742) (lf 1335443)) (node (lf 6862972516324592599178) (lf 94566321930284) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854107422429315212) (lf 963882478899740748) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798647) (lf 8191029985643268849676) (lf 7986798647) (lf 7986798647))) (node (node (lf 774698310208405636) (lf 112158508154885) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170915) (lf 837765193840148526) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 1035947769384976474) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195173) (lf 990895281644470286) (lf 3195173) (lf 3195173))) (node (node (lf 963853893275631750) (lf 8456699909) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33539064504365) (lf 918833288486420532) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076773038304280612) (lf 1022413882503069718) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391835) (lf 7969840199041750106134) (lf 3391835) (lf 3391835))) (node (node (lf 1351717) (lf 981896874993221660) (lf 1351717) (lf 1351717)) (node (lf 12027736550504451858438) (lf 1035953265466703926) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1941709) (lf 124809335210040) (lf 1941709) (lf 1941709)) (node (lf 102263507337244) (lf 6936768496512700645414) (lf 102263507337244) (lf 102263507337244)))) (node (node (node (lf 581639) (lf 112159112134710) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 981879282807242796) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513254010118275088) (lf 117655797940308) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1711436586065756268) (lf 990883186882166796) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5435957263) (lf 981902372551442439) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447589) (lf 981880382318870574) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311374549144) (lf 126452293894246) (lf 119311374549144) (lf 119311374549144)) (node (lf 3244337) (lf 8191075026037589147668) (lf 3244337) (lf 3244337))) (node (node (lf 12416393365) (lf 94566456066076) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 98964368785460) (lf 1564735) (lf 1564735)) (node (lf 1044962122311188646) (lf 1022420480244023328) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3506533) (lf 7969741125347505913888) (lf 3506533) (lf 3506533))) (node (node (lf 56628540203047) (lf 117654187327516) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047094345) (lf 918836587021303866) (lf 7047094345) (lf 7047094345)) (node (lf 974965) (lf 120959030550590) (lf 974965) (lf 974965)) (node (lf 9060728860) (lf 6936804530807277813808) (lf 9060728860) (lf 9060728860)))) (node (node (node (lf 1253511) (lf 8456159237) (lf 1253511) (lf 1253511)) (node (lf 91277957943849737030778894) (lf 1026915279752134700) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698569875) (lf 126451891093588) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 7969876222341210996748) (lf 3211529) (lf 3211529))) (node (node (lf 1543675923) (lf 119855693889626) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 981880384600621102) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810650) (lf 1022435872064864268) (lf 1810650) (lf 1810650)) (node (lf 3473723) (lf 7674692292762348781588) (lf 3473723) (lf 3473723))) (node (node (lf 1279055281468375052) (lf 98961684070428) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12685090993) (lf 102263037575222) (lf 12685090993) (lf 12685090993)) (node (lf 15638257833) (lf 1022431475628900388) (lf 15638257833) (lf 15638257833)) (node (lf 3539315) (lf 7010609512704666730528) (lf 3539315) (lf 3539315))) (node (node (lf 7046766631) (lf 125352647884828) (lf 7046766631) (lf 7046766631)) (node (lf 1679563) (lf 981886979791339578) (lf 1679563) (lf 1679563)) (node (lf 2056439) (lf 1022435876628267088) (lf 2056439) (lf 2056439)) (node (lf 94566926483500) (lf 1044956071641022512) (lf 94566926483500) (lf 94566926483500))))) (node (node (node (node (lf 548899) (lf 1026916381478387758) (lf 8191291220809935880252) (lf 548899)) (node (lf 3959791659) (lf 8486313016404165951532) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301381) (lf 102263038115898) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852564533) (lf 6789068428839538032652) (lf 7852564533) (lf 7852564533))) (node (node (lf 1171595) (lf 1035930177802911802) (lf 1171595) (lf 1171595)) (node (lf 11879686313) (lf 810743598894448686) (lf 11879686313) (lf 11879686313)) (node (lf 135804653084887) (lf 1035945570495938646) (lf 135804653084887) (lf 135804653084887)) (node (lf 3227927) (lf 8560009904213916385294) (lf 3227927) (lf 3227927))) (node (node (lf 810731505810817156) (lf 125353386295396) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550665770) (lf 98964368441396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1585320401457250336) (lf 1022420479438716948) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342673) (lf 8191075027137100775446) (lf 3342673) (lf 3342673))) (node (node (lf 1297089471455625232) (lf 918836583665713180) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 97926681115941660810297348) (lf 117656200593462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056395) (lf 972874283179769904) (lf 2056395) (lf 2056395)) (node (lf 3473791) (lf 8191147092427720228900) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1089541) (lf 981883680853491717) (lf 990906280519008326) (lf 1089541)) (node (lf 33538393350157) (lf 8043618180232095678508) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027415695) (lf 112158239883340) (lf 14027415695) (lf 14027415695)) (node (lf 66528306077753) (lf 7231844329804901122060) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1171471) (lf 112159112544332) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 8412553062806469427246) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 119855224160346) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162407) (lf 990906276760911886) (lf 3162407) (lf 3162407))) (node (node (lf 3825410071) (lf 9060728956) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860077) (lf 98964502904884) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003074085041039229092) (lf 1022424877619511318) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3539291) (lf 8191237156723686408214) (lf 3539291) (lf 3539291))) (node (node (lf 88255274378863047984037892) (lf 112158239719452) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044291) (lf 126451891093558) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906480301) (lf 1022424880169648188) (lf 15906480301) (lf 15906480301)) (node (lf 119855827861532) (lf 990893084231794726) (lf 119855827861532) (lf 119855827861532)))) (node (node (node (lf 1630343) (lf 119855693643830) (lf 1630343) (lf 1630343)) (node (lf 6936768500368374268044) (lf 94566322176044) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712329) (lf 1035947767908483156) (lf 1712329) (lf 1712329)) (node (lf 14020088513050675347516) (lf 6936804511016068513804) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3288604689) (lf 1035945570965700694) (lf 3288604689) (lf 3288604689)) (node (lf 103915996881045) (lf 95665565368366) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564262040) (lf 1022395190134030348) (lf 14564262040) (lf 14564262040)) (node (lf 3424565) (lf 990882087907393556) (lf 3424565) (lf 3424565))) (node (node (lf 1532051) (lf 918829986595848220) (lf 1532051) (lf 1532051)) (node (lf 69823216672815) (lf 98964368982068) (lf 69823216672815) (lf 69823216672815)) (node (lf 66527500755045) (lf 1022431475360464928) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457383) (lf 6936768493214165762080) (lf 3457383) (lf 3457383))) (node (node (lf 88859811120685952419553286) (lf 119853210615836) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270279) (lf 1026922976333430842) (lf 14564270279) (lf 14564270279)) (node (lf 974947) (lf 1044959920871243838) (lf 974947) (lf 974947)) (node (lf 94561624227845) (lf 7674692308155511570480) (lf 94561624227845) (lf 94561624227845)))) (node (node (node (lf 1253509) (lf 918836583665713157) (lf 1253509) (lf 1253509)) (node (lf 105015105904807) (lf 1026915281094344748) (lf 105015105904807) (lf 105015105904807)) (node (lf 12544308436063486623812) (lf 8456699988) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3326217) (lf 8191327223218675843084) (lf 3326217) (lf 3326217))) (node (node (lf 1220755) (lf 119855223881733) (lf 1220755) (lf 1220755)) (node (lf 93696104730989123407855638) (lf 95665565466670) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 1022439170599796748) (lf 1826911) (lf 1826911)) (node (lf 3162431) (lf 8560136008302017871892) (lf 3162431) (lf 3162431))) (node (node (lf 1564833) (lf 1026919677798285340) (lf 1564833) (lf 1564833)) (node (lf 12416589985) (lf 112156629106742) (lf 12416589985) (lf 12416589985)) (node (lf 909421) (lf 1044959919126413348) (lf 909421) (lf 909421)) (node (lf 3424633) (lf 8191201133424225517600) (lf 3424633) (lf 3424633))) (node (node (lf 3825606697) (lf 126452293746716) (lf 3825606697) (lf 3825606697)) (node (lf 1663171) (lf 981886981670387770) (lf 1663171) (lf 1663171)) (node (lf 2056419) (lf 1044959922079203408) (lf 2056419) (lf 2056419)) (node (lf 810743599364210734) (lf 7969840217733447778360) (lf 810743599364210734) (lf 810743599364210734))))) (node (node (node (node (lf 1335429) (lf 95666438111278) (lf 1044956072446328892) (lf 1335429)) (node (lf 11611234467) (lf 837764092583657516) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323533) (lf 1035940071327039564) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523817079) (lf 990873291277369356) (lf 8523817079) (lf 8523817079))) (node (node (lf 1155085) (lf 102263642062906) (lf 1155085) (lf 1155085)) (node (lf 1450129) (lf 963865983540707374) (lf 1450129) (lf 1450129)) (node (lf 118211661586583) (lf 119854821277786) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490077) (lf 7674638246268285353998) (lf 3490077) (lf 3490077))) (node (node (lf 98966248267908) (lf 126452293746693) (lf 98966248267908) (lf 98966248267908)) (node (lf 11585104751532957909034) (lf 8043618184630142189620) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 843875) (lf 1022431474555158548) (lf 843875) (lf 843875)) (node (lf 3473749) (lf 8191093041535610290198) (lf 3473749) (lf 3473749))) (node (node (lf 2617548835) (lf 102261024309276) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 119854821228598) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941613) (lf 1044959919931719728) (lf 1941613) (lf 1941613)) (node (lf 94566925828124) (lf 7010609514903689986084) (lf 94566925828124) (lf 94566925828124)))) (node (node (node (lf 565253) (lf 1035926879268028468) (lf 999920077514719312) (lf 565253)) (node (lf 90673421238059478307651596) (lf 837764096744439852) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966939847) (lf 1035940072937799756) (lf 14966939847) (lf 14966939847)) (node (lf 13872496543863466033208) (lf 8560009903114404757516) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11745239183) (lf 6443139079) (lf 11745239183) (lf 11745239183)) (node (lf 33538930286629) (lf 837765196658720814) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426865737) (lf 8322482272) (lf 66526426865737) (lf 66526426865737)) (node (lf 3440941) (lf 6789077440436839301140) (lf 3440941) (lf 3440941))) (node (node (lf 5972893717) (lf 837764092583575580) (lf 5972893717) (lf 5972893717)) (node (lf 68723570810909) (lf 963869284625989684) (lf 68723570810909) (lf 68723570810909)) (node (lf 57731273252903) (lf 124809334931478) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408225) (lf 8191327228716233981974) (lf 3408225) (lf 3408225))) (node (node (lf 99517413531813) (lf 119852807913500) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899528773) (lf 8456732726) (lf 4899528773) (lf 4899528773)) (node (lf 1941737) (lf 120958896332860) (lf 1941737) (lf 1941737)) (node (lf 8926461980) (lf 7969840207837843128358) (lf 8926461980) (lf 8926461980)))) (node (node (node (lf 204817) (lf 125351036895237) (lf 204817) (lf 204817)) (node (lf 8707709974640019669132) (lf 963864886311043116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 125351037239380) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902398014) (lf 8191183108030599725068) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11879456911) (lf 117656804884566) (lf 11879456911) (lf 11879456911)) (node (lf 9002839869819446395028) (lf 963865984212058158) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558312547588464714) (lf 1022407284762116108) (lf 1558312547588464714) (lf 1558312547588464714)) (node (lf 3178809) (lf 6936804515414115024916) (lf 3178809) (lf 3178809))) (node (node (lf 1794235) (lf 95663954444316) (lf 1794235) (lf 1794235)) (node (lf 1564847) (lf 102260219002934) (lf 1564847) (lf 1564847)) (node (lf 66527500754985) (lf 1022439171941974048) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391851) (lf 990888685782564896) (lf 3391851) (lf 3391851))) (node (node (lf 8486285992611741450374) (lf 119855223881756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 102263037788218) (lf 15638012101) (lf 15638012101)) (node (lf 811059) (lf 124809335308356) (lf 811059) (lf 811059)) (node (lf 837764097751072812) (lf 990896383437815856) (lf 837764097751072812) (lf 837764097751072812)))) (node (node (node (lf 1384593) (lf 102263641767994) (lf 1384593) (lf 1384593)) (node (lf 855780697969082510) (lf 1035922480751755308) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 1761367) (lf 981902374564741206) (lf 1761367) (lf 1761367)) (node (lf 3211535) (lf 990873291411587086) (lf 3211535) (lf 3211535))) (node (node (lf 1466515) (lf 8456503301) (lf 1466515) (lf 1466515)) (node (lf 66524279136297) (lf 1026916380605972526) (lf 66524279136297) (lf 66524279136297)) (node (lf 69825364451415) (lf 1022413881966198798) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178821) (lf 8191291198819703324692) (lf 3178821) (lf 3178821))) (node (node (lf 1237135) (lf 98964502642716) (lf 1237135) (lf 1237135)) (node (lf 855787295642878112) (lf 119852807913526) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 909411) (lf 1022421580158320678) (lf 909411) (lf 909411)) (node (lf 3219847) (lf 990896382364074016) (lf 3219847) (lf 3219847))) (node (node (lf 11879653543) (lf 783720896786710572) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 102262635233338) (lf 14698504331) (lf 14698504331)) (node (lf 1859763) (lf 1022439175700070488) (lf 1859763) (lf 1859763)) (node (lf 95666571755566) (lf 990899682509619256) (lf 95666571755566) (lf 95666571755566)))))))
set_option maxRecDepth 524288 in
private def p27984 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x47e021811e8a6f148429b45518a4615422a7c5230a9d1536291854c8a97148c2a541c5808a07120e4c0450391072e02281ca873b011c1ce439b808e0e6a1d0c04707410e7e023839e8747011c1d1432b8c9a0caa830c64320c114e629085388a77148429d50478c86411a864c5b12265199602a90c88033199400c4389877614941c48602a2b31654116822b0c06455e234846b006945562dc8542a2a7422412d515180a2015413e50478c8e19245fb423b8b4a06cc11d4c958c4e18a464a4faba08e3eac2959034a29f16f42dc8b04a29b39b477c81631efd452e1f78444a2933c140b18e788caf190c32b514786aa0d4443851458fb21f441a887dca283147c2dd862f2281450e10c913d86aa44f28a0c1cf0a8544260208045065a44fc884882f067a1f7289fc29b04c144f62de90a98c8642a289dc60f0b4219463218650a2730a6c110825a8d831d9436046538c86194a82cc21920b144de0e6828504d939160218041008a391289ac46509fe1372854c6510cbb42a432e46e989fe196a32bc6570dd1124e24986029e8b192410c8351062d391676a8f4502c63912899c041008a0a4c10e825aa2631b24377512f836635a2896c1e91b154486034912101551d363b2874ca25713ec26640b9809202e2355c5b90a8119c63b8867100d1065638b81950df61aaa228c451220f441c03451298c1e168428e82df05ba06bc196852f0ca2449e3a587790f0d449624a849b03151a4e3be86928ed31e143b485e28d171dfc3455123943a0ccc52151218cf219ba88fc6a703314476369873b0d09446e0778124a2331b8c36751179986328427f8c86a22b0d5c55e511396da442c5df46db8ef21b6a3b5c7790ed6178a36ac7850da91ca63b887288cfb1df433e51118eae1bba887c351177d19e63bf8678a21b0d4c885c3551551442619b83330fa917b603485ed0e55441e33887710e25441602882828d631dc435851039226245c044510181c2022214fc15501110a7614f829d011143fe149827e8c9f412c308857b0c9d43f610f8034a1f71bcc37e8736a1f319241a986728437085c10d81b48e4b1de439250b18dfa1bca3abc7650ead1e3e3248353216119763c786e90c8a19742ed8316a1ef1cfc28a50f5a0ee1e02879c46509f2136a878c6270b72196a3a1c4d10e8543be05283411ccd43b677c81651efd43ae1a0900ca1d3114c22150e787be0222872c6a921c717b403446e38ee21b8a373c73b0dcd4386232848aa1bf15242ba47618cd6196a2c5c7610b15420e2d8878387f21672397c6111669199e33387828cd7191c3c787930cd6199c3c0872f210542f632383e90b4e42f2865c2b3056a0fc42ce50c3818a1112396c7910e591d0e32384df09ba160486146618c8a1982339c62b0cbd1346321878f0f2619ac33387810e5e1342334c6690e85174e03486730619134626f84dd0af6174c32744cd8b52432c32d44ad899a021426844a7895a17cc25350dd8b7a191431583570cb9436e0e78fc487f70fec1fb8034a1b3191432790d7a16e435632286270b721972869c20d0ae9151e28f8546a1a3148c1dc86330aa5433e29090cd87de42fa865d0b70ca94326291852703bd1d7e3af865a8ebb19ac3ae858aa18f162c3c087910eb91cd6334873487eb1e1439743f187ea0fc401a5073a0e61cba862c7550f29430e2ec865aa183149429380348e231d9438850bf8b6e427285ec7930cce1cbc3c7866b0f02193c2e984daa177191432e50b9818a089c1b0827ea16f42a43c746c78d8e1d563bc8754a16b137c859c58b0e661d943b050b185560c5a857c21905560c7a856c6430c9d196e322865aa1571cb4854c7910f011b263b286c88ce71b942f6c7630ce50b8e02281fd0342072216cc2d90bda0b8a057c04104a202ba07dc0d1032503e607d80f90c05429e156832a8923124424b8602a14b010c0a78088a14706840e3432783fe07f412c427784ee0c9c850c1a7045d427e21f909f077610e41c28426a13f0f4c1ea8426a13b1934110859ca1370fbc2ce509983ee0c1a274c4e90b39045e07b814f022d425e325908d0162425610e85b721170fcc2ce400f83e2003c0008233036a422c143509384a64232848c0f705a6045a847d08d016216dc12c508d808202ba845c6cd0d5f1dfc357508780aa421a844c1fd00aa06840f0508783c2007c0444005802200140008069075219b4383c77d0e0d195e33587810cad421632186e90de219ac33487810e6a420e26e84df0ba615ec32b5081a102195c3c0866b0dd21d9c18b85870bc542062bc857d0bc60c5c3b587790dd941fe07a811ca0fb01f4267507b88c212cc244507982b2057401a50778f221ba283ac645055618ac18f905f0cb941ce3338792a0e30ecc01a5053818a09fa375c6450dd61bc433386690f261cd4829505b8b56416a837c64506aa16f410c866120be0c6a82bc51d0c2e169482b506d855a0b82835c4b30a2514d62908534a0d30a1411f5067a0921cf2832c3990069418e32584670a060fe427550618c2616a419e8650a0bf1e4c82ec7850dd5416e0528240a0b30a9418b5057836614c282ac6450e5a1cbc33586670f021e4c32785770cb5414e32d858109bd414632285bd042a19743afc58b0f261e143af504f8c0e169c328504d85560c72825c64708c6136a824c7910f1d) (q (ReplayFast.packedGroup 6 0x1672932c74b0f29498e0cf81b4849b09340e352618c1e436292fc047008210aa92ec62b242d496e1a092598b52195292bc151023d4956259810b08c211e2929c0e3016949463458694a49f16f4331524d8dae0b22925c10b059149263038652a48f0d04922c61122e1490e2d18530a483042c23d44c9a1c6132291fc61f0cbd132639584c8a2b34564195523d8b4e195291dc5d92473160426d52378f321e2c330865f0aee173c8565235835e0e3429d52338c660ee42a552318366185c297522f85461daa8d3c4630c3e469a916c3330eed48ae1a391c8a453184432952278c421daa912c21d04b9488e10e827ea44308742ce521f83660b1a90ec46309b914c61c88530a437070c170521987f616728bac61b22e9485e85690b70cbd477e19c91dea42b18cc301521387de46d2908c61b0a69483e2c284daa41b023c01a520b8b5242b2904c4b90c7d47ce1ad91f2a40f181c856518f8c26463a902c4b50915480e3099201a0aa1d0a8ffc61b23fb070c29b51fba18a45028fcc6330a9947de1e791068c5f147c317876aa3eb134432f51f3844e46c28f8c33f0c26194a8f7c74b0c7d47b62bc90aca3d719dc3c050e5a1ca064a8f4c6710d01479e043808309ad123e1d2848ea3cb181c8b551e38b3609728f0c2ab0631477e8428318a3bb08040f150aba156137a81dc4852075476e1839119051d47661da8034a3af0ab416e51d5838616d429d51d38c2245ac855908ea3a315ec85651cf854a0c728e6c2170635472e2308476a393088419551c7855a180a8e2c21706390af638e874b0ed611e415e863ea3870f3c0fd9107a20e113a8e0c61f0c0e46828dfc5a10c1e42b28dec221236146ee049908ca37306ec12c51b788c6469a8dac3b9088146ce8d78514a3630d14853517d86b645f28d0d05509b615ec2c091a0a34f1844327905509b61e4c8d351af8e7e1cf43339049235b42b48d5c5770cb546a682484db234f160432d471f8722168c38ac61508c211dc38f87190e9a1c542968489234b15541d2854aa3471cd426e51a18cb6467e3c9919d8cce42b28cdc5a12159466685b8650a32f1c843c5515fa2be1e2a8cac20303b9464e1fa84daa3230e94220518f867e19428c6c61122d5462e1c986fb00d1462631d91878e461dca89cc391227146163338774a30718242ab863ca1ef12cc32790f6a303181c25e864f0eea18fa8bfc27f050208940f0504b88ca12d482584890e4a1cc28bec227065545ce8b984dea2f7035c8bcc6750da60a328bbc55721e7168c8795139a272423a8bac1c305b545ce8558650a2e316a4328464f87ea199c327516f824e1a4c336516d87d21d8a3a7c52d08ee1c843a7516b8b4e42b28b4d0ab0ca5459e303915d8b4e457485590aca2cb43d418d5163897a144a8b0c49509a9457e3348512a2bb11948aac3e909b544fe2aa83a50a810a5e14c8297011144e623b871d0e6144d6305912b897a18ea894c6750da60a3a890c5a721b1446e23384eaa1e70e4429650af897218ea84fc219063d425e1c283baa12312d431d508f87d2412a840c039224141d63219128899b190c26650598c864202826c6432255193e321864e8f23010484b47858082423a3bfc057213d1df61a990748ef3147c8aa47778c9241623b8c04b22351aae28f86aa8edf16c489f476d8b6244e23b2c6452269086e01e821a8ec7191c879475b86a242ba339c6450ce51d460a790908a8b147c2a2431b8c920c6a296c51d0a59043601d810c8a83147c2a041b7807a06da0dcc03d037106d601e81b4872b00fc1ca4393807e0e4a1cbc03f072d029e01c80a6815300e405440ab807202aa093c04b024d049602581248253012c09441238096048a088c03b022102ee02480ba817b012405e41d3809a074a0eac04d03a9074602681d0822700ec08941d7809a075a087c03b021d1d26324904c8757013c1d543ad809e0eb21d4c04f07510ebe02783ae8cbf191432f45438a3e150a38dc7850e351d163c287488cef1e4433b47238f221d4238ac7910e451ace3b186b28da31d8c36846838ec61a0a385c7630e291bf63b1870a8d731dc435c46978ee21a5a346c7710d191b6637e86d88d8b1bf436246a18dfa1a82390c7450e411a7e3a2869e8b171d942c5474b8ef21dda36bc7790dad1c763bc871c8e0b1de43a546fb8df61c123acc6fb0eb51c5e37d87168e1f1bec387473b8e761d6237cc73b0df11b4e39d86d28d771cec35d46b58e761ad2380c77f0e011bd63bf86f480331df400c46f78efa1bda35bc77d0d6d178e3b785e28ecf1db42f146778ece178a034c67700d119d633a80688cdf19bc034466d8cda01a28adc3910b461854205809f04be06bc29846f38de61bf43cd8662862f192418b431f8c920c7a18cc64906310c76324831c8cab190c32a504f8c86413a331c6450cc5137e32384de89b7191c26d44dd8c8e1372270c64709c114be28e852e8a631474298513388a6452a87fc21d21fd02be07280aea14f193485350a383fa428a13bc09b04ed045e021811683bb01540ee41df80aa077a0f0c05503c1079602a81e48777015c1dd41e380aa078a0e3c045038d13ae32584ea8167010405940b1808202c20d6c52703590e2e292838a823b010c08e4119808604622a9c5230aa541fe021907e825f014c09740b5808202d208dc0430235) (ReplayFast.packedGroup 6 0x45a9bbc093012a1672964c26b017527be0fe92c892ef26844bb833313dd4dd606e908ca6e710dc2ce5371877e0e041d483930e021c229b7c6070ca14db628384ea84e709cc2ce536b8cea1b9c18353698d760752928c151023141f6040907c821f494408752db81ae4b6a9b3c03f0792438a16ac2d5022d4d962ca85210a4e097c058807f01ca072412c5363890a3512704ce010a1a38229b0c0972181097e2ca825e9a2f345c6b38da1058a34529afc0cb1a09097e12f928b04b90eae38383aaa6bb04cc9a2c0ef02454d069a08de3078e37da896d345225a35da9adc2c524c54d660a1813b1a414abe33892aea69f16542ff85210a4e17a412e825925fe4d3a9abd0e30c721b94186528b8a42149c945535582a2135a9a9c11905b94d4606d80cd1a094d3e16e81c8a69b1484292933e829b053494a534b828e03d408c4d17a696345c15f8d0ea6970b041618d68a69336e42888dbca68f1074058534583ea07bc6b15343807e00f46b65341879e0f2c6ed529781a2036467649b58d164a5a4d9c9b50aae26ca99fc4210741312e6258c4ea67b107499dc0e725254ce6011806d01614cde1699300a66b37dc2888e00864f0c9c0f05333a666367c0f58d8aa66707e40f78d78892b0f5c24a4df59bea35646af850b1aad37d69998def0a1a37d2999c5110a1e37fa998cd210a22347a997c155265b0f5c26b4d0b9a3a1214685411f829a047a995cc21183e155c60e411d81ee0472994c67d01754c06290852726014c9e6d786391bf500a601480b0a64b14ac6a95323826a0492626c04f009634e24e2c0d72251270e4e285571385312e2908523189a155c62553218be217f4255843909514c7e1f2857481830304222531d8a46149c0f0531b9ab64c666f885111bf54c5e2c484e0a62b1484293820903911d3e2d183910e9d4c4e27c846509b94c462908525073d1cee39d8674892b148c292849507751e9613382888f431e843d28088a61f105c1ed839ca61b0bbc69552ff80864bfa985cd771a520b0c6d9530999e6058c69252db8ce24b6a983c15d02b24302982c5932607014402b8448a603081c0e44deb8f2a43526a1cdeb1bfe12146a14105820a0aa416452ff81ee024486051fd8c3647f297ec4ff09f62f8a97dcbe109fa2fba86fc3d921bd17b62f684c6a5f319d43739098a5ef164413f45b58b6a14d286fc20321bd4b961c2839ea5c70fe4222449f893e128c30152db8d4e065a96cc20103c14b5e07a8147025d4b260d081c4a50303948464faf84d63eba8ffc465250146d6159822b0655466e0a6811aa257154c8ca854aa0cf16cc1cc853a9f4716dc12f49639cd23e8c11a8fdc92bb172c1bf495b897a187c8338514927324e44ad896912c613fc4ae49639272256c97b89669273257c49c895892a30fbc22991b4927324e44a8896925c6259c4b192b30aee254c315865b0f2a1d2c96b896492c725a497192c90f0e1e043a5904921e2258c4b2861f097a18ec4abc555246524e64b2896925c6259c964861f2256199c8f289570b5e24e42aa919b0f2a1d2c972519b92d24b8c89586670c3e259c96491ac927344ac333895925924acc8cd85a912c247fc49c512b8c3e4b243ba879321e2258c91989590aaa44aa96bd2c920c224e42d8861f2336258496d92d725b14bde964895d25eb18a4979c46523414bc68cc865aa5df188c25c92eda15a4bae8c2863a8e471c8c3c052e988ce1292973c3b90c661292374c6290dd1447e338911ea5cb4b5c31d52e389f625760af895ca137148c84d52e1871a14b296fc74b0c754b76858879b21754b6e14d8221068e09644a981c312a20bf44b252d9a59218fa96bc4bd12b14b5633c86cc8dab1b543ba52d3a176160c18b52d18dae1d2c3b582c908e618fa967c63908ed4b363a6873287470f7c1d152cb8e6a1e2c32a52c992b2182c4b252c78bea0b6a962c2ad20da0b6c0a78118a587070c2da82588e8b1d143ba52c1a09242ea95fc6a703254af6130825d0376088c01a52bb8672195295cc61306661942833d0670cb547f62da91fca56f2abc95ac35315394ace30890aca4430fbc9104431844a076c13d4429a55619b2088c0ef02211096218858f0851105621284150b39065606c819508991a4608683070dce1a42958c14d02314abe389844ca55b0e7c1cd85b321354aae3498122a553058c08752a78c3614ea34ec70f0d390a2633a86d305111ff6414880506a61ff2952c12300260742910c5b724414a8e1e28670a543163c2cd8258a53f0c3c1bf441f8822107c2ce529d827e03bc2428126864703fc048832302c11a363468680a53703bc08741a5834a072294cc1fd03b94a5e086800d014d4a5607b81188e731a0c39c5293812202c233fc08d017202a433c867ea523043492881248bbf023405d45d78bae177c947d0bb251b417c18b5071a2ae49b4252812d20e14a2e10281c8a513081c0e351f589f647d2873c04721cd4a1e27f91c0a50b13ec56e52838b7a2b9a940c623097213e42445013a036404c2878f72a4ff15dc85d527d8cee1dca93dc0cd01963d6a93cc0d9019e3a2293bc3cd1bed15a633a873b0ad149d67af92739fd214447f24b37966e49c65ac861918ed2cde305860d166d49be8c28652a4db455c254526b8c4e435486286aaa4d317d430084a8a12f0f4c84b5267843e))) (q (q (ReplayFast.packedGroup 6 0x16bc229942ca90b114c1f7842aa90730048df8bfaa903118c1fa8667284613848e88c3884c303bc0998260a8ff5064895527d8c4649f4848542f808e011429d541da83a50baa3dc38d28f544e62319138a86b1184a1a520588c24812a3ec1a104b551ee38e8476a8ef51dc3c354798c4a2dbaa3bc74b28354b3e8798391259d489e28f9226a8eb12d4a39d09128b7516c23b54718aaa173236cc6d90f1951be2b591fca8db4b94221546ba6ee02caa34c7810e5a508aa33d38f0a6951960528e67064239b2a31ce67046a3e82318c2ab0c2218c2a30d3cd0c0518b6308864308c218b2318c4610c61517e1e78670a8bb042c422545b8aaa41661c685348c6318c482c5445a0ee1cb42319444a8b3015402b8552a8af166c12d54538c4a514aa2ac3e90811514e15192d0a8a30314223544f980a47f4592544d807600fc23d462d8a3e18b2a25c3f9218503ae05f80eaa8931694296476788ee1c843b3544788ce180a848c60b2121511627085890635506e305941aa873182ca1c544381220582848c62321215106a019078a87f3fe408b8ef2a87b0474773543b843a488a316c62d0ed5048609084aea873147c310940ea86f15548fe5435896a11e2a19c2130b154b4630592d0a8530fa4a145431808a010412b542fa54e50bc29b52058c464812a17c3df073550b61f7842ca437186c90d508b8b5e422a917c625245d50ae05285ab047d50a68599422a84f3bcc73381631ee950960b48f74a0cb053c94a44238c364192209c41308461672a11c4632841388e0b281671c4550861f484e0a83f05940b38e16a0cb16cc29a90650a6d50760de8034870f0e1c1cd541b8c4612d431f541980ae0edc01a541781ce4eeaa0ac1db00693ffe8038ee708ea3ffaa09c46309c1488e12e93872445504602980510315503e32384630ed141960de9064989f187c3148c4ea81b16bc1f7913308824b941e9842aa6a70fbc2d7913325ca10b28c9c6e908ca13fc8c98792a5130ab49a980f720da4a2416e5353855a4b140e38083040e4d4a36ec1cf05ea09b436486dca26f173489b854ca58f179496351b9843e46e2a05c583217529564e38c21014a2952a04c5a10c1e14baa03c3b5088150161ff8034a80711b41fe84eaa8030fcc85f50ab87d242ac8df53ff8f264ff682e831ea7f716c41108258a7f3155c8a053f7843a4fd62d8859ca7e716c41fc909ca2e70fa48b953f1812202ca8ccd1992175462e17e86250c7941c62849070a2b319348ac43bf877e462a9a7c58d269d1a4609e8690a097188c825438980ae0e2296ec62b25b93e8e30d8fa2a7c701f494a53db828a4f8a9dcc3d127b5472e30891caa5fb187c9dc52fba5fa4bea9b2c58d26c9175e2bf85d6a1ef13e487b51398c2a44e29f4c2ab27d14f4e09e93d2a6b707a49ad52a982764aa233fc0c90cfd460e3109182a73b08249ce41c9841207229b6c3f926d9498e0f4926284bf163412f53ef8192177a126c205049949ee067927aa4f3036c93c47798c4e1de23b8c1330ee11aae31386aa8eb719243ad475180861d429bac0cd051a4ca699486ca92ab24e44aa52e5811e4dd21e9c3d325c94fb61ee9310a3ab186c8ea50a3808a428a9f5c0c505054b761a992dd0f1d4fa610b8353062d4f3615893cca44b058c76f4fa3838647542108fa2a1f70a4c91250cfa1621e3432948bda7d2319c632829b117a433c5ea90fb27d64fb4460862b17014fb61a7835515a2087413d53eb85562e0287dc3391381433e63285a7183643ec8678c5ea1f7168463250cba1f60c72599c4df0cc741cc33148bd98ce22f45c048c18aee15f494748bd917a2ccc63148bd8b3e230445e835706a62b445ea93eb0c9a089c2ff8c650b4e432c60d4b33970218ac2bb90bb039a2e043cb87950eae1b6c9f68b3305460bf417a53ed839a15dc63285a10b52317c52891fd0aaa15ac2a18c60a7d70d3c1a98bd524564fa652885a918c94f9e1f284d6853f082c14f42d5829e0b529f2c0e701694e761ef939c85ab0b5407c53e38c720c2a9f0c6330aa14f7e0e29211038d4f7628484a6839314cc0e453db83f6051433853d98b6217329ebc0e527754f562cd8448a7a70b0c08953d186be0a029e7c09d013616729d3c0e7274d4f361578034a533068494c53cb87de16bc2ce53c98b4e0fa420351c78c9a471a9e3c67d0d2602e40068122a78b0dd416e53c3866e267a9e0c29504fd4efe1be85cca77b038c9ddc09121194ee630392f0a76f141488d410f81de043a94dc13325351cae871872b09954ed61cd938f070e11029d9c5ad0a6d4ec604680c901514ebe123859ca71b0e049c653ad883e02c29d5c3d701114ea6027911ea74f1064058534781ce4d1a9d2d1e90171098608692ab0d11095e12b859104c14e8e03e8312a7431a6437e83a8a73f049c34ec69d0759040607f81010c054e762998574a737058c9ccc199136a1a929cbc4e309dd0e7e1ef839ea72b0f641dd45b5838a16d40e45393884202c29c8c0e301614e3e1c283d307354e361e083a8a68b1b9c34d410f8266043c9a2538b811a032405c538981fa04ba9c3c08f01ba02c23c2c0910f094e1607b9250a547013c9515383803a009404453818036008c04440f981f204624dac67913694dfe03e808109ad4df61c3839ca317013c1c0918aa6f7083c2ba537985a2) (ReplayFast.packedGroup 6 0x11845b28357156a18943c387250e96506c176848d07f2141c06283a5089104265b2809318060d5c55a8c010c1604245f791a709ee1964062854117fa147c3218295226609fc5e3821307d2169c863916a8a830ee49ea93c0821330040498b6506ae2ad4444888d052a27845fe94c316ca0d5c55a82950a0a119c3218889111a182c1f9815902ba4c1c084949d13c6194c3c487870eae15041d2838b073250322a0c60b190a16e428f8b650c4a222444685470a820bac2aa855725a22fec2118b20990b1d2c28f8b650c4a222444685e105ca522c31e91830aaa108c5fd49e18a0a119c29189e1076e278c27a84eb0b360ffc0ac941504f5278e325908b01360894a7149e18c66141423384af094a152c318c12b27cd04264cf832d068228e42d8949d2875024e0498dd10212192430590d70c4a0aac4f084ad0c62330c6438deb197918c66e582ab0c4a192430589e3067218c446090d91909278e25689cf13c637ae8628deaa1af2eac4c58bad174e435ca6349e18212278466194c3197a43543c9905d0b720aac2d7877d0eb60c64109821715f20cb4539829504f6422412c49e18556182c4f082ab0c4a182c96194378672535ca6352c38212182c4f185b921aa1e4c33390ad233b15f43be41098a461924325860b02122eac4f38cc30c4a0aac6e684ad190e118486285e30f2a0cd41fc90bb14e64fdca504dcda986140c4a841098c16221c084898b171e2eb419c94c70c463732084c8870212372e4f48c89067218c2084c2ab29de189444384ad0a46192c305919d09ea40ac6e58109096a16f49618adea33b0aaca778625110e148c3058dcb021252742bf85bd29d6118456f48878c16221c4c58bad0672531c30f8dcd8f02412483b94d4910f182c31282ab110e27864f48339298e222e3c090770631221e44394c2821342ec08487930afa4672443c2ab29de148c325908b042604242bb921709ee2542084d0bb25ba1e4c19983390cce25d44a4946f13c1024e4cf8b651ba2182ca1b8dd1290612b44cf8be3096a40ac27a83f3080237342308b650c4a222c443864b0c16300ca2285af0b3a1e1c3c0871d0e964124229847908ee506c84890bb204a04241c683cb05fe16f4883842b156a031c0498790a9072d944cf8dd10c16520ca1bcbfd1802300c86a90d90f2e1e4c2d385a10b521d5c3338bc717f628e48f88521293a2c84a1b8ab4a907267c60194450f02412433984f720c6254427a54459802491c8f89483147251bc59041498502080c8bf412f829204ba98bc0cd2251431630594ec9b9712b43058a5d1b964312961c3f927ed431653a8a5d08c253aa823c21d25853746823860b09de373c6e890c508c65114312876b0dda1cc498b8c0129d6300a98bd317063d43166e884ef19422fbc4eb8b9929de0ce4532900d06960dc45a182fd1ff937462778dd11ba6182c2ed94f3288a0aac60091a7180652948628bc728d245aa862c4f7218a4d4aa22cbab131651145b254f397de0aac5cc54ada1f252b43ca857f0ed553c666184f709fe25446434dcb896a372aa77c217066e491487a8316a8a3435485d8ba70b7a48cc1dc8aa30b8a5142a1bd437228153b623084b51b961daa8bbc60b22ed488e84a92228d8f1b1c13754eb8c861da43b587930f0e49faa74c74b0c5a0b94a0d54e78b7a41ce3b290730dd153969e78160a95b191c32d8795295a1e4aa3ac4f7281b114ca06527d8c16118493e547388c251d29c8c09127211b1633b87190ee651ca350c45328da0f4c21341b1872240ca0b8c0a50d421b140b8905b285606c496d528f86aa16f410c928ea9c7056401a54e18e161b9237fc76b0e62136a1cad13309e9006600c86ff0729537e14a8280a9bb16b429a54db8b62096aa6cc7870e3a11e293fd27f2159130630584c1060a18faa02d403280a13aaa6bc781209241dc96954d5a176160c18d54d38aae1de2a68c5b104b9533e2ab92308a8f16e42a3543f86e250faa52d4a51805533619b82170b5244f2a22c339288947461fa866723a2504a8b2d1650ca54cbe254932f095d532e15294c984320c7297cc1f725f1531e19c86528913188c25a84610e4a1d2c24491a52121491619b9244a19f0ccc86754c58f0e46faa3bc5e90a42428c16d47218f0e1c743c4874d0c162e3ca3b8ba508c24b3a361c7210d8551de3058bab171e51dc8b54fff808e010c7ff541da85e5072166c2cd0c05530e27a9062a98314142338181095152fe9a584aaa97b011402182e0a9770bec1c8860b0e0a1c7429890f3035e18e416c810308f952e61dc94b78c6644aaa5ad4530f0d50ce388874d0a3a168ca19915aa96715ac91954b1818a0a02a22c653288a1e02a57c21d0b62488e1499222a95b1dac1fa920ea18b13dc1f7845312a248842208bfd156a0e9486a85b9039e4312a55c4530b99178e32285e2a95319f405e54a7818a44caa52d2fb234d528e2de90baa94316f457c546d88a651b4a16549fa5821e024f0c9e7237e2782a4ec64b2129526e062818aa18b43142a354998dda52622f1c5d70bc61dac85894998f2a4b4aa4bd0d528721e4a2ebc5870bad5256839921ca927503c3c950cfa19e1dda8d3cbef1802469c601549187ba135aa47c5af008e0104a42548d969e48bc5d5548b964248bc5b25489a5a21e1a9a9c45326a5521e2b585cca85b)) (q (ReplayFast.packedGroup 6 0x32ba589c3f920c62c4c32c4b778b5e114c1b985cc96970d7c4f045d78576189430584bd065a0d4c15594990e9618ec2aa85e308c2118c2eb8b9916962d1c59f829516ee4f6422994c2973318945794b77862a0d32250c60b055612825a5c62505564a3c2eb8a949627085c5304af385560d4c460865115e62f8a127c07f2745090e121824f0b3915b6a05831e876315b431983b10a95221e535890313b91d9e28e83910ecd15469e69174854f16cc1f882a700690bc61788780894b15441d2848c876f119c325863310b20edc2524399a7e243ba153c399084d006600c8363054d1c863059472854f0aec5d58019069e182c5d6861f054e2e6423191c109ee13fc5c7945123a21e4a153c2bb175a187c00c836b17560d3c153835b154616f485d87930cce262c92391f1237e289c5898b4b17490a9e15d8bad0c3e2eac00c834f0c162d944438b8f08c212d46518b770b4e45ac39082a721b21e1c2d682a5174e1c74589856b08ee186c82c4ca396ca192c5d5834f1316435c19c94c70a461e04845907704260c6a443c2bb16ca0aec5d58019069e182c44390d6991316b430d941c97c723048cc4af38f02160c83b878e8d430fbc35042bb80320d7415d49b18c162bca15dc2bb00320d3c3058c0313d2330c19c91e121621e34a6348598a462f8a260c1c323aa108412b42bb80320d7400c82bb18020d7c42c42bb8982189400c834f0c1626c43c0904920ee32141af8ab50576257a4d8d16b0ca626c419c8bc69697070c9fd4af58a46422a42dc7930cce46fa42cc90115f10b9646082e489830fb400c44a185fa042c19882c887db06241f5c18522650b968cc858305510aee155833925a50aa632b8316854f53ac2bc857f293e42b20b8c6d7058d024e30d86c480330b945d5864305ca216442d80930c162eb430f8cbb1732118c8db84f709fe2e3c2508b13131613bc19f810b23e21e243c3878d0e9a1c743a5847908f6130425884bf05762e9c28f85b9244e0a8415382a92456289c2d494cf0aa62a8c10a858b02e20fb41f580188aa70a5485c42bb8e9648cc31983b90382154c2aa84a7253218f49a58ed71a460aec3b544a197322eb432191f3237a0d148538aa3144e084c2de85a9131613bc1a08dbf28524d4c5bb43298c1650d2178c72d28250b9665184630c8e136431280930c160ca466184a109de27a46e891bd068a29d48da8341248e40346df87870ed60b941788ff91f820c3c0ee45418a3a47ac8df44a18652024c8f98dd08653328c2a08af506521282579c2fd05460cfc92544a18c16191c23184d909da1284312809329021e4c6428a8f12720bf419f810b287e50f2250c62515f20d5c6428dcf291a1e52194c6251946150457a8af30942148426c84ef01262d2c326832927952d2e8db84f724564d4a579c4d909de118c32386250126182c6448af306ae32146e787950f2648bc3338b4a89432bd42a08ca308c6191c312860b169e2be417e82a306ae3214a4b8795197a1b6c3a5876b0ad653c417a941b1baa0734643854d09424f82644cb4f15f232e41518c850a3a524a57ac2952172024a2a0cca30c8e136431280930c1647cc8de8345055a429c10985910b3608b427781571912186ca5e92c52532411c2a094810f2632145628a0515ea0fa4a1185ab0a3e16e48595047a6a651b428480570efe15ac2114c8989b213bc35094810f2632145629469191137ae1d9838a9b97042c6cb918e9947024c3058cbb1942328c27789d71bd6372c5a14deba3e646f41a28ae714ca0d5c87545418b5a15ac2a04dd18c16330c4f48b511b970bf415191f102160cfc6cbd24d0f0d32ee0af8092969746fc5a54af392722be45798a8f1912147417e833f2969322657c91bf15e532161ab94a297f718cca3f46c5896a182c3624bef8522411a1dbc2af076e41e25f1c46724291036225840c8baf0bf41a982ab0c3e1924a4c85d728a5278e188811892070cd49f4490184321df62de877c91ff0a44a1d465986a60aac27584f727fe197a2a0d4670a9d070628480c50a81042603f80bf22fd024e04981c10211122e3c387810ed61cb490742ff8c4a12d4a0d82ed091507060e0860b05fe2eac5cc8bad08c60d548e08aa309ee23fc3c0872d2826508c1f38b7708a6430a17fc1c10c1618941a98cc319460bfc23182ab0c9216163c387810ed61cb42c294128483161c3a441c18cb2182c1208bab175a0d5455188ff07f2141ca2580c508922e3c3c3874b2122155414a845316ee43fc13f92f705021c849c782250a7227bc0e093de91ff531c4c542418cb212b41a98cc319120d4c1a88afb052a182c12082ffa98e27a2120c4b508c20d4c48188ff06a20aac31286490c161e243c386c10e4a1d2c3b5941b212214742c385791b2e0bb418082ff05fa155465d848d16a247f42d683c50c3629d48bc8537066e034c0d782408cb319645d583531985196632c8bad0a0a530c1aa8aa31113114ca25465986a60d4457d8901120a196414a864b0c1627a49838339298e1e0483b87490426085c845827f04f629d49c3908929b5196614a89e082132d943128c010126182c6018357156a0424a528be30cb245ac5e3888917fa53a42dc87950cb613dca5348898c1630046018093021252945f1865922d62f1c3258b6506ae2ad429190951472491c4cf4659896a) (ReplayFast.packedGroup 6 0x15542ab8cd10c66152c8fc908b034e5062424c10510921e6c49b49f58b0a182c082862505560aec25e89f514ae27f43cd897e94fb15ac29c4a578a0a1f3c4fe815d02b2295c27a94031911295e2d687cf0c3650bc290864b0c160fcc21193b70aaa44d42ce877504264174333831d24160cb40e1894e93eb0aec2c281050c4a1f3c3e589fd13e246fc3c387810e9641dc89a875b0aae25a44fb829516951d162ab91770e8a44d2481c55712051b66305810519a22d54a6386d913611b5606284488cb343d43c14585820a16144ef860b0c4a0aec25e84a1169232dc19c94c70f0e1e043c5874b20ee19a489a863f0f06155417d8af1052a196428a851909ee112c2e6858f2185196619c878315e20d7c0c6837f069629b42f1c2170e911286305862505fa128436a863e8b0b182c08286250556192423186590a8216144f885ad057627d430d85e30a3e52cc4fb46598cb20aea4fac4bd0c1618944bf82fd0c7e1dd4a0794390a3a27dca5989f092cf0d4454b458588c619242c294c692a315543a591348d8f073c36393f89207461489a4723a37e1c8c9fc4889a30e44d22f1c4bd08c6182ca0785e28f37189417e833324de18fa32cc1050cb2147428f8ccb2966334232cc6250c16118c25e810505561924a0786770eea1e6c89a8cd10aae332c2d68658910f18fc17e8b5a8f3718943b9895722691e0e1558f448cb3118c30581050c4a0aac324940f0cee1dd438c863b0c7e11dc2aa82fd071a48445ad45e38cee1dd438c85d7a8b644d22a8c0ef25210c7e10c831685eb18cc2f141b78aaa112c9ec410586a618945d3856d020a06dc87c90d520ce13ec27e8caf038232020dbcba70ada04143c981b720ba221c6e78902820b06dc2b68ba706a6189417a8105217643e464290b3229e13dc27e896714122c0457185d712a22b2217ac1b70ada2e9c1a9810521f2435427b84fd05ea14a44fa831f0bae503461e81c118590c7e53e81c114c10bd608290f909ee22242b681b706a6041486a8625174e43e427e82f513ea13d48318b13185a323c2f585ad16650bd653c8a7d29662982082c64b036e15b45d386250f2a1e4c3a5905d0aa2041418f8213042e240c89a855715ea29f2082c2ab0f2a1544312860906a61b6c3c9905d0e9606dc2b68ba7020a0c7c2be821714960bd450d8a5712050bd6304862505fa462c17a863f230615540e684b914fa47e453045518aa20c7e3c9905d06a60aac18f45518c9606dc2b68213042e29e429085ad0f0506de155862506a62e9c2b681b7197615420dbccbb0ada2e9c1a986250c9606dc85d90f9190a453c27e83f90a462b8c2d8879a836f32ec2b68ba70c4a1e543a581b7226a240456c41b7836e19643c9905d197615b42ab864b06a60aac480831f160a084c57a46598f2a1d2c3cb8cbb0ada2e9c31282ab0c9213d40db851d0c121dac22f90c70cb244d456c8dbf184506de65d81b70ada43121dbc505076d431e2aa82ab0b620a6c3c9905d020a0d4c9ec845925260c7c109825ca18b240458045519202154457741b7997642cc3ca874b0f2e1d5c2b68ba70c4a06dc86291fd0aaa44d456c91410ad631c2862c56d12022a52859c56d174e0d4c31290bb21f232148a784fd0ad648cc57141b78c1a0bf42b68ba706a6189415587950db61d2c17a918b03de06dc4808966a12b192c3c146598b121962833d0f9190a13ec57750598ad614d420b85cc8adb0aac1a986250c0e15b42bb919c8adb15b48564dd1853616dc10e8259037e3742823c5b106be23fa6e8c5b7053609648a8949d1ba20da49a74fa38b9a109c2aa92e09daf46bc2894d238eea1dcc333904924fd295e3a58d229393116c044490394ae240c4e44dd58aaa4f626e8c21d0b62192c65192230a4642226dfc51d0b4636fa2b6c781209241dc2b64ba780322e9a32cc3e70cb12e9e63289c106722e9a6e7c6250c1632f26dfc6490b7a08642c54d23897a52ec31f4be38a124b9a17bc60d231506de3c9905d12061e543a586db0dae0d4c31282ab05fa18341988be305920bd417b928f036e0b1a599c21712060cd42d580a525ba1bbc2c087110d82102c91a905a8f37499ca5c45d78b46085c4818335014a2ccc96e86ef21621604388879b0812142c87c455189f61bac2eb41c39f46070c260822320ce0de42a84cbd8556192427d8463295932e67bf81671cd92f8e1a9862505560bf430683310c7e1d2ca4c4b338c12189410b8903066a029496e86ef0dda160438886c10e96102c82d852b0c75175e18f85830b122cca297c6090b4614ba0dbc4b9036e1a6c3b8410599720cb41a982ab0c4a2f8ca4c874b0db61b5c5d3928f0bae295c1a58cbb12ce2a5417e860d23160b2408282c705ee0bd431f81ef026612e40db869b024932ee062835f21fd06de0cf81b699730cb45f18ba70c4a0aac947821727d24b7485885b90f3643e427e84fb1972320457781c1195d32e62eb8be3065a2e9c10b92dd0b724fa4858879b21f213f465c49f593ea07044e94cb998e237346284ca3843a0a4c13d4be38bae0cb46328ba78c4a181c5794b9989f645520e9c0c504f906de35d86b503a6460c0db41c186be07022f1c3b9095d175e15d86250c1612f41968353055652643a5863b0aaa178c230846308be2e642eb834b16ee13d45898a6b1902085c91992dd0b72)))) (q (q (ReplayFast.packedGroup 6 0x18544c6488f8b76188404981cf17ce223c4498b0106ae4374691855f0aba43643cb863f0afa16a43648c0e91d315b43b2861b0c0a3014604861f0b7a057c65288e911d62e6c1ab90dd039e1e5c3ca87930d921d5c3a586672282157c2ae8019097a4acc905863f0afa303e180826f262e09b2606c03b007e11f2604cc050c36057c6554c058c363014662876509b20d142b6826306ba46f48da89f114f607941a08bb5039e13bc7e04c058eca187c6df801893d73314602861f0b7a0d5485d87930cce18544f54bf381262e6a5f2c5150a26050406c936a95fb47cc5f84961a8d246322b6c0190c3615b457e8b030c361d945528093156e18846df815f15d1243e55b861512c115b62b6890e960318848c487788adb18143b284bd0c42186c2b685b9072a196c8d785130f2a1e4c225874b0cce44d485685550b3e256e14a85cc8adb47cc5f3439589ee1d9430d8dbf09fa47cc1ca856d12b50e565f8839517c9256e5cd8b91072b418c0628394921f186c5d78093121747cc44a47658c36332c30d8765160216f4663861f18d6006425e890b121e0adc302895b17e6196c3ca87930f321d2c1fa8669226a18fc28981fb028203641e790e30dca0c1c0498c0902be4874654495b92b62fce27d8ca902be2fca5fed2f70b991d9630d8cc718d62ecc04991f31811198e27f86630ec92fce5d9809318112f9e5da809318151cee5fb8bdd181244e45e645678e76159a5ccd08f259a1e6a5b4c611097a187c8d94b2587ae0eea55cc29b29a128f68bc81f703f218f244dd0bd246e197c39a85d9173122661fc86d4912b2ff40e18be7112a12e46064895981e2ff460881c317ce18a427e8899112a226c28985150896036455c87730f0246fc6068607241618ec31f8653147a15541e781fb0282513c19f90e495732ff460881c317ce18a427e872d2092196c2c085bd0ec62ae439b8bf2913736ec8d748978c5246820e1c8971136373c5f9930707f2418c5ec8b690a12303c27a8c1103862ae4861841b9922106c4d1c2252129070e4d18897113643743c98667237e491c8f88c05147a070c5924dcf97b22ff46088b690c56303c6dfc4fb236d36ee3038c0c805700ac01781609923031428483f920f20ecc2244c8f818a110a642c5e50bce153484d827183fe069c13881dc987b1a5c35c92a484a309449eb4bfb8c060404272816081bf0f74023805101be0a7a5f7c499088d2e9e1f78453084d2d2e06c9106823701f408d4171a0c20cf40d981710f0d2cce113859c85cf1d2c30386430c4a155c8c1863b2892150c23882e7244d2c4ea049127237d2c162d283ef08a650b47d1809f20d12bd61f4858a94af17fca3b46158c22531a298c6150a6127d60b1942493c3192c845495183f64f6a481c4fb25e9238e2d69486910f0d2c5f748598c9621623cdc6152485151e31385468f2316bca4247678c2a43ca39bc50728951bbe2d292308853013421442bd8c1a0af2362c5550aae152c66846578cae4782361d1491f1918be9729097290915e639887370ed642c42c3831c8577114c2204241865e2a120e1c61b02130d2c0e140938212182c082809308be11842c288e111c6275412094c706721e0483b82bb094313d49b642bb8c964c1c3a482132115090604984610575024e30581050c4a0aac32480930eb609042a0879b09421e1c3c0871d0e961dac83b84770c76161c1c685550af216b429a861b0dde25fa2bcc6ef13e112868b594c7137509063ad80930c16041431282ab0c920aec4fe8c45048212843b385870a3e2d6c6658cd10c3616b42b591fd0a6e14d454281af071a0cd482d86c308ed0aee084810519390906082860b0c4a192425a82ab012631143b38ccb0b5a1da436287750c36221a049c60b020a189415586490b5e1d6c31780930f360904305854112fe27c430d86c50a3e15e44fb92b30ad61e1ca3d8534812718bc3ad85af0212041431282ab13fa12845ad82bb095a024c28e851f1bf2332c668861b0ad641648fe8373150a0cd46dd40938b5e182c324876b0cee49f439887190aaa11dc1c68791196e192c1f984530856212466885570126332a424c5230b9a4ddc14d92808f2313e490e462f8eb616bc084860b020a1894155864913aa12845a084ad193a1504a63833919221e1c30d876b0c5e37e46dd8c9706e641623adc4bd00311c861fa87628483531c19c87870f021dac83b82408ddf0ce418e46d98e3a1d2c390458588c611846414319920646fa084c9f50b0a182c082862505560aec25e84a1063221245ad88450672531c3c387810e9641dc89a8783152e0a541af89e102124c1c0ae86d90f220c742ab8213042e2d4c13d8a1d0b5a454a18cc58529860aec4fa85850c16041431282ab0b5e1bbc19c94c70f0e1e043a59077226a1e0c2aa875b063205740ac861b063a50bc10b87f508450c6618e8319042e0d3c53d87f50fe6282c2ab829513c229fa3adc34b053650c4325875b063a20ac109930721151bbe15d89f50b0a041431282ab126a24dc3778a85042e0cd452b8ccb02ba056418e842312a21bb252bc1050b0a18941558937126a192c0ae8159260e0c74376874b14ae44d2377c58505360d2c377475b86963742377c5af2372041449b893507e6192c9db84c102ba05649838ccb27ee2c343ad86ef0eae4fe45fd8cd094af) (q (ReplayFast.packedGroup 6 0x179427084f709f613f42b6889f113a2fd45f4858b094212bc4f0940d01360564364c3b321f915b61ca840b09c213f427d84f705f209bc8df8781209217ac0af8c7f0c6232b486a8b9f11a61bd2270c4e10d920be4205826f237e1e04824856d15ae43745c346c9a3e60be4205826f237e1e04824872d02be487448044e189c20e542f582f908162f6c5b5862b1b7e27ac5fa4411881617ac284863111264354656440d85f20e54205826f081a44ec3c0872d0822243c4d286050bd6271c36489db13d70314250850722651b263648990921f057c4ed856789f61d0a270c4e117b514c6284863088230be4137840b081a44ec3c090490acd103617c840d138e1044270839504de168420592b30f0241242f5853121ba2592298caa70b7a0d5433090d509ee13f45db86311725138617c826f0b42102c95987812092243c55d4411881a269417c833704de16844e392b30f121c443a6832d0bd2179c14a894b0b624fdc10e83e7254209748ad81af136e50242088dd4881b271c17c840b04de16849598781209247cc2708938881714c43c0907708162a0c17c85e90bce103491090cd161630544fd83390f062ef2206c5310f121c443a6840b15060be463b826f0b42310c1c8879b0ece06bc2aa829b06961032298c2f918ee09bc23ec5a12565102e17c8c7704de1684959878120ee1cb417c8bbd081632d40af8c15066e178a205c40b188608c463b861b28ea4872205cc7704de0e44200839505f21814205918d196a1e1c38e85312986326a1caccc105f218141ca8a71175218ac23e91f317fe249e19b8af288fb11f44934399a362084c85a4395872a17a42f393cb07320be41108bff12570ce44f2439985f209bc2d0839506960a6c2d78605073209741098221043a2ffc89e8af687330be41ca8c6306960e642f485e7048e4f2a48bcfdb1d5e099c7e04399853616bc12c93fb043a2ffc4f2865d15ed0e5613782f90b4218146318c370722245c1cc829b12560e5432885550f121d34388879b035e10363b7809f081a4f62495c47d05f2279419c8bff23e6249e57b90dd17510e6648b8a71186e0be44f284f50731245e631826f186e0be42d086050bd6245ca3484a1193d245e196865092272a9c1a98aba88fb1e4c333847d05f1243e86e8b6a92032e7c37ad0dd15d9159e4b284e1a1ba2642205d1bf0f0e1c743c4871108c60e448e993c90a1611da203c22727950fae1f584a085f3334c2708b0905f20d5c5dd42f98dea32cc1378c7505f2138458485bd0ace304c2f489010a3a191420584070c3650342708b090b7a1bd465985091932198e31486628817433420549018b46169462090cd15011bd62b3815f182514c62308530880f09bc6208c7505f224ac49386050bd632fc2508cb309f6101a2b3c5671775162e283817f226612822b3c4e112022c22298c4b308ed13868f98c1309c22eec15582f927fe43546668673197e13ec27e8cb31b9a3262270d1f30dea304a205d4291881101e1f484630b460e44322851d1732423c89c87330e621d34388858b0e3a1d9c20584070b7211ec0fa83cf01aa04fc2b342f985f22a0410b890f18250be61a585b118ea0be465984630b12160c109864504de17a42f384e10e6650cc9e58c4085f30be460985311502243e10a91f3161114c617c8c130bd24fca17cc5830afa31d413785e90bce086410b8b09150252749fb829318822eec315835305f24a840d7853125821d1a17cc21706962a02090c2f9074a048232bc33906a6195a475c85b2175234e44991f317e9224e1a98b9e8ecb0d4c5d44759a1ba2e4a37ac35317751b263158cbc8adb47cc5ed45658696095a23ed1bf04dd0e563b391270ca10d0e1da912a84df186c1378bb104de186c1a18c0705561d943028cc90c560d4ca1b89ec868709bc30d834302be329a1a1c26f0c3647cc57f8c690eca18148e8879321ba3322137c76504de186c6368b8306862b4c86e87930cce04145eb86050bd245ac60e90cd2416294a1a1c26f0c362e0c137861b18da04148f98bd684df09bc449861f0eca00646df861b0c0a17a41a1918d24160e545748ac7140e500448743958eca224c00c8343256615dc2cf861f072a187c25e86050cb646bc289879508961d2c89a855512b50d0e13788930c3e1d9400c8dbf0c360d0c4758ae886870d0c23e451983f612f428983cf17c911f6137861b154a024c0af8ab686871814449861f0eca006425e87870e9618fc89a81fb0e3a30343c586690ada186c29e85e5072a2da42898489028203641e785650eb201a46e688d284df1d9444980190b7a187c48990bb0f26199c959859f0afa48a4302920b0f3219a43ca871d0f2e1b2425e8d230c7e44d40fd85550ada0adc2f2826f012644dc2a6844b039a1464136814101ae476a137c605181a07ec2aa82b70bca44dc2a6844b039a1464136826f0282035c14780490d9a44a437a83cb0686059423e491391260d541ab80191126187c3b28dbf0c362d9c0af8b9a91d72fcc57e48e9885613d2318d23317c618c417a48938c362f9c1ae861b17ce15b430d8917122617948f98345236246d4116912b02ae4762447c3a50e4a123232ec5bd04320d5419c865d0c2915b62b687650c3623a44f588e90ada1d9430d8605003212f44478be70eca16ec310861b16ce0d5485d87930cce) (ReplayFast.packedGroup 6 0x41402c865d1311070e17c82e70362041402c800b09ee09bc0e180c522660bc425a84ff16ea0d0e1c8918d232e472a178c00b05f206c40828059003213ec5c641c383860be402c84070015070e17c82e703620164005826f03860d542128adc8387070c56e865d1399070e0e191bf0b020bc2173c00b05ce0be4212805885cf0be446981b183620b9c2628bf723e62bba173c05900160be421282e7001617ac1a188950a624bea1a1c26f298a09bc17c81b10b4218143aa874b29a6460c2b382eb21b10b9e8f981b1098a016417c826f0bca203c409834506ba46d48de89550ace055c0ad80351406491c3c487870e9a1d5c173834315d50b9e2dc82e6898b0be402c800b084b13ec00c441b802e0c1a205d1272319070e30f88ea8363070c02c800b05f209bc2f5801925f613ec5fb85310361070e02c800b05f2070c203c4fd00310fae82490dc83870d141ae91b503850c062d48357068246620e1c05900160be413780190eb613bc27d81c30e762e3425683572055070e13181e503622e84657835721b506c630f85a125661e0418c904921ba2e7202cc00b05f209bc2f581b109f613f402c8c5b188e14c462b8b7f020a2f4c8f98723159d016600581b109fa070c02c815f0bd617a443f8aaf10fa0c045e84059838601640af8bdc8387002c0d884fd05f204140e18b7d0bd617a454e885310a20c06250873708364db20e1c2f9020a09bc5c4861f0b7a216c1aa90ba83632e040d881c3060209ba0d8c1b115a1016617c861f04de16f442d90dd21760d5402c430190b643720e1c1b105f22e240828bdd0386057c62d41c385f22e240828bdd068a2b641ab85bd1196232400584f704de179427f8c5106ba46c48da815702b6084ca3f803518e20ecc36380b727a906c617c91f300b72f540828b8080170be430f83eb04de46fc3c090490cb616040d881c3001618142d0921706ae041402d90f120aa17ac180840723e61d0c5674407912a2f4c298876317a10c062f5815f13d62aba005c3eb04de002c8df42ff89de2c1202dc5e90bce2b442038bd480170be430f83eb0f02412432d85bd0b06197c3c586690f0e1d2c3c486c10e9a070c0d8840104de0adc30285eb00b611fc0058ad113d60bfa005c00b2411016e87881c30bd62e142988b7c80b3057c5af400b802e002c033805900b613145f240178ac607cca04400b8b420c1c36f86e10dca1b9c37b86af0e021c2c1ac83010c76502429684c3007a0e4c00580170cea06d419b840b0a2e035c068823e8817036c06a823e8603158431c85130a2a036422741c385f20fac13785a10362100430f82b70c0a070c00c875b25662da43c391af0a261d2c06c863f0c7605042b08563060e538422741c383860be408283eb0c3e46dc13785a10362100430280190eb64acc5b48787242e46bc289871d0e4a1d2c06c8c0d226a18fc2b0856306020bb49029107119e057c44141c385f204141f5861f236e1814137856d0b4206c420080190eb64acc5b48787242e46bc289871d0e960d5c06c8c0d226a18fc2b085630602441c205815f1b9a070a205c8ed038220421f5c3eb05f21d140d883eb05f2186c2f485e727961c5420543eb83620be430d85e90bce10941f593cb0e2a24065fb88d3820a2e8238ac5af04421b2627786a087d706c41f5854d87e605740ac85050b5e186c2f585e90bce17942c5845327964b8ca0684af24be014436443eb85f217ac3ad815f095a153428389eb07d640b455e835716d9153625682f90eb60be408285eb0a0e27ac1f5910b205914662d785e90bca15344f082710b99109623184d90362100417c861f04de18142f385af00321d6c27783990e321cf43b9944d08f211dc8b1851508a644d41c6838f01b204ec21285550aae158c424891b220d0e6639691a883630be430f826f0bd606c428c8399237e1e0482490f10cb616f438a91f30a622f640828b848e2b14c456a43998c8a14746118b890b4604145ee835d23e6057c56c8c5b0b7a0fa41cc451983620be428c87150e8b057c205471585f2319462884b91846187c30285e518b645b41f4873123261c943a585b923fe18ec8d28c708a3306c417c861f04de18142d0889f237e485c3c38781069e1d2c824865b0b7a0bfc28c8acd23e62f440828b7c8a33187c8d7890309722b3c289863b052a0314225855517f90bfe62a92f3189106c617c861f04de186c15b86050bd617943ad87150b4211f42b68787242e46bc38e874b181a18fc3a284ad0942187c00c847d0f0e1d2c89a85550e4a36fc3ad84ed05fe12242a58c2707a606c217fc61f226a36fc63e88ed08c20bfc28c474585f2187c00c826f0e2a11f43c090490cb616f42b68dbf0e76227c5ce8aeb21f2242a39dc5eb0a611c5617c80190eb6187c13785eb0bca227c39d85a3072244e43a28caf0e2a14c4640473b913e0be43ad861b1866234c37a873a91a747cc5648b79292a437244fc5eb0941224e1f491928deb04145bc456d90b643c22b3cb6323e62a82270c3b30881104619a8a2e881b04144c9440b97ba0e560828b8885f30be41ca840b04de46fc3c0872d09c2159c824840d0ada13f42088c7e8adb0be4137840b072a13848df87810e5a159c82490f9173d103630284e105f209bc2d0840d0816195c19c91430bd627ac55344e188160e5430d85eb0bd2))) (q (q (ReplayFast.packedGroup 6 0x115622a8cbe8c830f541dd43ff8016192c2c983ff28c114663c086548a2f148c290857488ab279422a85a914e2145c28c8bff1982197463144558a322ffc495845487d70fac3c04615a31a449c3cd4455998214645ff8765198214645ff84550b062ea43c790b10f1a195222accc10c2a1e0482484552175186e854861b0baa4a3230dd0bb0b9e42a230ac9e50a324aec5ff45e78c564b4a2d1c3370b52085c378878b0ca2175418e456d8b46183c328426d86a21e0c0e7913104d91596005929903ba080416d45318412071a296d377015d14662988cc10aca279427b84d90a3229c465f834109de4d4c4f2852d0a3229c461b93f128c9159e0d98d6a8acb14b42b2879307ea487463145658ce62ea22a6d0490e5a119427f92390dd115061fe838a8a63057c64f452d8a5a2ea2297c46509fe225a296ccc106ae154c57b4519997e27945d48cc109e62d3419f86130ca61e0482490dd0a2f32ec57b434986920ab490d906522e913ce1ae91bc898b024401a44a58b42498222ac62b175110963259446881717842ec83550de6427a17fc2ff0ca110263ad8cc10966326a1c9c09703150e3e005804500860b7a1c1c45501810b5600582db05aa0b8217fd0f506390be6287902485770fbc15d426f8c4a155c44493f8847b2e540498bea801307c414386cf0d6219c400481b484370e3c2b0852c820f0ce4154409f8bc2137200bd0f52275002e11e800b171609bc005823d18f21684083860505f2027c4e5840922761e243a6852d28121e0483b87870e96190c28e82b70c4a18f431d801707920bfc56d91f317be0aac3b5838307261c0c35a821b0e910bfe137800b047a31e4083809f184a272c204913b0f121d34a0481af0f0241dc2f4878317be0d142528a5902be0854137800b047a31e4083809f184a272c204913b0f121b043a685af0c0a0bfa204c32d06720d045ef8a5905364fec203c1af1625027e005823d18f2041c17c86050bd6319c8b587870e960e8c629853118e61884005823d0c0a0be40838c6718f245ac3c3874b0746314c04f826f0802530c62e863b0a1642aa1d1c623215d027e17c826f0c0a002c11e8c7922d61e2438884010b4217ac04f9455081231741f384f520c613ac27b8424813f041c200809f09ea0e8c2e385cb20810e8e7f285c51fdd027e04f82f9020e09bc302800b047a31e48b587890e9a14bc0d78285046a159452c4343846a0a1a194c5b121f50c66310831885e3068c117423d84de041c11e85a105f24acc3c4874d281206bc302875b0f0e1d2c32082fb0e3a18ec2ec847902060b6431290910ece002c30d834506962dec2038509281908f617c875b020e002c137861b0c0a08f465b84630e9e31142d78bbf0126305c1ae91bd0d9108f60058bbf00160be4049815f182d06c62058766820f09bc08382f900160bc411e8329036246fc3c0872d12c20fa42aa923318a61d8c63343298aae30fc4b08c72847b041c13782f105f2155c005823d187e32c4639875b0686530c64b423d801608f462e8107113d08f608381b105f209bc1c8875b0c3617942aa854b07a613d481992330959041e17c8329074609bc17885570aaa002c11e8c5d1962024c5fc91f315e2041c9198c82894b0a6c95090be847b09bc17882f90aae155400585e5047a31cc633854b074a46fc3c3872523fe48cc629423d85f209bc17885a10aae155400586050eb6118c95987890f0e1b0438e8477071a14ac2d785e90bce114c9e587910b9a084c04f8245050a321411e8a7e865309bc17c855700162ee430d85e50aaa152c1e985e706510e8e17c826f0016155c1d18c7302be22540498bb8884b319c62984b922be46fa203cbed01262e5a178c2f9001631e400c861b0bca09bc36283d30aaa155c66882f1080e32da20dcc1701262efa203c5eb0bce0ca425042f18bca002c63c82f904de179c9198c9d09f20bc40d883298b5e114c424879085e312d4311871e820f098c17c826f05e246fc3c3874b2122506c2aa832905f209bc15b85e5080e041a194c2f904de46fc3c3874b2122155400589a9068a190c23082f90c4612d413782b70c0a17948df85410f0e1c74392874b06524244a0d810301e2158c17d82d90d220ba494c84a4820f118431184b5237e1e243c3874d0e3a1c943a583292122506c09e81070aaa106c36f854b0d260e94091848c880f190c23082f90c4612d413786050bca46fc2a0854b0f0e0ba444742f184de002c17c85e501260bc45d184070eea199c30a8994880f0be484883a38aaa1092178d1bf0f0e122427c80188363002c61282f903622f3c0498b7a836306c40058c4483630d7400581b1237a29340af89bb09e60d041a2900c8363002c612815f069e002c13788b9186a22dc8df87810e5a055c0ad941307ce0bc401a822b236101661dc82f502fe1122005c3a305f204140d885eb00b2002c00c84a113d613f42a68b95153e19744c343a3880e17ac0d8826f074646fc3c3874b02be016417c861f226a0c642508555112a10962298518880f016400c82f8874706c42f5815f094206c402c800b05f2153400c84fd17d50bc630d85eb0bca0ed41c583a30a950b9e3c487870eae1d2ca6982eb2305070e25a83428363016417c826f0362041417381c3098a0bc4550861f00320c640e08b9c85e3131417c82e70362) (ReplayFast.packedGroup 6 0x9f65df855504fa14845da860f020e0d3c2ca882b04f62aac2918bb90b761554196837522761e243c387570e9617145d68bbd0c4218ec2a182651b2a14446a5427d880e0962083c521020e2ed45df860f0a462ee45de85570c4209f42e385c5175a101c12c832d06c60dd489d8d511b921e1c28892de84b314845da826f0b2a17fc2c685e904b1203e8978b18880f14842038bb484fb148c0838bb90a422ed42ab8bbf1bae0d8c203880e84b3096416d8a3111a62c62083c27d06e6041a497c5230a4e07fc0f0436192ce01541b045678ace35321b0c59506c244144b34107820e16541af9052921f243c491c0430a4e149404b80f70069222e2ca827b1056375a083c10704fa248c1a58a9705460d1c55f8b0d0a422c0c2d0860f065a222c3284923925e09f4083852112462a5c48f83631ad5248e0838a0b161a148458185a10c1e09f41968922925f041c5058b0d0a422c0c2d0860f04fa0cb429381cb12470d1455f82ab042e0aa248fcb030366282a415c5230a4e080c0f0427d84fa20ac6da49158d46064a415c5230a4e20ac6be835f03c920ae1378da105de0604699427d84fa041c2ff882b22fa24464858b5b16560ce44bf490b92160cfc1988c16921727f419989a890572c3454b833f12d1204e2ff824122fa282c49c833b152d09064f28c1704822d6a407c26f1bae0dac485427d820e09bc2ff85e905b609f43a9c5230bd209bc2ff82db21121d4c444880f10260cd40e98a0a902709bc2ff838f1026259c55f48138bd209bc2ff82db1112148c84481d2901f1d4c2f4826f0bfe0b6c4448523211225a40e9c59503a51d4e2f4826f0bfe0b6c0df829b269d1c8e5868abf067225a213ec52321121654290852700e2014441581c7052209f22b3d30d1a91041e08385230a4e098c0f285210ace073c6bf835d1816305c3918c148acf041c291889506ba148c2908cc50b2a17fc29391b124562d5453f81cb0acd0c7e2ca85ff06d60dcc1954107863e041c10c82ab22824ff43a9431f8556148c2908cc519a2203c00b831e901f148c19c89f6820f148c293826303ca09bc29081071af635fc0fd836b06da0d8c6bc8d491afa035c0a08813122224bc664893319a6156440749118aae15744888915101e332a409c5210a46247c4918cc5199e33442b0880f866e44a2083c2190556098c2908523039e2b646628cd10c121684083880e84df14842918a4d06d20dc44e28af713d62bfc1a88db51afe09bc188814f2602204c68c82c51ad52bfe4e283790b2a29341b4827b0a42148c57ecb0716062ba62ab8b0a93d727142ff83710b2a0da419585210a46302c44a84198aae3052137caf70bfe0dc42ca836906560de4526827b0a462ba45758db506d2148c1bc8595149a09ec2ff837106562ba457b81cf15b621d4137858d0b9a334419b833314fe2d544f5845708312bde4e285210a462ed45dc855717792bae1a88ada95d327141bc8595149a0da413d85210a462c1c581855715b12b6e44a81cf157d27161b8859506d20de4526827b06f609bc2918d8b1b8a367c6b08dd710ea0994555882705e6351407e90c1012227144b44a07940e253a20dc41b18f12b666678bbd039e2c2a569d07f1a892a7654e8de494e329c46aa4ac995920f441e78dee959349dc7004ac78a4214949874a9d9bee14fc6c24a719a9214fc6b04a5987960f446ee4a4d8a46149c96c49259ae211d4687487590ea24940e7882a938b059c67c496782ae056c860488f911e366245cc967165511465df8b1906662dba137c5230a4e083c0f085550b2a17fc2908575109227141de83e506e20de41bd8369065609ec228878f117209bc52689eb035e2c4c6648be718d911462908527046214c42288a07117109be2908523199633445df8cd3161a09bc63c445188a2294e5038a85149b253c19c8a42940f281c60b8341135111469a18d4f1b7a36e46b48d7d0286036402681e908a1281e19b833513f908361068516919f148429188cf14f522262908527111127964f2912293d716542c6829b04b1279619e8337165527162908523041e0f7c2ba4961838e0b3c12e492b87ca145a485c58d0b2a09644858d9e923736346b3823519c9243e6b58da305863462485c5e90bfe0b6c6d98d771b8a0afc1198a1c91db07dc06b828e883301142ca858d04ba06fc0738088873b10641ce48eb8a46149424d83ba91a70cf489748cf9506155c53f48cba64a351a45cd3491a9d22de1618d70912f030c222488f9a2611d46c8424b8a42149c1258889840a071a441cd730a56377a43fc0fd26c1216e16082c31f411e3e3c7845490a751743e5484987c6145a409cb5916a6155c5aa480f93f627c42ab89f68f432d6c4fe810b18f11e5e068813b02c6064a3c7c01918cd1d9e1f091008ecb006422a475589a243c23a7c7c5067621023a4c33d06821e823a2c3df27691d0e3ad863e8e77365c328471f88ca4a1a38ac07300de1352388c05700a20fbc87446db87f2141c220454780a6015c25741218c4e073c86e83570f2e1e543ab86db0242151a385c50b1ef502c605880b50b624dda381c05727551c06127837e8def403473681691df11bce0fb89c48de30cd48e646e98e5a1d0a136c5bb04d91b9e19b821706aa1b862de861a8d9316a41a086508d8f0cfc3b046c582c6398235ac61322b9)) (q (ReplayFast.packedGroup 6 0x378c1a183a70cde035c13e43a7827609f61bd8d5283ab07ac0f78d910b8e378a0cfc47f0a46149424184871bba2c946ec417b809a07bc33740679a0607542ef868d0219000e68d892f1b0217fc29185e905f6000c0e881cf1ada0b7c16189788007000c0a082828007019c69b80030505019e029819f008603d486083a700ce060413e817b1a06032c141c37d1aa505ee047817b19d203446a9427d80a6010c07a90c1011607b44918dc7039a01342ca8d03050609f43fc91e8874f0bbc1758d370302371a033c1ed0a42148c1de83a71a6e0bbc86983a71a6e019c0318de326820f146ec843b1a06106605e8c3d0d01067e17d81d1033e0bac1b58dc6880f155c6f143a78a42148c1de834321a6378a1a1c3bd14b20f14185c8eb1bb107462ff85e904960b74945419f9a3604f40f68d6d033e0b0c0e886b70dbe0c1a0ebc08f2501000e0eb82ef03da0134183830b000635b49a1819f057e07446db86b70d761b2c1a180cb01a2035c6818ce91b2202be04780ae868714842918675077a0d0c6f1855d0ac22eba1a1c20d051a36420ebc2ef0dbe1a4c35b84070026048a001c2ef03da01342908527060e0c2c15b928b03964c546c882311bc6035c14386cf0d72101c0eb80030aba19c218fc24b111236dc1188167014d075668180c90092148c2938013063e06040bb8d371aa603bc09a8d1b27161a0435c81d51b020794131834283ab00e435881d50832369a0eac6970be217fc2fb85230bd207b417781d50ce204a41de847f074e150e1c48dd888334de46db8751022e35b415b823924c5101e0f682ef03a10d0e68180c90bbe1a1436985230a4e0784844892f03ce35b41a18d90863f165418f8283125e09fa18fcd031b8e09bc04680c904fa1a0435c80130a46149c0f28d81063e34dc07782f31a3607440f681e91b4e1d446b6431f9a06371c137808d019209f433e86a30d021ae40298dc7030605cc6f08d53020e0c7c02187971a350c7e291852703ca36040099307063e0d4c17589551b4e059c1b88db6863f0744550806509f6065a137c5230a4e098c135826e84fb148c29380bb2592098c137c1e51b01096606580d719fd002629090a300aa165429185270c560784526892f00f20964137827d06b6368c13f8d6b1116363c972887f007a339c69a823501a604dc50a8a170ab2002213ec5210a46225459185b921761e4c333913b165109be4978a4d0a42428c02a835f04de0d346da426f8b2a0d6c487827e84b31654497834f20a5041e2918527080e1514083825908320784415807906c20c7a12cc40704c6150c13e832d1025041e2038259020e0d3c1378595039a0bcc175828302fe34c22a2c4070a8609f412c8107069e09bc2ca8315048215140e682eb04f60dcc6d0454584fa150c18a826f020e09641208419125e101c2ca834f04fe0d341a7837f1b4205ec1768d328833101c083834f0b2a1d4c13d44078a4e09f4290854303960964083852303ca101c6b18419062a0d4448f88b8880f149c13e85210a86072c12c810704de0bac6b384070a4621d412c810715d6073c49089668833148c29381e504fa14842a181cb04b2041c1378d7b1ac60bb46968053083241fc4b38d110586211220cc8b9083206cc521454384fa0964083834f04de17fc2918527245632ec0f288b90a862afc56d8d7b05da34b439185451ac60afc3a9c3731af9150e083825919760d442a1827d069e17fc91588b9161a0ccc290841922761e1c3a582f71615150e65d8523160e14840838259069e17fc9158ae90833302c1a88b02863f041c1a7827d063e096413785210a462cac44a8c0b0832150a203c91f152d0c7e2ca852321124a2c13d427d8a46149c20381e504de0964083852104fa0c7c17682eb1a5a15146bc8723160e20945818829161a203c20385230a4e07940838259063e0bac1768d2d04fa014c2a287230ea635f2407c1f70bfe17a416b83751a2241d46a4813d0ab245ea391cd79020e09a40bf8cfc8a8b0a6c444431f880e14842918595020e0d3c8d882590a4e07941378d7b15d62c0c583854515d20c7a2a2c523080e149c0f2826f1af61654083834f23620964575827d0a4214c41a587231b4109f629184070a4e0794137880f1af621d42ff838f0bd20b7c083825905e634c407a90c101160b6c2ca834f23620d2c5758a0b0a8a155413e81e906e6363448d937525ca3402407c26f020e09642f485ff05be148c293840703ca0bb4175934b1a5915162ca8107069e46c4203854504de041c12c85230a4e079418f85211af62bac57e45458bd209bc2ff82db06960b7c2918527080e07941c78259020e163417682eb1a5a358c029814706e608442e6854519c24f9407389c88a8b09bc0838259063e35e411a88ce880f041c1a7826f0b2a17fc29185e9080e454413d827f2112248c16f4407820e0d3c137829106e6101a2a1cdb326160bb456944078b2a17fc2f48a5705b6222413d431f9b660bac6c5427d9ace35dc175882b1ac509665df825906e60c7c5b7829b1462222419b8521176a09bc2ff85e905b6203a12cc27d0a462ee443788730a422ed41378527177e183c5de85570c4236cc6cf8407039a0794844826304b20cb41ba913b1ac21e243c3814101ae1d5c3a58a3d0a8a0f0c31d440784fa367c083834f0b2a09ec6c582651555) (ReplayFast.packedGroup 6 0x67c0018d1b09de136499e8ce90372049c68141b980a2248a0cfc47f0902044c6ec41279bc24e2c39c85008227148c292864081eb29740528c2881e7001c0018d1b07c24d52003c0071bb637840018d1b0a164e146ee40078006346c003814d1aa5001e0018d1b000e04d49a58d36800f37846ed80d90006346c0cb86a30d4e1a4c39480071bba49440018d1b01da03d469b819f2645001e6ed8de10006346c1e68067033e001c07a8d3680cf131c3ad84ca800f37840018d1b0086164c0cf8d3700a6225c860400383aa369c09e800700ce36440018ce90082049c0798d5301ae02446ef933d1bb606d46f0850f0226371c0cb93050d4e430437180fd060e0bb469b41b5a72e377a089c0671b2203cc6a980d703aa369c09e81810312065c69b8de10d4603bc0cf8693264503ce033811300ce36440ea8da706da371c0018ce9024e040c2ff85e91b02074c13282eb278a2a1a001c0070006058c6a9816901e5044e2ca85230a4e05dc0ba827f03c9019e003800300ce33a40b1828280cf0df400380031aa605941288db6800f07546d3810303ee07cc6c881d11ad9000e0038ddb03aa369c09e80031a6e03bc0898ce9024e043434780670d66075a093c1d51b4e148429382b705860b046b68db704a6072a089c0031a6e03bc0038ddb03aa369c09e81030b1a0354033810d056e0b0c6b681d1262a1732033c0ef0096376c0ea8da7027a00ec29185250d121a3c34990e3077a4d041e08dd9077611fc09382ef10563602001c0071bb607546d3813d020600ec2ff85230bd2014c03381130dca1a3c10d817f1a06012433786af04de35b416f82c3021a03b400981b5037209d467482351b2225e400183090b8e101a13ac5270a4a0104262426f800e376c10d803b00ce07546d3813d02fe340c024866f0cf2044c3478053020614842c685270a4a01140e8826f056e0434076800d006a024467480a7046214c42e6426f83aa040c0e88d910092369c09e803b0a42149c17181cb1b0208c43d2421b81b603641418d908227001c6ed86b30226075e06d80cf03ae36446818d81041707fc0f4c2750cc9044e01d80071bb6019c0ea8da7027a438c0268d8103aa369c290811305c635b416187a28227040c2ff85230bd2422416f4067877a0f341e0830b1bb9001e0ea8da7000e354c03382c101e70dd46db4067800e354c13e8ce901e607546d3813d0226340c0bb8dc704de019a089c00702ea354a079c0d306fa3642003c1d51b4e04f4081800701ae03440658d9119d2340c0e8804104a2014421e887f1a2e378469b819f0aa1001e0ea8da7027a064c0ea8da719aa146c35386a90da207a46b680f3056e001a079c1d51b4e040c0e88d9103ee04f401d85210a4e4c540e582e31bc608c46c092a3050e3764133843b1a05001e0ea8da70206146c66a81e91ada07446c881f70d4e1b8c352868b027a00ec0868113061a0c1c00380ef01e603c4312860b0ce234dc3b484bf06861dd431d41e98d4e1b8c35286af0d1604f401d81f305864f4c086830d060e001c00980f301e218943058671036a06e433b85a50e8e086a0eac1e903aa36441bd8d5302760c7c1b786a7041617146f1436f81ae064a105c1d51b2207e41bd8d5301ae04ec105803b0d2e19c41a1854483ab07541c4831f83d2058c674827da67a377a0eac1d50d161484293827d19d20104048824d04a235b46db82c506ee354c09d810d01da03bc86080531a6d09f60ea8679063e09f4681808d014e08c44448d6d04720e9a13ec27d03aa1a2c1bb8d5302760434077817f1a6d0c7e068838884fb0adc9808d6d058a0e9a105c04d149a36020f4c1e91b2229346c0803b009a075435781d703d60dec6a9813b04fa082c6e3831f04ce0614681431f84fa45e2105c1eb009a09948bc41e98712082c681836f19d202340ea86af149a36040eb804d04fa19e401d813b063e35b40f493a486df0dbc2938521049a35b45268d8103aa1abc6db8367a6b608c49eb420b83aa1abc5268d8103ae1a2c028820b1ada0ddc6a9813b06ce010404790c101da02bc6db82c502ca04321b3ca4d1b02075435781d7041635b46748367074f0dbc6db420b80a2082c0ea85210a4e011498081c7049a0b3c15b823119d236dc0b489b5026621fc69b436784724d6a0ebcddb0a42149c06d80cf01aa36446818ce9015e09340eb8db71ada08c49ad427d877a0e9a0eaca4d0d2a00ec6c0804d04fa34dc09981d50a8a19bc1b385591bb50d9e6c0827d1a6e1a542a283670e120f841ea83e31bba37646f184850a7e0eba2acc0db01b236441c4c3771aa50d9e6c0827d1a6e04cc0ea803b009a1a542a2866f0be217fc2fb85230bd215646ee9321071237641b3929c8ab3360413e8d370266075401d804d0d2a151433781550ab211fc26a455981de04cc093836785e6371c1b283671b21151669b85230a4a0ef41d385451bc60f146ec83bb08fe1dc22a2c20f1091150e1de85f10bfe17dc29185e91bba0f0c9908542874f148429183a684fb09f46e3854506ca36422a2c27d1b8e15141b3c0d706cd15166c081eb04fa371c6c0804d0076148429185450cde0ef41a1937b1bc5151609d836786ce354a1d3d37b268109f66c0827d04ca0de46c8427d9b021b341bc8d9103d609f46ed80db051909f66c083791b2207ac026803b0b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x23c86080ed00be1ab413a8d3b255602ac1778dc906ca36aa055c05f05e64aaa043c05f00c6021a054c5cb0109021e9d08124810b035c06c8259098a365404793471b3501960f381f903f607d40558d8c800b142426a400380064fb400185210a4a0e7c086800500ca38040f78a4d1b0d0196002810d0152001404281ef010e0434001817b158e02dc0a78d850a2201920a7ca4d021902ae2ca85210b1a149c6b2896126010196032806103ce14842938a4d1a2233848969301038e0adc118939a810b021c002806500c2079c086800302f62b1c05b85210a4e4cd469480852602071c15b82cf046237140b280ab273233e2055c10d000a02a604285210a4e09345269332810f00140869337010b29348964005821a419400282831bce021405b800302f62b1c6f780d91c02148429293591a4200ec95186a7074210840cc8cee810b000c29083d300064c44001817b158e2b2400281d319de043417d81d5049602a420080b71bde03642908527010a021c94a9359266219bc0b18679015608c40e38d7104720dc49a440a98686000a002c00302f62b1c05b81d7016e0014086800302f62b1c56482830496050c2908525029e00ec33780690cf21a2c38783a1000605ec5638283016e14446f28401084233b40b180a9001a004495484b30751053e05b80050a220434001817b158e4cc40a78388800b000c290852507c605ec0018ac7159204341418004833302dc0b18198800b092c05b814305f6000c56380470a42149498883a100e60214210929703aa19bc03486790e2e11346f28ced0712058c05493b1000a3414242887f1a75075601d803d0072075466c424b949a12fa0ebc0c704de4a5c047939283a7000c9a6817a821b000c0bd85210a4a074c08681d7267e33e20ebc00302f6074c08680b7073a2b1c56485210a4a0e841e98401084233ac6778ced19ca013c31c851101b2075c9a58cd900764aba0ebcceb009e33bc2f885fd0956336c24288db0e55074e2ca85210b1a148c29381e703a607e40fd81f503de36346b38d7b038e092c19341d383ce148c2938db303da07846c5410d83ae02dc1ce800302f62b1c564810d03a602dc0688039000614841e993a91bd9074e05b800302c6074c694410d816e000c086831f02c6074c68a431f800605ec563810d03ae02dc0688039073a2b2418f93a91b5104360eb80b7073a000c0bd8ac71592043405b80d10072000c29083d3158e14842929311074202142008389255e013c626934b1a390e2694a8d1e821b075c05b80d100720e74001817b158e2b240b1831f021a18e43e0911e821b04346f341d7816e0e74001817b158e2b24290933503ae4cc41c48dad021a0f4c6f3410d83f602dc0b180d10072000c02792a30cf600e4337868b0a42149c29293110742021c20080a921020034118810d038e22da1c4c0b7000605ec563933503ae4cc40b180d1007217c41ce8ac9008e17f429185111b5618e40fd82831bca013c951866f0cf61a2c21684b307124c446828073010e21fc98e84ab153a324a216c593253634ec029887f08850a0e18f800282f7000c141817a84a3083c873417b80061484292858d02f6164c21683a083ab337c99b8ce4832b0a6c2e6417b8006132c0ea8df104a20d0c20080b726b205ec56493190329094600184cb02f6075405b858d1a4a05946e082510b99132e00181d50b2606e497f80570885131606b80d119c512fe027804d1b0510a61b78de8873b050c0a08dac84df03649af421b98c2155c62f41e99c024d8c6f640df930e04144cd40b781be05d40bd80df016e000c6838ac70611043e176810e82f7086c00140df800602dc67d85250a420e7c13781b91ac2355c1e78d0d073a337406a81e902f604f409f8d4d01be35620bdc17b1a8e35840fa803d008e082c6a480510a4e149404b887f006a34ac0768429080f0bcc0c28d5087c710041d043bd9aa2351c1058d4901da34342ca85ff0bd234ac17982512556353c170832b0d121ab4162935b021a0cd4587439d873a4e1a0bdc17b04de07a40dc81d083d316342e6417b9ac209bc6ab85210a4e081c9809337038e0adc1678d0d27da356409f8d5b02f610849c3417b8076353c11883cf0b2a163466e825d01aa05a44da817b03d235221ddc96b020a25b21d7c7b30f8604143d543a7811a4dd21cec4211ab50e262908525074237c42008421276233b21b7cdfb090a34fa1a1c5210a4a0e8218fc52107a50c262c693be85070f6c98841d58a4214941ed839c816f02dc001859303ae0754141830901224e9c2224309816e000c2c98523061205cc224909708fe34946798d3f06171dc404680c90d321a0c05c4309816e000c2c98ac708890b8e6a182e30902120c69c42e39bce121c69e428383aa02dc001859304de111213ac05301fa09d2137cac71ab50756001826f158e075213ec593088509be05b80030b26148c2218509212d086e2908525073d075e00181d381ee074a0eac1791ab5074e98880850231072e0f08d88836b17c42fe805300ae12aa0cfc0512419000e0da8002824f09a49ba40f382a20f8426a40078a42148c4d940039bbe37840018d1b000e03cc07b9385267a06e46ee8ce91a06143401c80490192354c1bd919b06da0df46d38173056e371c6c881451a6e150c17692f881e7378400380f31bba) (q (ReplayFast.packedGroup 6 0x187c0bd851d020a181c89d87890f0e1d340e982450ed6117c2308463001247cc44088850082011c3c8850310f218c48bb88948013053c0e68607015e187c0bd851d0c8a44ec3c381d3048a1dac231846101460744082823104c6007c03c882f106a0434113835b052a09ec0f0800913c220c44ab81b0848b073417d817b029e02bc89d87870e3a1e243a686450c3e028c28e81d10c0e010402385e105420e3c3c892cf1061074e0e6817b029e02bc89d87870e96191430f80a30a3a0744303863d230618fca0d855503a61dac1508245071e20fc9198834848b01dc03c831303ab002c1b894bc83a7010c023847308e23b8c1b88eec83a3418419e82fd054652220bdc0a3015e053c0e686070c3e191403b804700f2074c3c3874b03aa0c4c0bd88c310c220f417e833d041618fa0bdc045008e05ec0e8420b8dae0bf415192d1059211d46d2417b83a61e1c3a5814f039a181c057861f0aaa18f40bd820b05fa15ac432420b83aa05ec2b5883e83ab0734022804723e607540ebc5ad254d07564618861012622420e9c14f014616a490381cc82f7053c05185a9039a181c8cf814f014616a40e68607215a02bc0e690d5069e01d403c807700f614f4843817b03a6230c4308295012609ec113889083a70114023855503a316b429c417b8f121d5c0bd40a3839a02bc0e887e3014621f4082885083a3053c0e681d123e6028c3ea879f23e21e1c36b89b10fb107460e890c90fb9074605781cd020a43243ec41cd839a43243f541cd829e219c0e683410f7d0736057862b029e23143088af30aa622720a7c14f291e22c20a7c8c91252100403b8079029e47cc18980b700ee01ec26b84f51ffd06e6451810510d5067e17e82a3058d0666025916e82f702bc87890d50d561de427b834f074a07340bd417185460bf40b84195846e3e5a051c347014505f62d39172815f02bc055417b818a4f549f5414f90d6024c45141258b4216a43f441218c0e4bba086c85710720bf447740b790d6210417e8928815f24c44668077008601e403d887123e60c4c42282fd015e238426984b510a63b92057c871126223348f9884505fa0a8c03c80770626182c02180af0f96214c77480b70086010470b8edf02f20432057c871126223348f9884505fa0a8c03c80770626182c27b80af108a010c02087cb10a6385c09080b7865a0d1c05b893482433b7c0b9810d82ce3b12057c871126223348f9884505fa0a8c03b860b00f602bc1968347126a214c05bc7f30b521cea057d17d0bea180426b84a8815721c44668931012622a2054c51d0eba1af411d40a3852250c2043d257001603e202cc99f1352028c27d899d113e028c27b899f135213ec4ce83f9010e266c2f58059112a002c4b685e508a61cdc4aa898105460482051c9a7001625b430280a90f26028c333855520c245ac49f89970b62114c0ca40a99352269430f80871336196c87885bd112a07044aa40a3933e26a44d2861f0f2a1d2c89a8998810f267c04384b91349021e4d289a90c52267c27e800b12da1eb43d88605010e225487887950f261e643a586670cd218ec31f855f0aba0c144d3899922d641ac5a58b68810f267c4d4862909fa17944d3899909121e1c3ca91ab2565018612291ba80bf18ac4c0401380be004c0a9806107c2028c2f885fd099e0df4031843b02fa12ba009c0a3010e018402f80130bfe148429385e92642044c0548dfb1bd20dbc055824d0b920b6c703811f015e312a055c05f014605d403140a986ea017a051c061267a004a043c37b00bd018e6cd80cd1a0d0186030837d00bd018602f817526a233fc0678d9480bf004c042805f0a42149c0318d57019e036c67d8d4b00c206e412681850779018e0098085267a356a030c0410a4e14940cf4013810e034c05480ab2642044c0098d931a5e034c6cc8485019233fc0dc80d300060e3444789bd01464dc2009c0870192021405b8013125e0ddc6958cfb080e3522009c0b7010e0324042801304160ddc67d4013816e02ac2e480a92642044c042805f00c60184001810d06ee35646a48a711aaa0e0424283ad273e1c340099368821b02dc04283771a5502de05585c901524c840898085125e02dc1be8d4d0a4635646b08a710c722eda05bc92f06fa159a057c0030a42249423a875b1a52342c2958c8c815702ac04340a9810e02a4055c0d5010a355c069837d1b2902a6055808701a6032467f843b0152054c1f085f10bfa10f425784ce81570df4054c08701a603240428cfb1a9610f421d80850b92082c5388d611aaa014469583e1018e000c1c685f10bfa14842918d5f095e121c64588d711960a7c10281d102a21d9a043c08719d6021466e80a919ae033405540a9810a337421d80ae810f336c0548cd901de02dc24380030702021a05bccf7010a05e466e40af99da036c055c37d19c502a60428cdd037202a40bc8cf681530e942c984f70891021603180d101960214054929719ae17241058cf919c210ec675853f0156336c001843b19d60e040dc843d19b233dc243869d0ee102ae06880a9010a4a5c2e48cf90196335c1058ce1087633ac29f80ab00a221fa055c0030a42148c02289070a56337a054c08501b202a413780af00a2082c6dc8d850156149c290824d1ade4bfc1b38d1e81570364054808504de082c6c280510082) (ReplayFast.packedGroup 6 0x6402d42df89f6226a16ec64d16650b6e2de840a859f0fbc1c142c98a0e2262163c4691bd50aa600591d68547002c8e3429f80160b6a148c00b05c10a0e00582dc84df002c944426d8c8e122a12cc3ef28d909362d786a084974c4495642458b5e416211dc613219d077e01f83be83af13ec8d041d583ee4b6a0e9c341067a25fa0e6c33922c9070e333905d054a4ae42be831683730fac8b541b18c3249520bdc63328b1049671d8f87080a3e12086c143028218fa057c26503d630f2056c00b05bd004634186fd017200441d440ab8c0e184462c40a98c0e184c397408782a2021a03dd345025101de13482671f8901d67518e9b04ca3aca022c2a305fa02a2016c02d00620582021c139026e401a020c5b7044602b412d403780160ac4170401f9d163d241338f5480370bb49ae4017a04e39b420290208013007c00482a103aa0e3a004c01b10e2005c03d8009066e00da004c037002e002403d833900ee1e7a01bc017008201ec89d878120ee1e0c03a40178156006c45440098156006c454801f008a010c16c834b065a01ec0208037002e002400d9147104d005e00b8316808f45048888782808302ac0208047003e224402281d68083007c0208045036205ec03d801f008a011c09280af254e1fa419b88610f0642c43c6890926de01ea057c17b00f6007c005810d0fd202bc3ec87e10fd606cc19c879e83671e0c87a904e821b049403d833702f606cc3c190b10f1a1944303810d121106ce2d6886082f7007c0048045008e075c40b412580f6007c02280470b3e4a9c092410d808a011c0eb801e8157091400f407b803624d203cce9704ce3d4a03bc041008a0dc41bc8256803f043400f832d003601dc1a38935126221c43f987cb166e23342d482a305fa372a03bc01b015501d600d8009104d007e00d8931008201143b7801b021a1fcc00d8935067a0024413807700ea007c022807900f60774438831305fa3e647da81b3039e440c0bd8920821b006c42240b7843209b2054c617243d00de0048219042e1f4200dc10d003600240218041003e01e40e180370152073442080b70f8a06e411a81b3121a05ec46481df0216385413283631c3506e600d80b7021a1f141b183751c8a0d5c43540b7803602a401b81c300ee010403d8929016e08d446484d70eb6399205bc01b0152073403b804500f20c4c05b8f988153006c0e18043008a0cb449480a91082002c83681b88153006c0544037806e0cb400d8043008a074c420800b20da21ac45181051251074e00d8037038602a615b874e806f04340e182150036073401b890d02f602a448c41d1854a4a3a054c01b1252187c42085bd10d602dc1ab82a30db900de00d81cd108204340e182150b7a19142d281b3047602a435f870520ae1bbc1e581d100361e740218041006e01141b8837506e624a47c88f431da639042b1830501a2058c87241d187ce010402280471f26390c2e585c3080610ac45841cd821a070c10a85bd0036091443592dd1145070e0e1801b008201143b787ee8387006c3f789290036010402281c30eda228a0e1c61f065a043400d928f054a0d2c420414f89ce0582086c0090036207a035c33300430d54125401d8c52074200dc24d0b4e043400481cd003609bc41988c510121f8c19e861f0b7a46641ab88508037073412684010012006c122801d029e1f4200ec1cd049a100400d82450b4e16f400e87e91122085419b81d2803b0934200801b048a070c30794cd003a0d043d7401d8c1e533489d878120924374425401b80d6007400d80211911073611881cd008e47540e141cd808201140e6832d0edd0736086826f04b216f40e6824d0b4e466430f862b10cd09be309883284b3073412680090fee184c2d885a7008201143b6829b2212200c12d82a504260aa20e6c10d03990936086948f115907360048041008a20241aa876d10f9070e004824503860cb41a581cd024a1f448a2824b84321b820e1c041008a1dbc0e187d883a70d5430d414f902e200c3fd860f029d074627e865a821b0744086417b8b5a074a086c009008201143fd88670b7a187c08690bb06aa212c3b682450fb220b419e90610f121b04a47884f00121fec10a8079003e077402180410f5205ec052942b04ca3852086c041008e1e4c333918d0219082e1aa922c83a30024315864503a2206c08288030012206c30880770082011402380790eda1f4412283130fee418419e82fd0f0e082c8f7424580860114005834520d9074e022804714f907460e890dd0f26199c8c68041008e074c3c8883083a7184490581c283a343743c9905d06ae18ac91687930cce4184020804503a222743b687ea83a31e543a5861105fa1d0a0e1c00b0086010402281c3020a0734836876f0fb907361a583450fb9070e02080450fd606c61a5876e82f71ea4085882c81470e4405141719d9e3bfc2888f02829f18ac49340af808a011c2d9853a814741848939056801302bc0a781cd0c0e028c0bd800910a2041443e91f302e220ca004c17b029e028c0e6800903a2212c92287890362523c42741b18e9a070c0d8917710aa1554919886483a300240bd80a3029e010402391f3105a06cc30a810d8f22213a004c0a3029e01dc03a807900f600243a4800923e6053c0518341039a02bc08287ae801302bc322814f039a))) (q (q (ReplayFast.packedGroup 6 0x1c1437e46cd8586006a046cfe5011a033475b4419819a1062046c7d11fc901de04686cc80eb01dc03a87b31fbd1f567c38efd02c639ca3dfcfdb0f7e3d7a3e8cf3b20063f2475b87a5826e1e923e5c371015906a684481a901591e763e58f5e8e1b1e7438647498e9239fa3e5ce5302c63b723e2c58d0b26109a217c58d0b2610ba2cfc2830b3e0b623e0cf87202a059c73947bf82ce394a3d9c26b1f611ebe27184f08f57087c1f147a9873a0a0a3d3d1b500691e9617784188dc3012c37047a3855e02b23cfcec902d238e23cece231cd6058c77b479782ca059c70e478386620cfc5b647799c5a058c761476d92ea279c199899e8ed727e44d2833312f501de03b8074892b125413e45d38282174a3b3c58d0b2a09723aecf8f1cf6059c80f47538b1e478a3a7c7530e9e3b323a9d42702ce059470f474f93ea38ea386cf791da205a471f41e78e1a079a3a4c1631c251d1e9c4818a8e733c947f882f31f69095612a93ae8e47163ca2b45b582964e220d2c5b5034a1ce2370c04f0dc1079e3918ebd026e3b120f1c1e703c607ba3a1c20706250f5e1eb91608e770bb41798fb68e6f012c39b470581ae1c1237ec6fd0e091c3609d870c8dfb036c37e47398a4e180a39bc04d00923a0a395c04b0e551cbe28785111fd51cae0248e808d7f07ec35f4723827a04ec0998f0a8e0706fc18782d881ab0d9422440c98e063a240648e30819f1c8c39580d5019e382a395ce3901923a42391c0d101b2032c707470d828204d475f47099fda143c7f24705a4f649e474f470381a2032c70646ff87ca135237ec0cd1d211bbe0d4908905211b9e8208511208902be09a80ae8dc3012474246dd819a034c70546d1a9521a8a366c0b90cfa2452362c13502863b0235fc3d126ad1aee1c280348b2f16bc5d342398c96165c11c84ef1ab91ade27e84f913bd08e6325823909de381211cc64b09de1ada119c23904651ae60a584d48d6f143c6f946b382ea11122cbc1750b2d1ac6325864d09f61ac45b1835715651ac61a983551541165e2cb84448d5f16342c9842a8cdb0354336867d271507c63578fd103e23e72357c1f303ee3e520f7c6af03de07e40f58fb883df1abc7d681ef1fa51abe0f681fb03ee3eca356cf5103da3daa160c2c1058a3e6a354c1fb28bd07fe0ff81dc8d432c745a083551515006e09982ed00364d14183469d88c6122a347c35d2369106613384188d1b13ec4e6468981ce02c2341d0b7241515061a588fe86c305842a0803485bb0d8416e46198c3249021a1c343217d179e83b904905560d4c2f342cd80160b3233dc5a90dcd182e8fd90dc8013014400441c5834607122e7c3cf089d090e0d0805507be14cc851824306864df2226c4630c161132269d2990406134a2e4c513097e14520d6c203035907862e485ce835306a40f0467986a226522bfc6710afe299233bc9cf09fe275a33acadf09fe2b9a216c219085919c633884fb09fa296a338ca6d09f2298a337c35106aa2dea2e7c5cf148519965f684f917f1191e1aa92b48c8303148bf41d58282075230dc16902ce3b3a2bfc4ff14b908e611c84fb09fa2ce211ccb4309fe2cea119cb51169213e45a0419592c6065411982391ca906560ca8e468abb157471a8f6f02d23b1a2aec57f02ca157230ac35712a918267348ef502c63dda302c0c525ed173e5008357143d17262e485ce8bcb17946018bad06a22bea2f2c5e5156a0d5c5b245e586aa0d4c55145df831a14522ebd381270605822b4c4fb131114ae29583cb0ad1173e5188351141517261aa835313fd0ffe82e83f509be13742c483fe8b670cc40e845a59f3e3fc41618eea8aff1b14775457d94f229bc2be8a670afe29da2bec57d14ed167e15781c68aff28a453d84fb0c56181c900457d945229ec082815f14750c6e10c835506350fae1fe83ea8acf06449b5455f8c161d0a2aecec702ce386a2acc2fd0c4a18fa2a8c15b006915160b48e328a87169c965916c8a7b0e643c0453189fa13ec640451d89fa13fc650451b89f232d2007c233001d140645c835306ae2a22007c0cd03e209a4143800f2651134e14f82af03b902be05792be899f039c12393772759132e01c80d321c5019e09c83c3090a019a262c61f09f6196a0e1c333038512fe06c863f0c7604348e144b58b0215fc37f448b88e213ec8d142e18b9e1764170448989f611c432f86610e6a48ea20cc1eb083111ce1aa924e88e313ec3cc923f0f16197c33086730b9e15dc8568bba889b12f42eb40c188b20302216d0cb22d9108e0ce819b0111102e3238af4880f00c408c4403807200fc7388e590c7239ba06ec7a706821f5a047c08f01ba091c84643ff8bc20c721fdc139027e3b0a004c0090ecd0d86004836087e300244b343eb80120ffa1f3c0090e050f8e004944087a7002464843bf801248621dec00928fd0ede00483b6854f00241534109801204221d4c00920f10e860049404873f0024211439d80124f321c7c009260d0e2600492bc870700248384377801249b21b7c00922b10d9e0049156852f002414b429d80120a721b2c00907f50d0e00483f0806b002401a408980120222193c0090b624af218fc5bd0cc50c5e489835706aa2daa173c5a10c1246fc17390d8860b00242fd82b50566088490c42e1a2d21372091c137024502be17980ae80b7) (ReplayFast.packedGroup 6 0x1a3c1b280af018e0a9c08e80dfa37a09ba063c0f727e24a4c3fd811a815f505c85f933a8153090405480af0e9e090c33b8f411f1a410c782813501f61a8c35286930d161dc4259929a815f02a422e8889267502a6054942d015e0a6c9eb40af831202a422988850a5610040c392750dfa02bc11880c708de22c4134882b049a1dac4718148818f04ec1fd88b104d202f4343867d0e2e1a8c0c98f87079a113a057c6fd24ea221429586850dfa49d406f8884815309040c38189015e1d3c054852b110a033c063837924ea21e406fc28b0275031e381830b1f1212cc08740a9848202bc3a78187031210e421a86d10152172c120837f018e098c11388131036281a063c0c70c9a24e4425889700e9031e503840d05be037c3f48607120502a6057829b0e9e06241bf8257040e32ec22584f7029e115c22c8089081a0c4405485f2815f061c0c493f126764a4c118852b110a031c14c9275015e1a16237828b916209a405e86850da60a2a458ceb70a223a52237c46f1f1102be0c493f125264cec14c9275018e01fc4428cbb030e053c01581dd015d22b697d86649113114c22e46d19de63abc80c8f7520223cc406583c3090a00420e2c9ef038a4faa356cfed1fd214347af42439cf239d42868e3a83e707cc35686e704863d1a09dcf891d7204ec0c982690da1204e4098e3b1ebe08dc7ba48139026050c09a8f3c9027032440981930d4619f444480bd046e384a381c043019e064c351867d115a144479d8eb70e06400a456ce7527163ae2057c0750ed63e2479e80af1f9522a61aa909e865f269c4be832f1299228e832874e873718441cd489f9f1a0594782489b81be27423c1c6290c56261a228c4510f06226c1aa8a86913b242c595833916b5226e3c18b0e9133062422e4879a4ea226411b88791c75226673a823724e63d72373c6e71f1d21ae9e386a28fe7396c71582ef1c99035e3f980d701963a823f9cf5d019a3a4a35fc1450d7d1eae09b8f128ed71dac25e84b315c11dae56b84b915990d6e43581671f1109060af8240844f089c1ad93c08be726ec4ea89fb0972457c8f244eba6ee4a02237c1651e0106ae178822f03560a7a120c2410a0e1172120c453048107463f989ca815302a40e8839b0ed6259483789a48737187c25e8ed683a3313c4ac896f13320ccc0e842d587b60f541c542418c960fe41208507280613ac2e0884b08de4f3c11280348483116494983f90c960904283940309d6172c2e0884b0c0217cc2378327279e0bc416a424188b24a4c22b83f90c9604743a78507280621c4275839b0b821714425876b0bd611bc9e794dd006a1eac4bb81a30482037c27e8faa8fc316a43f0489784021eca20dc41b19a522461a08a0c911f0cdc40d488b866e0cf44b648899cce4fbc75746f5979a1bd4620440d934e10344fc4885a056409c2888f7e84bf4d94048825e910318a43158b8e88131024629887f897212cc63b47ab8c960fe428387ab27e91f8e11289e080871f8c0218f1490fb42240d18281045d21c680c8f750a1a4072295d0191eea144480a445d88ba21c4286850f207911767c48f8d0a163e1a22dc45d08b602220fac1f50a5521e62888e7290eb087c01a4871a07e1444821486f8c96420a435d3f11ce9219e9f887c0829f16c40a7818923911fee0c491bc88e345b439a84708a6314c464e84f90ff5213e22a80190f1e22f45ea884f18c901ae2d3806a90a321444fd48658a1e40ba430cb0d221e305a059d2e501664f9404a844490af4eec36147798ef23c523a4c7491d291fa63f489da90ab04144c442df93f226dc4fd89db062e0b7a429ce4f1db6058c7a8440d881a27f2223cbef088d21464e589a901262652427c02115a1212e2e0859c8e131c247af48498b5220f2422c3e507c21732420c5a9107f0a9441ec21705fd043e7b58ecd021e3c5241cc0d701a2395241ac8351ebe034c71d483581ae034472948339966240465b48318502076c0ec917e905f0abc158822f077d20b62d38020905716bca55482987660aea051cbc5146e2fc40518b1e874f09a41d34827a0be11ca3f9c94f12fe26ec05189f08fc316842be427387de09cc8a5470385da4f1a362c4550032306a008c77100221a622c9c60723310c163b289c0829f17fc1824133a3ba1f82088c09d029d026604c87f281c704cc088402981c600a224ac4950b250fde1a58702827704ec36242c787ee0b1a1dec633077904260058108876f002c1db48258316504407e8034903f195430894d88423069c0d182109037252c49f810512790f761ee93b4902f4cb4257405b88aa016c3c74287a23a0a1a185ce951d9a3c541858e3a902703247298ea300ee3d7a223c4470926164e2c98444901f125c24e818a9013389411a8f0690070bb41758f228cff3a5433f8e3a8ff714c465b47f98afe19c453a47f7a07e39e420290348fe709e485047ef83ee006a18bc3170fde30541a88bbc8fdf0c5c58543af875e1f3a3f5c253212601fc0e3468d987630c427f8c288cef19dc4f486b713a919de33b86b70d191fa64c4810513391f8e0a081351e511f8694c81e5055e0a7a3eed3d70e9d1f6609d8ee68faf03dc0b0402980524ac214bc29725011b766008331169d032636e80c88fa30e7414847b3834e0772382c3ef08851b7606b86dc84b716dc10f825a8dfb)) (q (ReplayFast.packedGroup 6 0xa6614c87008d4b31640828b7e8d1b0414511423d993208f462846878f423bca342d10d10c118be19883351435186e64e8c4516b6188c232861b121618ba340c3550b7a187c2d98663167d0c7e1aa831e8cff181c31d467591262f2a336c6110c0e2f6a328c781054a41dca6445e18c3e16ca2c4cb17020a2d5a1cac39518e915fe55481051611153630f94a28a331e4c333924889ff04145c644df985604145b944dd86a618ac1558339090512ee5a385b315dd120e2f388c10a3110765ab8b0906621072240c33f06722c7a18dc48309023ce216fc791212e0aea0eac6510f021cb426f84dd0b12178417f417d86aa0c6a05cc30501721e3a0a4c5b10442057c14d83470cea097207ac61302f902e607a81491102016c05c835d23e646f40ea82df068213fc64342df85be29720eac1d50a9a12ec643454da4b212ec3c086e918f507565398a65140a16f43b040b981ea02e40a4805b06ba46f411b40f582be016a05cc05b0292057c27884ad06ba0d148f991bd27e2075407a80b9190e0d0452e40b985be0d0405c88fd0d010b7e5398a050b7a19b207ac05b0292057c1a2835d237a07549f891f309e212b473382df01ea05e425d87e70021075627884f7222e15fc1a082de8293016c0af867f024a05242d781d50a9a321c2d483ef05ba2b7c2de823725fa11522a6c05b0aa6016c0af867f03aa15340a4468182f200422a6c125046e12ea28ec4ef285912ee25d878124b213fe57c94e7194112ee31490490a9a4a0c32d423789ee13bc9a941d594e6299452e86491425052602d855300b6057c33f84ad0292321c59d8c2915be184c0dc8b8e82931a0409281d5029216f45738a8f15f21ad456241d589e213dc28e84ff0d1a08dc2d4925911ca239c05282150f1202cc73a8e670d820dc41ba823f08aa397471d84bb03a91a065398a6514ba1fe450986b5148d0526314865b02921e4c650866724b102e673c80a5187202e4618467f80b6057c1ae864d095a08842d8922b05360d1c2ff825d279619d6278933927220042336c34120e62992324c6130a5d052627f8761029118be152860d0af319242bc461b88ca5082304c5af226618bc15d44138aaa182a04ac0b5211a01dc20a84130b5e025421345f38c0e179697592488aef12d483945318aaa20aa227c15107ad10fe1af949a883b0d5441387768217042c40f43fb8aee19521edc47320be22a21adc71126710c2e18586088637528c82f831a85bf4fc480e82df1ccd0c2e30d8e3d02ca3882179ceb11ff63ccc7ee80cd1f850b7e34680a50ff1033606687a483b3076414042c380060e34357428b9ed63b341618f46807300ec01c8e1884ab28fc25c8a34815f02bc12a425797b612e45e84255983212f461541f383e612f42598b3c83e72cc425c8b3483a315cc2b88088829f0f6c1c341358b1e1732091c5af0b99031e20e8239082902f62c885cc815f12e42598c2080cf0bb40914011801e00441f8805a8023003c6fd8d5b0a1a380c98c843d1a0e044c6f48003079202140c481831a7e121400880c71a49003e0078067015e1d940e840af82be02f2033c0bd00ce003c80e8135023a057c27980ae826b407444f845502be07ca092c125029e04d2120c221157108de33a8afa840302443eb41d19892319c27f8c548277184c41e40bd801e016a05cc71f08a9019e0c38067001e060c0c4813b02be1a3c05790191eea3cc4757900d03a2050c06582f305da065c7e08ff90d46080433e80bd03b902be11b814f23e602e41a08a6514ba29d451380af140908de4f389e9139e275c4c5813523e602bc4af41f393ce27a44e7871f13ad04ee0c4813b20323dd4757900d0286032c0cb86a30cfa179405ec2630179053e092833f0682284a09dc13b029e0d0419c8a38829f29cc19a8c0080cf061c0c1814f00cd02e66508c8719862eac57c80af86ae0c7a033c00f031243fc2f2902b1efe3cd4759900d0196050c0c981970d461a9c33e872900ce408c0c48dd30a0e10fc9c580b9005600b4736808b006a02bc12a803683271db40c986dc83a340647ba81431eea3cc475780cb10d6065a0c9c76d06720cfc5904149912630e209dc9e72786252209cc5c306fd04d64ba833d1291049653989e706762d3a08dc613022f0a9417f410f89662742073c0e7138d03ee09c80fa81cf12e44de407781ce01dc9f240fb828a3c2a06bc0d71eba3a4c7b48f130f4a3d3a068c141026a3c9a054c1d113f9029e4588eb880ef46ec20f400f8482003c0c1845d014e05fc0c1824300ee4b5c3a740778cee3e348218ebb0286034403b40a781fa0244a0b933b02c20884326841e801f0904054800f08ba03ec43880c7048603dc1b4836b0d5a08dc1ae81610116029c0b38f8d1f123c54298848306724bec5f640a7906a19dc0538f8d20164b5447640fb81ee0244a0b816106ba46f408e400f81520904057942d048202a405780f7030e03ec0c488850a5613dc0078379021e1f041bc80cf0536171c1ad86e70a2222c471d872b1ed64e2c01c93b90d01043e02187031aba3e1c71d867f1f123a543958f6b079a00e4092866d03f607ca007c8850a5649d41bf88790ea2045c12b82b7021e219c1ad85111162003c7a3410f928a25344a3894b22ce250207dc0a90312031e4ae8117061e115c22c90a4815f062407b809102c2) (ReplayFast.packedGroup 6 0x1dfa0d8c35f018a13c46e18dc1052a3f6c97b94b128d627bca31413b82920cec2a984fd0c52052409d846507321c643c081b123e231d20a4ca690c922a0209dccb30f222bb208bc0b909fa057c1a68117029212e409d862f03e70ce4448413b8a0e04ea0a4c15f16ae2c9c50c85a9066a19543c085e71629045e283815f069a02e427e86d1022e12e409dc4ad2035045e3688507069a13f40598e690c5204eca53811682771b440a480a5188204ec5e54149949228fc54085a7054a184c17f858325e1041e03581490172041c1198b5b0dce2d6442388431692287430387870f16188c25c84650b521c943a5866904da04848ff90e10c7e14541e282e9026e07ec2b34107817201ac0a481d3020e1004105823703e6188c25c860d0d0e47c43c3878b04ba1d2c33488f711f2172212ec7810e5a4c4a105c1d316ee15540f9860d07461dd438d86670362194c63c41f399a62a0c83087870e3a06c463b41b788ca0a9412e410780d6052405c84f103a612b443f8107069a0d8c1b9855327e240ac7f487511cea09a428f8eb909f2061c82141498172141c0af814910fe12b40e9834d01660b7c229940d11c60df480941498172074c0af834d020f12b427a887f203103d619d8217054a1bac18e406b820e02e414d8cbb00d61c44415855501ea05240db82db0bc213ec0f9861f039a16cc9018ae283e72fa464c8ae1054a0d548ef41b78b6218a40f987a5036e2d1c594831f152906de27e86290e3e181c0db82e108e62a320f9c4fd0c5206e430683a30eea1dcc1fa90490cb616040d98763097506e627e8629083a184c4818bf50b662bb20a4c1490f1e1c040dc8b1d1516197459841b9a3e21e1c3c0874b20ee06e430f863b226a1dac2d9825683732fa41058ae08293114c28392e3095a1c4427e814903e637fc4378361023a05d416f8f031f1609240b2901a829318a428382bb074a1c4408b84b90c1a18ec3bd87750eae1c6c1b086ab03621d8456a411789fa18a420e91f10ec21e1c56b871d036103d61f890cc80d732ec14d80b9022e05240dc82db0bc201ac27d861f039a0cc42d98ae301ea2b020e6cab117d616f436341b98b6218a40dc87a505c207345a386811529073638f8339165a20b454641b989fa18a432281b90c1a06cc25d86e908ca16f425a82a5157906e627e8629083a19d430985bd12062bb20a4c34704be052208bccbb01720fe4283815f26060e3c4378213022e06e459f8b1d0d421c040e641b980d6187c30681b9054a0cc42d98ae31582169c17f41b98c1a06e45e1406b97d23264615806b15c1045e28383f926060e3c437821f0752057c65d829b0c5213f408b87a505c20ffc54a83db08e617540db43ff897213f43148607067206dc8d7906f21e2144c548844b280d0b8627e862916522a2430385bd036e196a08bc4fd0c52141c1fc9303071e21bc109815f19760a6c2d881170c1a06cc0db865b0b7a08662bf8abc836f12e43ca87990e9619a41d181b70a2506ce30684b909fa18a48f891af0f0e144c3a5844b28e20e8a08bc41d067e47c43c0904920ee196c2de91cf1575041e08380b9053632ec0a4889d022e20ac2aa81b3043232745a08bed15ca19448f84219913a08645ad8b592492188c25c860725d5086644e8219054a0b8431184b90c1a18ec3ba86670ca632dc27c83fe85c332d4669927108ca13e432982e104d9086660a8c170c4612e430685e48367114c38881070a0e21bc97184ad08120d840ba82df0492404a08bc1070292227465d8117193a2d046178bed15ca1c042d382a504320bfa08bc0b9020e052444e8cbb0536045c30d81b31692150c59741b3817222743a8861b23e2184c3c387810f161d2c83b8669036612e41d1855527b2112c28994cb0cc906ce621842d1829045e44e8cbb020e21bc08b8b2b03662d6a08bc213022e12e4306848b054a0c7437690b10e961e342ac8653177d122e3068bcf182e413c3c3874b0f41045e6218cd324e230542d381168293193411090cd02920d1c55c907d01610b6e1198b39163a2a2c35082db0915204e27d921c8bc32f8456e85e118fd19d631486750b6641cc57646758cea2fd23ebcb3d163a041458841b983722faa3d2cb2716ae2a4c19c817c883b1074609442d854a0cc465a842d1615186e60b8cd30c3632da0d9cb59165e2a5c0d98b188f4315645b747918b7a13323c7cb3f15c6237c5f585b306c232523b0c62909fa16f432d87930cce1e5438e85b3036247c45ee43fb87f61d823bbc0a511261db62de8a088ecb30cc0528a6a8dd318a483984ba8d4f1ba4353462f8da218bc59446d186760cc419f8a40827716a4152813a897712ec5fb41b9956206e45b0468789de0474343451f8a3e29b20e9c6d103a60cfc50e457984d21e7212ec5792625031e2db80c704b91d465868af10a862b2a395c36b030a06041b183691d5e3cc47fc8fdb019a3f021b0c5b702ba056428383f90c96426c10f83e3075213941da8361082e1102394cee71ed6058c72e47179cae48947b2432186424532381ca611126292a059d2e5226602ca28fc0a51869102e28f85bb08151c06303861316791b9e50e86e716b11ba619f8341141d1b9e30386c88dbb4964924923d14911b465ad833b15091ad63578a6b06762d1a357c341067e2842353cb3f06762982268c4d10cb5)))) (q (q (ReplayFast.packedGroup 6 0x1ac282815f069a00f41af80eb0fc60dfca08825107520c4c0958385094d00f6065806b09de14140af834d061607cc41585c5058627840ae864b08fe08bc42781a7039a097c18993e706fe04ac0c28060800300ec01e80011da63b540938e7c81974cf427780cb00d614149c392e281974cf427784e700d614141ff824f06260dfc0c292e280c3018417980cb0a1e3d5c7a583771e19093e27784e7267a0ffc035850502ba05640af805b1bea20ac2aa89e1049e031c10f83bd232a09dc15c8829075109de035837f069e06040c284a7082a0e9444e926b112a0cc419c8588849f4b949dd81f3010201b403e824f052e060413b8415a0260bcc28580ca87ff01ac282815f0c960d8c1a6941104920e3c9fa43fb8b5e04d421543ef84d245e21f3c25f0c721c5a1e8c3d107963e0a14bc29706fd0f6e21984a6841705dc0b9820b095102ee8a688250e92022c13480ba84171804235820a83ab115400c88bb117e07521e6cf01200e3e9c3668f3c87830f341e0903887330d741bf815506750e5624c849286ef033474643619d2a3d4478a8f6b019a3d7a19dc74306750a2e78a828b1ed63b3400d8f7e862705548f3831286b3142c7ae433f86ba50440c5839325ca0d1c915868f0bea0dda19dc371049e4eec110878486430ecc253431f84ca0bac1ac425b9eba18e47b140418e4616dc020825b0d7610aa0f9c62f0da207ca07dc14301f50b8604882e0860704f40a08eca85270a4c7ec425f84be3dca170c02b06ee04b40b042df8a1201aa16dd29305324fc2160c7970f3d032e7fa8f2d1fae032c75542bf8a8a3b1215cc07100de0c4a149cff71e5e3ab40668fbe850f0b0476a82bf1dc109b67548f2b019a3eea135c2691d31097e77881631cc9032e0668fbc80c31cdc0f38f651dbe3a9438b8f251f6a00ec065933d084201843b88ff51fe63f3c34c83c703d6438a12ec89f203908de22a801915a108ce3a783210e920dcc2bc421d9f8240341358eae84170244195816083ab0f342f641cd8a1a142c7b841b9a36a00aa0dbc4af23ce0f9a072cfaf1d3901860728061082906ce3598f70818f087414980c683632f04090c10516e102ee14380ba822f3c047c481631ce9042e80b85111eed041e1d181210eea15ec39040f5872a2f7205ac60d0ab101ae05a806b01721a9c083810b01ea08cc5078b3d16722cfc30f86070b5241340ea85bd163a154c54540f5817202d4085806b020e1a9c0d981170c3e06c411b81b701ea06e45f58dbf17a106e605c80b500d61a9c083810b0366045c30f81b1046e06dc2a981b915c616f432d879307ea204c62841b98c3e36fc82685bd159906de2298c8103721334062835f052a1c142dc882b296231f42b590de836302e435381070366045c30f81b704160d340d885e101ea0732105c4f10c8a154c9f881b9240630b457180a507d216ac2de821519e21d7a0dccc810f222b720dbc4f10d4e13dc27d80b3184e02947338cf319ea0d341ba837306c6154c71d8e531cda2b74192850f1ce609a42e093731c25045e64c8c7f022e13ec2a9866b15c212241ab8b92836702e43388a5f14b6298430f9202822f326463f8be90c2616a427d81d4821701ac05a810702be045c08587d6822f141c05983f902be192c2d784532266529c16182df281a167406182f10ad6238c64285368217042c283815f069a1a9c08b860d036602946168841178506ce05984f51ccd04ee26f8bc2822f057c64c8be90c2616a432b8b928217057c52f868d1469041e35380b914c632745a085a9020e102462985850215041e5a08c9d0c26298c2d486a702be20fc5f640b5820e01ac08b80b5027606cc0db862f168e41cc2de8553152906de38f86ae83672d5c1a08a18827702d40358107022e02e427e813b036e0d340d98589165106ce25c84fd0c521c7c30392490366284441d8837235e1e1c0d885150a261d2c20084be836f02e408384fd00d6045c05a813b0aa606cc5a394e7152906ce27e86290e3e28443c88a8c827718a45ab8b4507f6119429e40b580d6041c08b80b909fa18a4322813b0972183405a833f067629ac23283990ee618fc15c8576816b01ac105834d020e04ec30680b90972045c27e8629016a10042d781b3106611940db8399114a228439e87730b9106ce30684b909fa18a438f91f1235e06cc3c387810a2a144c14a874b209206440c7863b0c7e196c2e785bd0e26203440886a8816b183425c862909e2406483e80b51cce06e43b281b7179a029452041b9897213f4314871f037203141af829525ee06ca105c64d00d6041c09d860d017212e408b84fd0c52154c10584010e2216bc1f8825d04be11941cc87730c76155441584eb0a39097e47888f315de16f432d87950f321d2c33485c884bb19341f7871107e216bc2ce822d03664a0428e420b8c1a12e427e862927e2082c232871f07321af439e87730a2a144c31d863f0322063c1e7830304ba097c45788b3220d097e3bb88930b56160c2de823f104220748bc425d8eda1c0a105c4f106ba06e43b28aef1cda0d5c5d041b98c1a47c48d787890f0e1e0428a85130d821d2c8248191031e18ec31f865b079e0c0c2c185bd14062b0c406881122f250aa0a4c74b097d04ee08b80b902920cec09d834d03720d7c0d883ef294e0a5422985af105652c4647854909de) (q (ReplayFast.packedGroup 6 0x370a053c00100b602cc067807f0072125c31992750a56029c377846f04d2072410c831706721d6c55740cf80aa072403a831710161ffc0498806810f0a6c3ee407f895a0042033c53f11b1010e9cb81b306f2000401c800b03660a6c14a81e7025607c43e08187019e049c07b81390b8e019c3ae829f079e4a6403f808701f214ac021847f0e6e065c0fd80dc81f3004402b806f0a9e18d407c4087853e4a6422a8019170229446328341014101fe01c800b010e124403f4067a79e0abc156822f00cd07c62e581b283cf0dac0d941dd8eb6095a0d9c12700020624832837e825735746e1816719e9049e00093970e9d023603980710a2d0006284818306e600041b1850706e216342918525011a17349ca818704f902362ca85230a4e10f4229827f09e207940958d9a80030dd4000408ba5321e8c0ee407f849618d2033c20b29c9003612b84b30eb62fa2000c189001a03dc01c8345030e0b5c168800100ce0dcc046864b02c2022c9cb807e811b16bc07b89e102c202742ce406780721ebc0c4800d01ee0d140c382d705a20004108837300ce192c0b0808b00ff07c46e98d09024e3672033c1890f5e4fc40c180f70a0e00ac0b08023013a14244258039056e02e41df84430b7e113c93a80a7110a09a4033400da72e0dcc0008211001a4b941b1827f06e200e41a281832776505c03f81b30056077403a823726fe02320d9c001042200344f093f0801b4e5c0064001800208440d993e3237500069cb85910b3208440d9807728d646ec972852d26ee16442cd8427017a0dc400081a30a661faa000c18303ce062437e8039015a000415783230a0a018405c907d0dc249d4053888503e20fbc1e683c1078640da0d9d397007200341a281b2849705441eb86ff0a9d06ce2cc859101ee141ca7240678192019c12581d303ee0a3436786cb0dc619f418681b305da38b49f78e8680cf0324033824b9ffa07c415f8e5c80cf074c11f400d8312061c0c18373001a0dc4394400d8e9245343ce826900ce07dc006812684930bc43d1822e847f07dc1469119060d08ce20b84f483a705040e9407b80f64262033c79d03ee4534064828d0d9e1a5c033877884230d2c01c40ff8bf603fca72420b8c9613a20e9c137028a3c4a0dbd3091ab506ce818902b0c723ff202ec4351095000602e8000834f116c99d419384061eca07dc6f51889034607d80d10f563da2095cd891a7e341c0668dae81cb093c072412983120caa08ec221237502860c987391e560bbc7dd406b9dde398c0b18f70809b097c8fc403d898644a201cc03d06fa0dcc14d8039023a1f72020c7a702c100e601e83730b8e0df414d93d7023a1c341bc826b03f60dac2ae82df28220a542e185cb050a01ac277864b02be0e3c273859d03e6078418b821304e200e41f38637008201341759113241616a43c486c1285608fc050812902565244474412983ce47dc0d981631ddd037665c8197100604a487180dd10d1065e7b581671cb904a634c86e5100625440948f3c83271ce417682eb1e4104960d3947c816743b4806408d811a0ae41b0403d80d600f483180b281771cec4018f2881670b7c01e811d0166042c05d835d03260dd40ba82410dee03b40e98125032e13ec35a41979e0a05a473c4193807a01ac16f811d0166042c05d835d0c9a0c5423f87290e9e1e74a08832503ee0fc441a819302fe1d24119828d29521b2a0c9c2c30e5207dc8a686c303161de417681290d361a4c36986f90d460a3418f826310a64a6414581970a1e1f542e0937282170dc41bd874e817702cc01e82df023a02ec1b6837502ea1bdc02d80ed113a07cc13b832909f6042c80540ed9ff23f6c7578e6701c707dc1d340bb805a00ac01e811d0e521d3c3ce883506c60d340fb914d046202ec147817f012e1b3c3bc81610d2e03b403340b380d60b7c071835d032602cc1b8833b073204ac19f419386ba066c0ce837502e64ef491582210bea18040db820a816702cc1bf40e385be00f4035944300b604b423580e306e20dec1b4932f05b6114c15d849908b9038e16f819300d6510c096802500b600b40158091007a0b7c08e80e306c60d341248253104a16c40f8938704220a042cb884504950a066938db11a82374c3668d7484230844140845c81c7016c015803d05be04741bf834f01c60b8444e869d04ed0b861af88710e56479c0ee40b3868e02ca161c2c302821f62161cf6b027a3b320c9c17522664e42071c06b08fe0db4071889f113a064c27d827681c70d8c1af8ff91de63cc4395877125321a5442d868b01c50afe1d38ea6857349d405385111e7a3f2c0669006852f46549ec421984322c32140d321083e1a2213bc481106509ae38b941f057e3d92108c64d0bde0b8201ec211007a09ac278806b0a0a1714136c17525c509ae01e817902ea44ca12fc633076251642b78422842300f41bd806b02f205d441584f10c96139c981844907664b8c1c783a907aa17042ce82110845093e132826a839b3fc41368fd482170c5c085845083930a0465192e482170bf428040eba026073408540cb905613c201ec11d007a13d2030c057070a0ea2020ce491db2058c7a5403d819613bc273815900d614142d7882b0b8a10ac16189e1007a087c0e4876f06c6504402082ba807b032c41585c5058616bc27784e70856) (ReplayFast.packedGroup 6 0x61e287850d2001018e0f980628033115400c805b98ce319402d8bd5138200e40c384f314a1061e0c38ad117020d5c4e085bd117a0d0422a861f0b25061e0c3805b23e62f5202dc31500b5061e01c89c0827707144f782052961027e04f813b185d027e4d68c2d013e057c5e18339030e29142d4821703aa0bfc1558b72830f26b46168039013e057c5e183390c960d2c283901d09ce0474560906f185d027e4d68039185a309c278818717860ce40ef809f148a0d2c0e5901c813f0ce484282170b460c7439a809e83bf309c0ef8c28830f13c461389ad007230a4616835d068a0ab48f981b9237a2b045228341030e40740efc4fb185d061e0c38565043907566168607185504ee61484fb184e057c09d41cd8c3e48fc9329134834b25a44aa8953020a2592072c2af0349019602a806501421ffa032c0e506f60732025c0650095072e0bc800e8393088c43a406380c60cba0ddc60725d906de0da89690cf226a20dac06913020d544a941b383e6018a077c5b101dd069e1b284e1006906960dd829e810b1a945e9405d810a265a001c00300b903fe00180fe801f000c00740c78006031a0ccc003072902560018094832f000c4d1418980061f8a03bc00300ed060e001884a82d3000c417415b800609ca0a9c0030685053e00182cc828b000ca7241438006133a058c003016104fe00184248263000c5fd412b80060efa094c0032939049e00193ce823b000c9fb411b80064f2a089c00305450406001849e81f3000c24840ef8006427206ec0030b39033e00186028167272c024c049138d02be4a7906112fd023642a89da810b260c08289b680d30d4c30a40678c3e18ac4c8406586720d0451f4063911624fc199893a809f46d42a8404b98260cd4540404186ba0d140ad80408093261408289988087184430389c6807f07fc14b40298666046a009c1450605001e1a38240800b103c0a740038086000c003815309ae4f9c1f083088007004c0028003071a165a009c0051bf6001c001803f0052381c024811f26960adc0098d3f00961afc0334049800a381c0018dfb0792001c01f8d2508ea04fc08e804f19e610146f885cb06f6366c032932701a6231c4e38a5509921d9c23f8001022605cc1714029800a37ec001802919e60124692934b07e2016c0348063015d01a62f885fd0a1212a2024c005005233cc001804900c710142e28df0809300146fd800308ea00a467980070be217f460d89ab015e05a46e0800102e612a2014c003000a37ec1e48007007e494c9c3802904620a6c68380631a4a366c024813f225207dc033c37b1b5d013e9c88007800e010e037807309ae019a003c0051ab602140218003071a12b49bf91e708fe013c067808907c21f1400291e71256381c6f8800300d202340038405016633ca067c003000a24ac70383cb007e148c293813102a205540a58d251b5e34fc07781fb03320bbc0e54069811a000c2908069136d02369bf80ce809f0014001838d0b2e010c046800523ce24ac703937f009e033e9c28100811b001402191e71256381c291852100060f2c9bf838d0be217f42fb85e918de31a4441855b034a0adc46380051ab602144e380cf0201013e29085231385010e001838d000a013c21784010a46148404680432636356c6fd80850286143470184391bd2037423a92ff1a490376002800303be172c0fc8d9a809f023402780dc80d30e444f6404f800a148c290808d00864c6c6ad8dfb0a1a380c21c80030be217f402784b308ea1d6c1c88d25297e3232027c003000a148c290808d00864c6c6ad8dfb0a1a380c21c8de90702013c0a18085079600fc2e58d9b03f201a438786fb072e03e423f84c90aae0eb207cc08d000a148c29080432636356c6fd850d1c0610e462581830851037600285230a42010c98d8d5b1bf6143470184391bd2013c0a1808500060f2c01f85f10bfa047405785cb08ea1d6c2558d9b1a4a07d40fc907f1ae60adc067d33701f1023604680051c0d02360028003071a02342e287c4811b1714002931b0d8a033c29185210a4a356c6fd8df1010a050c046939507b2437c23f820d26f6362406e81d4811b001400184550032356c6fd81431bd2023426387270e0e4e32046c0050006101467982750851019e0da808d00ae015402980050a46381c6c48de90852019a08ec5210a464caa080c005252606da002c0050202023402b802300a201c4001838d0bfe1634293812906f60df41ba8039053e4f7c3b3934704f90016080806f00e604ac002810102560474093412b811a015c02a80530be217f429085230a8e1c5417188dd11a2235446c85571c1229c2094c1010a42148c3e387c30f761ef40938607237e18842ab84b125d50476080806f00da01c403985950bfe0004094811c824f06d4046805700a6148429187b50f861eec3de855703d1047627185d682030e3c27740f9800600fc6ad85d31b5d03760f681eb1b19033e00183c7079237ba059d3870929029e104829e810f444c3429114801f060c007404388aa006410d400f8086000401c8091001e0ab40c4815702521fec8da93f1023a505c036826f272e0a9a007c043272e00040078087014d003e94a8201270a01bc282800e814f061c0c480010072002c1bf929f20ca0c4405980cf034e01fc2829443014e04046938d5d02ca))) (q (q (ReplayFast.packedGroup 6 0xd741f082ad00160a0c1488155040e015400480e909aa203c03742159ff6059c72f42118f0e1e548d6420d80720482105ce2b1c52142c71740c3818a030c1174165922e082c0b28e951ea2099c7af420b9dba3b6c1338e7e840b08141ae91c905660ad40a9939081af034406b829302ce1fcc7288e2b1c22106472642058442534209cc5af085503d607a841a822300641be800f053604441b987dd0b964e1422e411189de057c01c864b02b20dcc1bc836b052a0a6c1be8139024e06ac08880dc809301247be870b1f01017602e89ba84072bc427c8ae483ff269419b89f883f30c144c485bd1322181c34184c483cf0d4c155862b0905005e1dc801727b9048618281f912e625fc27d81ff12fa079c262871f12e204844bf90f1038225e20ffc97d0f2625fc0fc897309f6193c4b741f983ce25fc0af83ba808f26a44ca804713ed067e236838a810f021c4304107820e07e20a1c60d033d03e607c844680ef050c03b41f99302264c19b893c820f041c19c8410820f287c1a08b6c817702ec0834095a37602520efc2870b4906c6206888f140d050630f83550a32528a000c001048504f62f785f90951041e7e280bb1e6a0bbc7fe40f19e3a3e9c2428fa481cf35742868e0481272264442402993e2039c4ef4015802a272c23f84ad0f9a1f2425c86230af616a409f894f13be1adc277829b020e43dc82591811fd205041e286f2802b272c23086070972188c85681bb0f0e1e0438e87250e961cb423c84770c7e4c4c09e83cb03f6277c0af89a9012600a43488261060e0054078848d0dbe18b41d540298c0e42b43c38643057a161c014413f82be2142091c89b13a904862de81a4809f055c02740e78072214432680e70242088408d412181ce14a426c84ef0499039e07381230722118c090861703621ccc39887350e9a1c743c5879b027e11ec162856d13f906c6a118122827f118c30c4123807226ea090c03912fd044e2849352821f0374207812281cf00e44e540df86ba037c01c4085834a02140738abc810b2ad40428ab109fa2afa073c0e7156a2aec30381df056e021455884b90c46201440085150a2606340c781910896043c3c387810e4a1d2c824863f074607ec1e7936b001e2afc481865f15660bb41fc848f0881043e0c68abb0c0e077c04291e5237e1b249248aad156e2804196829b098201fa073cab51576181c0ef808515621d0439f874b0cce0e8c8df86c90aaa039c55b4085957a021455a40e7a3fa2802042c085157d02ae3188894810b2aec30f8085156636fc557408588ce192c55d861f0a060fe46e6889502ba05640d2803915320b9c55b85ad01ba2abc25084bd105202a40e48555140216a40dd405b8032043c073404d809a3da47b3850b1ed901066108c250082307c611860700b618840d8808509f64802020c0ab184630840fc8c250c66002c0908bc1055a04fc0908bc10c66044c234846b008107e66108c2503f206c60af81b083f3021460c8c210c0e14bc61240ab807226aa042cc5d010a26fc62e81ff159e2dfc1ab8c5918b602ac2a681f90f26293c33386c883ff26fc8f9803883f313cc01c89be802f0ee400b40d390723d840698e3c820f181c08341eb895a1172011c02303d5072601181c8834f008c0d3404f8046013a020c023008101fe011807e83eb008c21141d180460742008c023002107ce011845a82d3008c0b441f180461ea20edc0230fa1035601180d482a7008c0a941cf804609420e5c023064d071601183ea8367008c1f141a180460f4a095c0230255061e01183b682f7008c153410980460422092c023075102c601183a08153008c1cf408980460e7203ec023071101ce01190e680e3008c1c1406f80460dba036c02306cd0196011829c80af008c1b24035804600d202ac0230111014e3978fe280a31cbc7f3404d830e07148024049809240b428890288093143417c4027a04e21947bf40259ec207c47ad402380da009c024805500a200e401189050172013442e88fb0c5616e422a8607020a2234113835d055a0d148e4881506021f9a011c06d06ea01b41bd806d06da009c037804900da00e4012802300fa014c19c834100ca46f402b816080cb009c3f687db0fea1f7c3e9861f02be0d5c8fa87e480a7014c028837d00c901be0e5804880db0124054806d00de01c403985d706ba003ca0840a98a0e015e02b805101470fe422440278152009c1ad8006804f1fc40368023211a014405482271046015c01389370b7a0d740af88f510da0d5c05880a3296e198c46f40b18092015472580a50e2222d2054c93710da229c082892c8147208c48e81cf10d9022e10a840a80fb015402894de80931f1c3dc80490f7a1f3c1d7815f0f6e13ec3aa40498f9e0ebc3e1817b0c0e1ed4481815f0f6d00862d480210349005e00b82f502964f9c9194017a4664f9c23585f90bd648cc86882030c6651646e6807d02aa05440f9844124261d141b281db0116171c0d084410b1e14ec27680390162069418281250152019c00b840d036601246df87e10042028a00bc5bd06ba1a3c1968017128226bc82689b8802f005c3fb83570ad107ce2e29232816f02dc4f941f18a1e0d620f6c6590ca507ae005839d019d07a67ee8fd90a1a3d5a087c75b021d079e01c897a83bf00e40d241d59036253a0e2c5112011) (ReplayFast.packedGroup 6 0x55c8da815f01be13bc2b8817b03ea4fc41bf90650215052600c84ef08b903be2d680ee812b192c04a412d868e04b20a0c34500050156107805482230ff40cf400987d216f4330879307ea136c2ee85d9001102de2fd816880430cdc01040af815e27f203fc00b002e1414325843f03420b24157810080cb05c40328efb0a1a3b22027c36b06fa0a540888373003202dc27a807f0b96142422e802707ba0b1c02781b6816f0a6c0a481130292044414a81a505360a14277815f00b23734428840d03aa06c40a080b682930dcc088837d00b601fc0af84ee828f2024784413b802e016a09bc7fd026e21341aa8872826f1ff41ab8351115504b61be820482472aac27e8a9e815702ac029411f866e212208ac61f0c8a1184902941b05d21da2053cf331ff60bb4807405b82462144053829b060a13f43148059022a06941aa85bd21761e6433487930cce11fc20681c302420d2c02d80b30bbe11f48c6807f023e130402e411f80da04144f641159976029e08a894b00b206c402c8115060a27ec27e80a7132104561828059081a07540d8860722e21e0408f8021052a045208fc01506090456824860709fa041448190f1247e26244c7834f0c0a018a02fc5d123d9016618289a91332016409184fd00be269c30882110e4a41ec1d291af20d6112c6df86db133901664d28999134e017c6df899d0c9618446e6850320c6225427a85af00b2114c49f85a9023e43640ad81b680b326944d380591342168414d811e80b3187c4d389991b7e267432586070b6e016408d821f026e084427b812d022904de36c81230a0604b64148124823f26643ad861f134e14c40dd4115824612e427e84010c3e269c30387b10f5a26641cd8b690292084206accbb036d02de18a899103fe02da061c9d11932326c0618be90672079c5c940c38072326406187930cce46fc92d8c8d0692297a061cc9b0eb247cc57040ab814a2de2020cb5d179e2f345e58041179218ac43b887b0156027c5e384b909fa265c2d0860f2366063c0c881bb235e15842b191070a2502ae5e5804117922f3c5e6850901862f145e3860f0c56075c173845f0155030e6e680d480832f2c5e780410aaa15ac2b988950c16021414a812c80832f3408a8a330b522f3c3038bc7023e22542dc8041178a467c26240418082002c9d981bd0b5a14d408a864b07f2037428380c300c2028a096c35f0c81047e2d68bc7179a181c5e79233013e240c5e2811f06ae018c042411f979e027c5e384fd179a045451985a90c0e497208ac04123fa2f3c08a856b112901065e38b1b05fa2f3c5e6862b023e28cc83087870e96157c020411f96360bf40208bcf179a181c3158dbf0abe2f14691864b07f20d5c08e8084822b221c8fe8413010901c60ec8070821f043c79e831b1e81043e0879043090e40e2087c31b207500564fe801513f501561f2815500a9043622b844480a7289c518810d1446043c5128115023e28bc6e68a2b020e014c878411f822a287c0868a23021e28943258a3109ee0fe46e68a2b127a041c313803902fa002c4ff81a10daa005c1af82af0202526a08ac10f02be2892029d0b700a5043e5108a3109f628bc8db861f145904365188a2f021a289438f8a2c821b11fc5188a2314420fe451784fd0c52184425991af0422144c392844b20f6141c8c84053a4b249245164051972e13e45d14025804a01442868052811716ac04540ef8a6e14ec2b8838681db07248dd40d98e9e0d8c8a640a786a64fa482f8672812b142497483b308ce008e0ae8022810316bc04083d907be015c1c5842b03920252028c0511ec101de7b081671ca9018e0cb82c9076a0492023c647256e0d5c5af40178a12036401c836d06ea05cc1be819d008e0c1400b90b900ee190465d94b103fa4eec0ea80a70329011e1be817306ea0db406c8063002e00e40d2820d057620ac41483a50aaa013c0db840d008e019c2de90bb24d61e4c0e18894808f2444023406382e6005c06c820d00720dec1b6837506fa018c0d280ed02be08148da84f103ca02ec4ca899303f224f2076c1a5036e0174206861322d61e0411d9049135243744c04063841a0dec1b6837506fa067485c8077197603149dd813b023e077c278806301d90366284837b06ea05cc0cd814d050617d43008817095101ee176813700f50356173889480e304b406a827f0936128c1148070814f214427d87e880db2ecc5da8bb10c3e181c0368b9b240213ec5d2406d976a01b40af8b6680db01b42be898d067200e41a58bb102822a94094904680db01b45c8867b154a0a541af8077834218140cb406d97662e945da898d09fa18a442f88631762181c25c8211235e144c8d9874b021a036431d863f079e07ec01c82b726d5019622581710a1e142c76540578b7e0372004c5ab20a1000e001837b029a0aa2001c00306ba2572001c00900060044188830f03e613d2003c311061e0152001c00306ba429a001c35d009e0024001817302f20c82001c35d045a08ac036859b009e0b540018065253e029a001c31101060024156864d05520a7c0a38115000e015c0d1818300060f6a02bc5c10b8a020c02b80ef27be4e3c9ee40078b82193403b85c50b96001c34781c727be02a4116810e81d3080c27e9284814f116402a406f841e029a004c35d009e00240a884068013)) (q (ReplayFast.packedGroup 6 0x5640568601055e13d40584013894e153c31a4011801e062c1b4800f03160d7c02780c9003200e415b80110c96057400a87bf09ce4e14068802503d217140c1823303561dbc94c80d703de01dc2868f5504b6004a008c0f7001e013c00c8161013a026c01e938509de004201ed385027a015c0c180cb08b9005607b8059270a003c0c5834f003200e4a60818724d2129c9638015223610cc0494015809e003c0c5835f007204cc0ae864b09ce016c0f1801505e2060c2224015809e035c39b80d1001e062c1af80c9003200e415b82310b6201f41c2803d002a00ec10c405b80ae01bc1ec939d035647542ba405982ba192c007818b06be013c064801900720adc9c280d10022139c02c85c500ae134c02681ab01ae07dc118828f0d9e1b8c183830d081204140ee4059809e003c9c2801109ce03440ae864b03160d7c064801900720adc02c8183046606ac118876f25321cdc06b81ef007a030c00a84b710320a2201ec4030079016600793850022139c2224055807216c41af8540808f01c41fb85990b36088c06a81f506f601cc14181f10c020b52022c0fb015602940858a84807700ec0424043a26613c201dcb0b09ba2a9a014c07b0ef1008e06184fd0a35008627d84fe803f0b04035401d977e13f45ca4013861a1b9439b9367002614347a68e8f1eb20334787401581ae07bc0688015003e143410a401581921cdc18686e526ce004c2868f5900f20f442658e3680273f1c79b8fe1019a3ad2006c0d31c7a395472f818f047d001600284f48013127424d81110011001628380048013192c2728022800b000c01c800500fe192c002815908ce0fcc225800d0102015c2aa8019009e0574001803908fe057c15b80090026009404a9133018220a40d3858b0c3a061400381c901da068c024837f009a078418b8087065a01ec0a385110be5004e9c291e726fe015412480d5021203941de931e801b013c41540058012112c05c84ad000a013c0124005850a20ac225800901720014142801501b612b4075815f000600e41f9864b0aaa015c0c98213003a01241b4804d002600a419c800d004100a607a841b047a13f40e68bbb18261df410c402183ee0adc0018339068219b414786cf0dc6426418686250cfe06ec69185a114a60424605401d808e021c19c808504ca3d3c2878fcc802b000c01c83f306be0dfc18885af018e1d1c4ad80bf25ca073c09c4005a94e0024256844b01720dc4026801306e60d8c02480d502be000c1f984010c96011c00292d7000600e41f9864b02ba092402b882a800b112c0248317065a021c924878b0d3e04dc0f0804d004a07dc06d8039056e0e4c00a8065000a092401d801b0a1e015c8fb8f18802b0cb408182d702d605bc28782351f51004e0e9934b00250026225850704d900167f5902d1e7e40243f78f028007000c206800313f2000c4fe8305000a274c0af89dd09f600542778993009e253408990b9137206940348008800b000c4fe8993060a005425c80050f2a1c943a580b50242057c8f989dd09de01a423891ff13720e9412c4005809e000c00289fc802b000c096840c8007000c02d80150f060074061860702be19dc90089cc803b000c02d804f002a0c140108005800a0072010c00300b600541828043120600840af898880431e4c333920b060a00543c986670f2a1d2c39284fd0006016c09689431296017c08a4003802a000c010830500ce36fc059402180060054033830509f6008409091f3034a16f4268402180060054033830509f6480a002c5bd02b5000e00b802102be26240018121002a04b44ed894720c20cf43c387810dae1d2c824804502860bdc86e89d9035e15540d285ad0a720b74002895a80070054315835d009e47cc1a289db00d20dfc3038d230005008600a807100b2023401481d500fe0082014c50500e2016402780150b6203548dc81b300ba01b404580af020a00a44c740af802a27cc25289ec8117130427a406d869e06d409494ae80bb119c325800b0c6621640e282b102ba04741de402980b20054082860700e24484252805d098201b200ac13f011627dc428812d002a02bca598028815f013c1a281410d1e238c1374015802a0c12045c9fb011627c418283191395022e0788157015e1e24038804f0116056e85c81a4811704fc2778757129e27ec31089df009e16ec04589bb105644fc12c41578b5a03c44a785a913f61884303813f13be002c18290ad0f0e1c743a5844d139503c60968850802b00544ea409f814a08d4078809e81ff01c407f814501ee0a0a0aac209035901e603c8f6282a70fe406e413b8c3e51e2096c0d509e608841ae812d02ae46d414c8ab902a64a4a06ac34b01a904ae07b874e81ab0d1c0384073833a066c2d8804f00e20d2c1fb828303ea180415880d50ea64f6403e83d900e60e2a06ac07106960a0c15882d9009e16c48dc82470255011e18b875b008e1022067c4f109ca192c067407181aa013c03840d58072083402c8333081901c601c840d00720164038820d0c260a9402c8067023e0b9406a881a80e308340aa8039132a04ec309805900b607b40d280c503820d7c3208071087d055601c850900b505467838f1f0a1a3c6a085c1051481000e1a28003009e0bec1b4863d2362155405e40df80720d1415691b1009e050405e806f0136) (ReplayFast.packedGroup 6 0x18001025a00041ae80de8003001400b8071001e0004003864b001600240d982af06e2003405681a30021003683180f28013000400583e1000e01c4004801700024e1400384e7001600140ae864b00e2003c06a804f06c6060c0c5800d06e20922006c2792961002e00084ad002e0004003801900e2003c0278013026a006c9c284e5000a0d8c006864b01aa002c2208499224a01840a792e507f60052005c0170002001c038800f009e004c09a864b00160abc0cc844080374edc0f54013800a0d8c0038001096201c400b800f00320354196804f0aaa0f9400981b3004e006c18b808703c2181c2f985db023e04ea00dc2af0c96002c112827b0862062402b8155211203bc2ba401380020f940028363001a005c003815d0c9601c400780d509ce4e1402b8249293600260a586b929220022006c3710009001e0028371000a00040098017001e003400c80d5009e0d8c277938526fe1c24013885727761f54394850f000e38ec3bc80e302fe1d22009c4ad00010036277800501aa505c027800d06e2004c07e817f0302058404e809b030636c46848dd319ea038c6ce4013802e0014007847f00260d8c0c54013802e013c03882b7012e058407b80d90f3a00a4394400d80020f8400280d500e2005c00785b509aa03cc1888363087e00e40c54007809e005c3ce8071056e11fc03d80d88003005c0078019000a03540008007012e05fc972816101ee003400980e1087613bc42b8117021e22b401180210811004e00b800f00020522006c4a708760522003c001005600b400b800f000e209404e8445002e003c000802b005a001c412809b013a00640c1804301ce37f2003c363000900060028363002e003c000864b000a0354006800703160264008c5c102a5001e03880052696001c00982cb0021004e00287cb00e1001e0bf804f000e4bdc13f815d000a0354031887c8023003400b85c5269605fc027800710620494038800f000217d40089389010606a41da854a8023013c0bf800710620682003c00709ce4d2c0068071002e003c000815d02b2192c00280d5002209240c14011825e061c8ee4007a696005c0bf800501aa0034a0b8071001e0064027914d0e9206cc3568269055e20c4003400d802e003c006817f25c5003600c804f002e01c40078025000a0dc402681f70092035415b818b25ca0034032801b0416058c7888f130a163c5a006c017000a0354038800f00321174273864b0002026402b800b05ae4ecc00b800f000a0354a0684f48003005c00c800501aa0cb4027807100160adc006817f030a4b941b880c5000211740128049009a021c18b81e124921e043c590770d3e004408182d702de08d427a940d02a2091403d847f0c11004600c804f002e00940028371009a07dc06a81e108ba139c0ae864b065a01c415b80650492006c02b820b105602940284001802e001406a8019001a05fc0c280c500e20dc4972815d0c96013c00585c10b8a10ec01c8453016e4f7400982d7026202ec00086ad013e014a006c00506c601c4027801727a2004415792e30316001c027800501aa01c41b893d102ba192c03a84e703064d2c1244007802e01c40c5800501aa505c325832d009e002c15b8085043200ec924878120ee00f40f085e32266028c22b845900a2040400380a502460032008c1b325c6139c0ae864b000a03541178182800b005c00e8005270e4cec007801125c60802008c01d000a4fc499d804f0b6201c48dc801700aa00fc007801904724e1c048800b0022059412e845d036603a4016808901f1004600b801d000a4cec9c3800f25c613c2002c01d002e001427a874e800b001400b8181030a0042002c04f002e0dfc038801d005e001407b89e2800b1d3c27884e70c96060c002801e805f005c027807106fe0c4404d8031006600bc0d1811903b500c604d8017003a003c018802d09ea500a018c125006a13c4095401d802e01c402785af07da0dfc94f831103e600640078239003a06e401680410136051441280f7006e023c018404187da005c038804f001e006494f837f062207cc11c811a806313bc451401d802e01c402783ed001e006494f837f062207cc11c811b009e005c1f6837f00e2003c1f9815900324a7c18881f3047202f49f3845d09ca02041678006802f05d40bc913300e2013c9c880170b6203543b794d1037e1664023803105a603fa00bd391002e12b405c8179031a00740838a530096041431580410682181c51a825509fa46ca020c04517d613f425c8e76803b05e40bb801701724e440b9837b00821b7402283751cd2395c7308e2705da0072022c0fb008a0294540404180e20dec0c687810f1641dc34f816b02da040c1ba82830542016405291c5008101660c6817902ee005c038878b0d3e05ac081837b06ea0b640b980530142029c0fe80310ff10146020803d03c219bc2f18a9a807b1bc48f08052806300c40ac83752722013c038803d039500c60bc803106ea0dec038814d0b3d00f60fa817902ea0ff408640318b5a192c0938071007a00c4a01819d0336074405484f4807b01c40058125033a066c0de81d1276500e604b8249003206140bf92e50016170421b843b01ba02dc15d85ef0bf2192c05680cf095e4a643618dd301761ac402840158072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27984 : (runProg 6 (evenMask 217) (s27984,get4 s27984 0) p27984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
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
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h56 h64 h77 h78 h79 h91 h96 h103 h106 h120 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have good : Claims4 f s27984 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4197,Z7718,(R u1 Z4 1)⟩,⟨(R u68 Z1004 68),Z5059,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,(R (R Z5570 u112 112) u126 126),Z1924,Z1924⟩,⟨(R u121 Z2944 121),Z6682,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z170 68),Z4386,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1180 u119 119),(R (R Z5190 u124 124) u126 126),(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z2194,(R Z5794 u126 126),Z2194,Z2194⟩,⟨Z3385,Z6902,Z3385,Z3385⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z4670 u112 112) u127 127),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1404,(R Z5301 u126 126),Z1404,Z1404⟩,⟨(R (R Z2423 u15 15) u39 39),Z6058,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3633,(R Z7163 u46 46),Z3633,Z3633⟩⟩,⟨⟨(R u79 (R u77 Z743 77) 79),(R (R Z4799 u78 78) u91 91),(R u79 (R u77 Z743 77) 79),(R u79 (R u77 Z743 77) 79)⟩,⟨(R u1 Z1663 1),(R (R (R Z5466 u91 91) u106 106) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2728 53),Z6418,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3873,Z7458,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4247 u126 126),(R Z7772 u46 46),(R u65 Z23 65)⟩,⟨(R u117 Z1058 117),(R (R Z5092 u91 91) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1968,(R (R Z5669 u106 106) u124 124),Z1968,Z1968⟩,⟨(R u57 Z3001 57),Z6745,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z242,(R Z4413 u126 126),Z242,Z242⟩,⟨Z1235,(R Z5214 u91 91),Z1235,Z1235⟩,⟨Z2232,(R (R Z5821 u112 112) u126 126),Z2232,Z2232⟩,⟨Z3458,Z6977,Z3458,Z3458⟩⟩,⟨⟨Z493,(R Z4706 u127 127),Z493,Z493⟩,⟨(R u77 Z1476 77),(R Z5333 u112 112),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6150,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3713,Z7217,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z840 65),(R Z4820 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1763 u106 106),(R (R Z5486 u91 91) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2758 53),Z6494,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨(R Z3986 u78 78),(R Z7527 u46 46),(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4306 u126 126),(R Z7838 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1101,(R Z5113 u126 126),Z1101,Z1101⟩,⟨(R (R u103 Z2024 103) u119 119),(R (R Z5705 u124 124) u126 126),(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R Z3078 u64 64),Z6794,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),(R (R Z4564 u106 106) u112 112),(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1300,Z5249,Z1300,Z1300⟩,⟨Z2258,(R (R (R Z5851 u112 112) u124 124) u127 127),Z2258,Z2258⟩,⟨Z3531,Z7048,Z3531,Z3531⟩⟩,⟨⟨(R u4 Z563 4),(R Z4756 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1520,(R Z5389 u127 127),Z1520,Z1520⟩,⟨Z2634,(R Z6220 u46 46),Z2634,Z2634⟩,⟨Z3760,(R Z7287 u46 46),Z3760,Z3760⟩⟩,⟨⟨Z905,(R (R (R Z4861 u78 78) u106 106) u112 112),Z905,Z905⟩,⟨(R u4 Z1825 4),(R Z5522 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u128 (R u120 Z2899 120) 128),(R Z6554 u46 46),(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩,⟨(R (R Z4039 u78 78) u124 124),(R Z7593 u46 46),(R (R Z4039 u78 78) u124 124),(R (R Z4039 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4346 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1128,(R Z5163 u126 126),Z1128,Z1128⟩,⟨(R u57 Z2086 57),(R (R Z5769 u106 106) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3235 u64 64),Z6839,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4618 u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1339,(R Z5282 u124 124),Z1339,Z1339⟩,⟨(R (R Z2320 u13 13) u46 46),Z5978,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3582,Z7119,Z3582,Z3582⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R Z4778 u78 78),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨(R u79 Z1593 79),(R Z5422 u91 91),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2680,Z6342,Z2680,Z2680⟩,⟨Z3806,Z7431,Z3806,Z3806⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4883 u78 78) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1862 68),Z5551,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2928 57),Z6618,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z4142,Z7664,Z4142,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4214 u106 106),Z7724,(R u1 Z10 1)⟩,⟨(R u68 Z1012 68),(R Z5071 u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1948 u46 46),(R Z5575 u126 126),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2948 57),Z6702,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4394 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1205 u56 56),Z5194,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2210,(R (R Z5801 u112 112) u127 127),Z2210,Z2210⟩,⟨Z3412,Z6934,Z3412,Z3412⟩⟩,⟨⟨Z453,(R Z4682 u124 124),Z453,Z453⟩,⟨Z1418,(R (R Z5310 u124 124) u126 126),Z1418,Z1418⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z6088 u46 46),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3644,Z7190,Z3644,Z3644⟩⟩,⟨⟨(R u79 (R u77 Z747 77) 79),(R (R Z4805 u78 78) u91 91),(R u79 (R u77 Z747 77) 79),(R u79 (R u77 Z747 77) 79)⟩,⟨(R u65 Z1700 65),(R (R (R Z5471 u91 91) u106 106) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2735 53),(R Z6434 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3877,(R Z7479 u46 46),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4251 u127 127),Z7784,(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),(R Z5096 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1972,(R Z5673 u112 112),Z1972,Z1972⟩,⟨(R u57 Z3011 57),Z6758,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z250,(R Z4418 u127 127),Z250,Z250⟩,⟨(R u57 Z1245 57),(R (R Z5220 u91 91) u126 126),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2238,(R Z5826 u126 126),Z2238,Z2238⟩,⟨Z3472,Z6992,Z3472,Z3472⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4722 u124 124) u126 126),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u77 Z1490 77),(R Z5338 u126 126),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2560,Z6162,Z2560,Z2560⟩,⟨Z3727,(R Z7244 u46 46),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4825 u78 78) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u39 39),(R (R (R Z5491 u91 91) u112 112) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2762 53),Z6506,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨(R (R Z3990 u78 78) u91 91),Z7558,(R (R Z3990 u78 78) u91 91),(R (R Z3990 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4312 u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1110,(R Z5135 u124 124),Z1110,Z1110⟩,⟨(R (R u103 Z2029 103) u119 119),(R (R Z5754 u106 106) u112 112),(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6808,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4582 u106 106) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1311,(R Z5256 u126 126),Z1311,Z1311⟩,⟨Z2266,(R (R Z5861 u124 124) u127 127),Z2266,Z2266⟩,⟨Z3540,Z7076,Z3540,Z3540⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4761 u78 78) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1531,(R Z5396 u127 127),Z1531,Z1531⟩,⟨Z2649,Z6298,Z2649,Z2649⟩,⟨Z3776,Z7412,Z3776,Z3776⟩⟩,⟨⟨Z914,(R (R (R Z4866 u78 78) u106 106) u126 126),Z914,Z914⟩,⟨(R u4 Z1833 4),Z5526,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2904 120),Z6578,(R u120 Z2904 120),(R u120 Z2904 120)⟩,⟨(R (R Z4045 u78 78) u127 127),(R Z7619 u46 46),(R (R Z4045 u78 78) u127 127),(R (R Z4045 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4361 u91 91) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1137,(R Z5169 u124 124),Z1137,Z1137⟩,⟨(R u121 Z2123 121),(R (R Z5776 u106 106) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3337,Z6845,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z378 68),Z4625,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1344,Z5286,Z1344,Z1344⟩,⟨(R u77 Z2336 77),Z5998,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3589,Z7125,Z3589,Z3589⟩⟩,⟨⟨Z669,(R (R Z4783 u78 78) u127 127),Z669,Z669⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5426 u91 91),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R Z2692 u56 56),Z6362,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3835,Z7439,Z3835,Z3835⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),(R Z5556 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2932 121),(R Z6638 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z4166,(R Z7678 u46 46),Z4166,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4223,(R Z7750 u46 46),(R u1 Z14 1)⟩,⟨Z1018,Z5080,Z1018,Z1018⟩,⟨Z1954,(R Z5580 u127 127),Z1954,Z1954⟩,⟨(R u57 Z2952 57),Z6726,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z4398,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨(R u96 Z1210 96),Z5203,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2216,(R Z5806 u127 127),Z2216,Z2216⟩,⟨Z3418,Z6940,Z3418,Z3418⟩⟩,⟨⟨Z464,(R Z4689 u127 127),Z464,Z464⟩,⟨(R u96 Z1432 96),(R Z5318 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2472,Z6118,Z2472,Z2472⟩,⟨Z3675,Z7196,Z3675,Z3675⟩⟩,⟨⟨Z773,(R (R (R Z4810 u78 78) u91 91) u124 124),Z773,Z773⟩,⟨Z1729,(R Z5475 u91 91),Z1729,Z1729⟩,⟨(R u117 Z2741 117),Z6462,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3881,Z7501,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4266,(R Z7792 u46 46),(R u65 Z32 65)⟩,⟨Z1076,(R (R Z5101 u91 91) u127 127),Z1076,Z1076⟩,⟨Z1976,(R Z5680 u112 112),Z1976,Z1976⟩,⟨(R u57 Z3015 57),Z6781,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4506 u126 126),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1271 121),Z5226,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,(R Z5831 u127 127),Z2242,Z2242⟩,⟨Z3491,Z6998,Z3491,Z3491⟩⟩,⟨⟨Z546,(R (R Z4726 u124 124) u127 127),Z546,Z546⟩,⟨Z1506,(R Z5373 u106 106),Z1506,Z1506⟩,⟨Z2585,Z6190,Z2585,Z2585⟩,⟨Z3737,(R Z7253 u46 46),Z3737,Z3737⟩⟩,⟨⟨Z875,(R (R Z4842 u78 78) u112 112),Z875,Z875⟩,⟨Z1799,(R (R Z5496 u91 91) u124 124),Z1799,Z1799⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6520 u46 46),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,⟨(R Z3995 u78 78),(R Z7574 u46 46),(R Z3995 u78 78),(R Z3995 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4330 u91 91) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1116,(R (R Z5150 u106 106) u112 112),Z1116,Z1116⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z5759 u106 106) u126 126),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R Z3180 u64 64),Z6824,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4596 u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1326,(R (R Z5270 u106 106) u112 112),Z1326,Z1326⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R Z5868 u126 126) u127 127),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3548,Z7080,Z3548,Z3548⟩⟩,⟨⟨(R u68 Z587 68),(R Z4768 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1564,(R (R Z5402 u112 112) u127 127),Z1564,Z1564⟩,⟨Z2663,Z6314,Z2663,Z2663⟩,⟨Z3784,(R Z7419 u46 46),Z3784,Z3784⟩⟩,⟨⟨Z938,(R (R Z4873 u78 78) u124 124),Z938,Z938⟩,⟨(R u4 Z1838 4),(R Z5542 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2916 57),(R Z6586 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z4122,(R Z7639 u46 46),Z4122,Z4122⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4366 u91 91) u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1156,(R (R Z5175 u112 112) u124 124),Z1156,Z1156⟩,⟨Z2138,(R (R Z5781 u106 106) u126 126),Z2138,Z2138⟩,⟨Z3353,Z6861,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z395 1),(R Z4641 u126 126),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1352,(R Z5291 u127 127),Z1352,Z1352⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),(R Z6013 u46 46),(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3595,Z7132,Z3595,Z3595⟩⟩,⟨⟨(R Z678 u46 46),(R Z4790 u78 78),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5444 u91 91) u106 106),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u120 Z2704 120),Z6382,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3854,Z7447,Z3854,Z3854⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4893 u78 78) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),Z5560,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2936 121),(R Z6658 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R Z4184 u126 126),Z7688,(R Z4184 u126 126),(R Z4184 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4241 u124 124),(R Z7759 u46 46),(R u1 Z18 1)⟩,⟨(R u53 Z1038 53),(R Z5085 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1963,(R Z5663 u106 106),Z1963,Z1963⟩,⟨(R u57 Z2956 57),Z6738,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4403,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1222 96),(R Z5208 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2223,(R (R Z5814 u124 124) u126 126),Z2223,Z2223⟩,⟨Z3427,Z6961,Z3427,Z3427⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4702 u126 126),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1470 u13 13),(R (R Z5326 u91 91) u127 127),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6134,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3707,Z7200,Z3707,Z3707⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4816 u78 78) u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1744,(R (R Z5481 u91 91) u112 112),Z1744,Z1744⟩,⟨(R u117 Z2750 117),Z6474,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3885,Z7512,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4282,(R Z7823 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,(R Z5108 u112 112),Z1093,Z1093⟩,⟨(R u103 Z2008 103),(R (R Z5691 u112 112) u126 126),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z3072,Z6787,Z3072,Z3072⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4512 u127 127),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1289,Z5230,Z1289,Z1289⟩,⟨Z2248,(R (R Z5841 u112 112) u126 126),Z2248,Z2248⟩,⟨Z3501,(R Z7027 u46 46),Z3501,Z3501⟩⟩,⟨⟨(R u4 Z555 4),(R Z4751 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1510,Z5382,Z1510,Z1510⟩,⟨Z2609,Z6206,Z2609,Z2609⟩,⟨Z3754,(R Z7274 u46 46),Z3754,Z3754⟩⟩,⟨⟨Z888,(R (R Z4847 u78 78) u126 126),Z888,Z888⟩,⟨(R u103 Z1808 103),(R (R Z5502 u91 91) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2817 53),Z6546,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨(R (R Z4024 u78 78) u112 112),Z7586,(R (R Z4024 u78 78) u112 112),(R (R Z4024 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4341 u91 91) u112 112),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1124,(R (R Z5156 u106 106) u127 127),Z1124,Z1124⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R Z5765 u106 106) u124 124),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨Z3231,Z6831,Z3231,Z3231⟩⟩,⟨⟨(R u4 Z352 4),Z4604,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1335,(R (R Z5275 u106 106) u126 126),Z1335,Z1335⟩,⟨Z2295,Z5958,Z2295,Z2295⟩,⟨Z3570,Z7097,Z3570,Z3570⟩⟩,⟨⟨(R u79 (R u77 Z638 77) 79),(R (R Z4774 u78 78) u106 106),(R u79 (R u77 Z638 77) 79),(R u79 (R u77 Z638 77) 79)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5416 u124 124) u127 127),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2669,Z6330,Z2669,Z2669⟩,⟨Z3799,Z7426,Z3799,Z3799⟩⟩,⟨⟨Z944,(R Z4877 u78 78),Z944,Z944⟩,⟨(R u68 Z1854 68),(R Z5546 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2921 57),Z6602,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R Z4130 u91 91),Z7647,(R Z4130 u91 91),(R Z4130 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4374,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1167,(R Z5181 u126 126),Z1167,Z1167⟩,⟨(R Z2159 u46 46),(R (R (R Z5788 u106 106) u126 126) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3373,(R Z6878 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z421 65),(R Z4647 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1367,(R (R Z5296 u112 112) u126 126),Z1367,Z1367⟩,⟨Z2402,Z6022,Z2402,Z2402⟩,⟨Z3611,(R Z7141 u46 46),Z3611,Z3611⟩⟩,⟨⟨(R u79 (R u77 Z735 77) 79),(R Z4794 u78 78),(R u79 (R u77 Z735 77) 79),(R u79 (R u77 Z735 77) 79)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5452 u91 91) u126 126),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u53 Z2722 53),Z6402,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3861,Z7451,Z3861,Z3861⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4901 u78 78) u124 124) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5565 u127 127),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u121 Z2940 121),(R Z6673 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R Z4193 u91 91),(R Z7693 u46 46),(R Z4193 u91 91),(R Z4193 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4198,(R Z7719 u46 46),(R u1 Z6 1)⟩,⟨(R u68 Z1006 68),Z5065,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1931,(R (R Z5571 u112 112) u127 127),Z1931,Z1931⟩,⟨(R u121 Z2945 121),(R Z6690 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z171 68),Z4387,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1181 u119 119),(R (R Z5191 u124 124) u127 127),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨Z2196,(R Z5795 u127 127),Z2196,Z2196⟩,⟨Z3386,Z6904,Z3386,Z3386⟩⟩,⟨⟨Z440,(R (R Z4671 u112 112) u127 127),Z440,Z440⟩,⟨Z1409,(R Z5302 u127 127),Z1409,Z1409⟩,⟨(R u103 Z2438 103),Z6070,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3639,Z7164,Z3639,Z3639⟩⟩,⟨⟨(R u79 (R u77 Z744 77) 79),(R (R Z4801 u78 78) u91 91),(R u79 (R u77 Z744 77) 79),(R u79 (R u77 Z744 77) 79)⟩,⟨(R u1 Z1668 1),(R (R Z5467 u91 91) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2729 53),Z6422,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3874,Z7463,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4248 u126 126),(R Z7778 u46 46),(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),(R Z5093 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1969,(R (R Z5670 u106 106) u126 126),Z1969,Z1969⟩,⟨(R u57 Z3002 57),Z6746,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z243,(R Z4414 u126 126),Z243,Z243⟩,⟨(R u57 Z1239 57),(R (R Z5215 u91 91) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2235,(R (R Z5822 u112 112) u127 127),Z2235,Z2235⟩,⟨Z3469,(R Z6978 u46 46),Z3469,Z3469⟩⟩,⟨⟨(R Z514 u15 15),(R Z4707 u127 127),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u77 Z1479 77),Z5334,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6153 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3716,(R Z7223 u46 46),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z843 65),(R Z4821 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1764 u106 106),(R (R Z5487 u91 91) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2759 53),Z6498,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨(R Z3987 u78 78),Z7528,(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4309 u127 127),(R Z7843 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1103,(R Z5114 u127 127),Z1103,Z1103⟩,⟨(R (R u103 Z2026 103) u119 119),(R (R Z5706 u124 124) u127 127),(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6796,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),(R Z4566 u106 106),(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨Z1302,Z5250,Z1302,Z1302⟩,⟨Z2259,(R (R (R Z5852 u112 112) u126 126) u127 127),Z2259,Z2259⟩,⟨Z3533,(R Z7049 u46 46),Z3533,Z3533⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4758 u78 78) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1521 u32 32),(R Z5390 u112 112),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2635,Z6222,Z2635,Z2635⟩,⟨Z3762,Z7399,Z3762,Z3762⟩⟩,⟨⟨Z908,(R (R Z4862 u78 78) u106 106),Z908,Z908⟩,⟨(R u4 Z1827 4),Z5523,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u128 (R u120 Z2900 120) 128),(R Z6556 u46 46),(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩,⟨(R (R Z4040 u78 78) u124 124),Z7594,(R (R Z4040 u78 78) u124 124),(R (R Z4040 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4347 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1129,(R Z5164 u127 127),Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R (R (R Z5771 u106 106) u112 112) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3237,Z6842,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z371 68),(R Z4620 u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1340,(R Z5283 u126 126),Z1340,Z1340⟩,⟨(R u77 Z2325 77),Z5982,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨Z3583,Z7120,Z3583,Z3583⟩⟩,⟨⟨Z663,(R Z4779 u78 78),Z663,Z663⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5423 u91 91),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2681,Z6350,Z2681,Z2681⟩,⟨Z3823,Z7432,Z3823,Z3823⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4884 u78 78) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1863 68),(R Z5552 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2929 57),Z6622,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R Z4150 u106 106),Z7673,(R Z4150 u106 106),(R Z4150 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4216 u106 106),(R Z7727 u46 46),(R u1 Z11 1)⟩,⟨(R u68 Z1013 68),(R Z5072 u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1949 u46 46),(R Z5576 u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2949 57),Z6716,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z175,(R Z4395 u112 112),Z175,Z175⟩,⟨(R (R Z1206 u32 32) u56 56),Z5199,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2212,Z5802,Z2212,Z2212⟩,⟨Z3413,Z6935,Z3413,Z3413⟩⟩,⟨⟨Z459,(R Z4685 u126 126),Z459,Z459⟩,⟨(R Z1419 u32 32),(R (R Z5311 u124 124) u127 127),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2459,Z6102,Z2459,Z2459⟩,⟨Z3647,Z7191,Z3647,Z3647⟩⟩,⟨⟨(R u79 Z756 79),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1706,(R (R (R Z5472 u91 91) u106 106) u127 127),Z1706,Z1706⟩,⟨(R u53 Z2736 53),Z6442,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3878,Z7480,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4252 u127 127),(R Z7787 u46 46),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R Z5097 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,(R Z5677 u124 124),Z1973,Z1973⟩,⟨(R u57 Z3012 57),Z6759,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z254,(R Z4419 u127 127),Z254,Z254⟩,⟨(R u57 Z1248 57),(R (R Z5221 u91 91) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2239,(R Z5827 u127 127),Z2239,Z2239⟩,⟨Z3475,Z6995,Z3475,Z3475⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4723 u124 124) u126 126),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1495,(R Z5339 u127 127),Z1495,Z1495⟩,⟨Z2576,Z6174,Z2576,Z2576⟩,⟨Z3729,Z7248,Z3729,Z3729⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4839 u78 78) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1788 u39 39),(R (R (R Z5492 u91 91) u112 112) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2763 53),Z6510,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R (R Z3992 u78 78) u91 91),(R Z7561 u46 46),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4314 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1113,(R Z5136 u126 126),Z1113,Z1113⟩,⟨Z2030,(R Z5755 u106 106),Z2030,Z2030⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6809,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4584 u106 106) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1315,(R Z5257 u127 127),Z1315,Z1315⟩,⟨Z2267,(R (R Z5862 u126 126) u127 127),Z2267,Z2267⟩,⟨Z3545,Z7077,Z3545,Z3545⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4765 u78 78) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1537 96),(R Z5397 u112 112),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2660 u119 119),Z6302,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3778,Z7413,Z3778,Z3778⟩⟩,⟨⟨Z915,(R (R (R Z4867 u78 78) u106 106) u127 127),Z915,Z915⟩,⟨(R u4 Z1834 4),(R Z5529 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u128 (R u120 Z2905 120) 128),Z6581,(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩,⟨(R (R Z4046 u78 78) u127 127),(R Z7623 u46 46),(R (R Z4046 u78 78) u127 127),(R (R Z4046 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4362 u91 91) u126 126),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1146,(R Z5170 u126 126),Z1146,Z1146⟩,⟨(R u121 Z2125 121),(R (R Z5777 u106 106) u126 126),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3341,Z6846,Z3341,Z3341⟩⟩,⟨⟨Z384,Z4627,Z384,Z384⟩,⟨Z1346,Z5287,Z1346,Z1346⟩,⟨Z2342,Z6002,Z2342,Z2342⟩,⟨Z3591,Z7128,Z3591,Z3591⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R (R Z4784 u78 78) u91 91),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5428 u91 91) u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u120 Z2693 120),Z6366,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3837,(R Z7440 u46 46),Z3837,Z3837⟩⟩,⟨⟨(R u4 Z976 4),(R Z4889 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),(R Z5557 u126 126),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 Z2933 121),Z6642,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z4178 u124 124),Z7679,(R Z4178 u124 124),(R Z4178 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4224,Z7754,(R u1 Z15 1)⟩,⟨Z1023,(R Z5081 u112 112),Z1023,Z1023⟩,⟨Z1957,(R (R Z5584 u124 124) u126 126),Z1957,Z1957⟩,⟨(R u57 Z2953 57),(R Z6727 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4399,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u120 Z1212 120),(R Z5205 u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2217,(R Z5808 u124 124),Z2217,Z2217⟩,⟨Z3422,Z6941,Z3422,Z3422⟩⟩,⟨⟨Z466,(R Z4690 u127 127),Z466,Z466⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5320 u91 91) u112 112),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6122,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3691,Z7197,Z3691,Z3691⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z4811 u78 78) u91 91) u126 126),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1734,(R (R Z5478 u91 91) u124 124),Z1734,Z1734⟩,⟨(R u117 Z2747 117),Z6466,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3882,Z7502,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4274 u106 106),(R Z7808 u46 46),(R u65 Z33 65)⟩,⟨Z1087,Z5103,Z1087,Z1087⟩,⟨(R u103 Z2004 103),(R Z5685 u126 126),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u121 Z3039 121),Z6782,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4507 u126 126),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 Z1279 121),Z5227,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2243,(R (R Z5835 u124 124) u126 126),Z2243,Z2243⟩,⟨Z3493,(R Z7005 u46 46),Z3493,Z3493⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4727 u124 124) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1507,(R (R Z5375 u106 106) u112 112),Z1507,Z1507⟩,⟨Z2602,Z6194,Z2602,Z2602⟩,⟨Z3738,Z7254,Z3738,Z3738⟩⟩,⟨⟨Z882,(R Z4843 u78 78),Z882,Z882⟩,⟨(R u103 Z1802 103),(R (R Z5497 u91 91) u126 126),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2785 117),Z6526,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨(R Z3996 u78 78),Z7576,(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4332 u91 91) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1119,(R Z5151 u106 106),Z1119,Z1119⟩,⟨(R u120 (R u103 Z2059 103) 120),(R (R Z5760 u106 106) u127 127),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6825 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z346 4),Z4599,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1328,(R Z5271 u106 106),Z1328,Z1328⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R (R Z5872 u124 124) u126 126) u127 127),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3550,Z7083,Z3550,Z3550⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4769 u78 78) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1566,(R Z5407 u127 127),Z1566,Z1566⟩,⟨(R Z2665 u119 119),Z6318,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3786,Z7421,Z3786,Z3786⟩⟩,⟨⟨Z940,(R (R Z4874 u78 78) u126 126),Z940,Z940⟩,⟨(R u68 Z1848 68),(R Z5543 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2917 57),(R Z6588 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z4124,Z7641,Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4367 u91 91) u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1158,(R (R Z5176 u112 112) u126 126),Z1158,Z1158⟩,⟨Z2140,(R (R Z5782 u106 106) u127 127),Z2140,Z2140⟩,⟨Z3355,(R Z6870 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z396 1),(R Z4643 u126 126),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1358,(R Z5292 u112 112),Z1358,Z1358⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z6014 u46 46),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3596,(R Z7133 u46 46),Z3596,Z3596⟩⟩,⟨⟨(R u79 (R u77 Z732 77) 79),(R Z4791 u78 78),(R u79 (R u77 Z732 77) 79),(R u79 (R u77 Z732 77) 79)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5445 u91 91),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u120 Z2705 120),(R Z6386 u46 46),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3858,Z7448,Z3858,Z3858⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4895 u78 78) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1905 117),Z5561,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2937 121),(R Z6660 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R Z4186 u127 127),Z7689,(R Z4186 u127 127),(R Z4186 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4242 u124 124),Z7760,(R u65 Z20 65)⟩,⟨(R u53 Z1041 53),(R Z5086 u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1964,(R (R Z5665 u106 106) u112 112),Z1964,Z1964⟩,⟨(R u121 Z2981 121),Z6739,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z4404,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z5210 u91 91),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2224,(R (R Z5815 u124 124) u127 127),Z2224,Z2224⟩,⟨Z3428,(R Z6967 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R Z490 u106 106),(R Z4703 u126 126),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1471 u13 13),Z5328,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2507,Z6138,Z2507,Z2507⟩,⟨Z3708,Z7210,Z3708,Z3708⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4817 u78 78),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1760 u106 106),(R Z5482 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2751 117),(R Z6478 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3886,Z7513,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4283,(R Z7827 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1098,Z5109,Z1098,Z1098⟩,⟨(R u103 Z2010 103),(R (R Z5692 u112 112) u127 127),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z3073 u64 64),(R Z6789 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4561 u106 106) u112 112),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1290,(R Z5232 u124 124),Z1290,Z1290⟩,⟨Z2250,(R (R Z5842 u112 112) u127 127),Z2250,Z2250⟩,⟨Z3505,(R Z7031 u46 46),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z557 4),(R Z4752 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1517,(R Z5383 u112 112),Z1517,Z1517⟩,⟨Z2611,Z6210,Z2611,Z2611⟩,⟨Z3756,(R Z7279 u46 46),Z3756,Z3756⟩⟩,⟨⟨Z895,(R (R Z4848 u78 78) u127 127),Z895,Z895⟩,⟨Z1815,(R (R (R Z5506 u91 91) u124 124) u126 126),Z1815,Z1815⟩,⟨(R u53 Z2819 53),Z6549,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R Z4028 u78 78),Z7588,(R Z4028 u78 78),(R Z4028 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4343 u91 91) u112 112),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1125,Z5157,Z1125,Z1125⟩,⟨(R u120 Z2068 120),(R (R Z5766 u106 106) u126 126),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z3232 u64 64),Z6834,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4609 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1336,(R (R Z5276 u106 106) u127 127),Z1336,Z1336⟩,⟨(R Z2316 u46 46),Z5962,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3575,(R Z7103 u46 46),Z3575,Z3575⟩⟩,⟨⟨(R u79 (R u77 Z639 77) 79),(R Z4775 u78 78),(R u79 (R u77 Z639 77) 79),(R u79 (R u77 Z639 77) 79)⟩,⟨(R u96 Z1581 96),(R (R Z5417 u126 126) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2670,(R Z6334 u46 46),Z2670,Z2670⟩,⟨Z3800,Z7428,Z3800,Z3800⟩⟩,⟨⟨Z956,(R (R Z4880 u78 78) u124 124),Z956,Z956⟩,⟨(R u68 Z1857 68),(R (R Z5548 u106 106) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2922 57),Z6606,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R Z4132 u91 91),(R Z7648 u46 46),(R Z4132 u91 91),(R Z4132 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4375,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1177 u119 119),(R Z5182 u127 127),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R Z2161 u46 46),(R Z5789 u112 112),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3375,(R Z6879 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z422 65),(R Z4656 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,(R (R Z5297 u112 112) u127 127),Z1394,Z1394⟩,⟨Z2404,Z6042,Z2404,Z2404⟩,⟨Z3613,Z7158,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4796 u78 78) u124 124),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5453 u91 91) u127 127),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u53 Z2724 53),Z6406,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3862,Z7455,Z3862,Z3862⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4902 u78 78) u124 124) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5566 u112 112),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u121 Z2941 121),(R Z6674 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R Z4194 u91 91),Z7694,(R Z4194 u91 91),(R Z4194 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4199,Z7720,(R u1 Z8 1)⟩,⟨(R u68 Z1008 68),(R Z5066 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,Z5572,Z1937,Z1937⟩,⟨Z2946,(R Z6692 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z172 68),Z4390,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1182,(R (R Z5192 u126 126) u127 127),Z1182,Z1182⟩,⟨Z2198,(R Z5797 u112 112),Z2198,Z2198⟩,⟨Z3388,Z6910,Z3388,Z3388⟩⟩,⟨⟨Z446,(R (R Z4672 u112 112) u127 127),Z446,Z446⟩,⟨Z1410,(R Z5305 u126 126),Z1410,Z1410⟩,⟨(R u79 Z2440 79),Z6078,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3641,(R Z7167 u46 46),Z3641,Z3641⟩⟩,⟨⟨(R u79 (R u77 Z745 77) 79),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u79 (R u77 Z745 77) 79),(R u79 (R u77 Z745 77) 79)⟩,⟨(R u65 Z1689 65),(R (R Z5468 u91 91) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2731 53),Z6426,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3875,(R Z7464 u46 46),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4249 u127 127),Z7782,(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),(R Z5094 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1970,(R (R Z5671 u106 106) u127 127),Z1970,Z1970⟩,⟨(R u57 Z3003 57),Z6749,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z248,(R Z4415 u126 126),Z248,Z248⟩,⟨(R u57 Z1242 57),(R Z5216 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,Z5823,Z2236,Z2236⟩,⟨Z3470,Z6982,Z3470,Z3470⟩⟩,⟨⟨(R Z515 u15 15),(R Z4708 u127 127),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u77 Z1481 77),Z5335,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6154 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3719,Z7238,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4823 u78 78) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R (R Z5488 u91 91) u112 112),Z1765,Z1765⟩,⟨(R u53 Z2760 53),Z6501,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨(R Z3988 u78 78),(R Z7548 u46 46),(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4310 u127 127),(R Z7844 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1105,Z5129,Z1105,Z1105⟩,⟨(R (R u103 Z2027 103) u119 119),(R (R Z5707 u126 126) u127 127),(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6797,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),(R (R Z4578 u106 106) u124 124),(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1305,(R Z5251 u112 112),Z1305,Z1305⟩,⟨Z2261,(R Z5856 u127 127),Z2261,Z2261⟩,⟨Z3534,Z7071,Z3534,Z3534⟩⟩,⟨⟨(R u4 Z566 4),(R Z4759 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1527 96),(R Z5394 u124 124),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2637,Z6226,Z2637,Z2637⟩,⟨Z3763,Z7402,Z3763,Z3763⟩⟩,⟨⟨Z911,(R (R Z4863 u78 78) u106 106),Z911,Z911⟩,⟨(R u4 Z1828 4),Z5524,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u128 (R u120 Z2902 120) 128),Z6562,(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩,⟨(R (R Z4042 u78 78) u126 126),(R Z7601 u46 46),(R (R Z4042 u78 78) u126 126),(R (R Z4042 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4350 u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1134,(R Z5165 u112 112),Z1134,Z1134⟩,⟨(R u57 Z2095 57),(R (R (R Z5772 u106 106) u112 112) u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,Z6843,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z372 68),(R Z4621 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1342,(R Z5284 u127 127),Z1342,Z1342⟩,⟨(R u77 Z2328 77),Z5986,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3585,Z7123,Z3585,Z3585⟩⟩,⟨⟨Z664,(R (R Z4781 u78 78) u124 124),Z664,Z664⟩,⟨(R u96 Z1637 96),(R (R Z5424 u91 91) u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2689 u56 56),Z6354,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3830,Z7434,Z3830,Z3830⟩⟩,⟨⟨(R Z969 u91 91),(R (R (R Z4886 u78 78) u112 112) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1864 68),Z5553,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2930 121),Z6630,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z4160,(R Z7674 u46 46),Z4160,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4221,(R Z7737 u46 46),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),Z5074,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1950 u46 46),(R Z5578 u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2950 57),Z6719,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4396 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5200,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2213,(R Z5804 u124 124),Z2213,Z2213⟩,⟨Z3415,Z6936,Z3415,Z3415⟩⟩,⟨⟨Z461,(R Z4686 u126 126),Z461,Z461⟩,⟨(R Z1420 u32 32),(R (R Z5312 u126 126) u127 127),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2461,Z6110,Z2461,Z2461⟩,⟨Z3649,Z7192,Z3649,Z3649⟩⟩,⟨⟨Z758,(R (R Z4807 u78 78) u91 91),Z758,Z758⟩,⟨Z1712,(R Z5473 u91 91),Z1712,Z1712⟩,⟨(R u117 Z2738 117),Z6450,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3879,(R Z7483 u46 46),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4254 u91 91),Z7788,(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),(R (R Z5099 u91 91) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1974,(R Z5678 u126 126),Z1974,Z1974⟩,⟨(R u57 Z3013 57),(R Z6760 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z264,(R Z4474 u106 106),Z264,Z264⟩,⟨(R u121 Z1268 121),Z5223,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2240,(R Z5829 u124 124),Z2240,Z2240⟩,⟨Z3488,Z6996,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4724 u124 124) u126 126),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1500,Z5355,Z1500,Z1500⟩,⟨Z2581,Z6182,Z2581,Z2581⟩,⟨Z3733,Z7251,Z3733,Z3733⟩⟩,⟨⟨Z859,(R Z4840 u78 78),Z859,Z859⟩,⟨Z1789,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1789,Z1789⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6514,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨(R Z3993 u78 78),Z7567,(R Z3993 u78 78),(R Z3993 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4315 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1114,(R Z5137 u127 127),Z1114,Z1114⟩,⟨(R Z2052 u39 39),(R Z5756 u106 106),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6813,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4586 u106 106) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1319,(R Z5268 u106 106),Z1319,Z1319⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R Z5866 u124 124) u126 126),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3546,(R Z7078 u46 46),Z3546,Z3546⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4766 u78 78) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1551 u78 78) u126 126),(R (R Z5400 u112 112) u124 124),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R Z2661 u119 119),Z6306,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3780,Z7415,Z3780,Z3780⟩⟩,⟨⟨Z917,(R Z4868 u78 78),Z917,Z917⟩,⟨(R u4 Z1836 4),(R Z5530 u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R Z2908 u119 119) 120),Z6582,(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩,⟨(R (R Z4047 u78 78) u127 127),Z7624,(R (R Z4047 u78 78) u127 127),(R (R Z4047 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4364 u91 91) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1151,(R Z5171 u127 127),Z1151,Z1151⟩,⟨(R u121 Z2126 121),(R (R Z5778 u106 106) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,(R Z6852 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z387,Z4631,Z387,Z387⟩,⟨Z1347,(R Z5289 u124 124),Z1347,Z1347⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),Z6006,(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨Z3593,Z7129,Z3593,Z3593⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R Z4785 u78 78),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5429 u91 91) u126 126),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u120 Z2698 120),Z6370,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3840,Z7441,Z3840,Z3840⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4891 u78 78) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1891 53),(R Z5558 u127 127),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 Z2934 121),Z6646,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R Z4180 u124 124),(R Z7682 u46 46),(R Z4180 u124 124),(R Z4180 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4228 u112 112),(R Z7755 u46 46),(R u1 Z16 1)⟩,⟨(R u53 Z1027 53),Z5082,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1959,(R (R Z5585 u124 124) u127 127),Z1959,Z1959⟩,⟨(R u57 Z2954 57),Z6735,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4401,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5206 u126 126),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2220,(R Z5809 u126 126),Z2220,Z2220⟩,⟨Z3424,(R Z6942 u46 46),Z3424,Z3424⟩⟩,⟨⟨Z469,(R Z4691 u127 127),Z469,Z469⟩,⟨Z1447,(R (R Z5324 u91 91) u124 124),Z1447,Z1447⟩,⟨(R (R Z2477 u46 46) u64 64),Z6126,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3692,(R Z7198 u46 46),Z3692,Z3692⟩⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4812 u78 78) u91 91) u127 127),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1735,(R (R Z5479 u91 91) u126 126),Z1735,Z1735⟩,⟨(R u117 Z2748 117),Z6470,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3883,(R Z7508 u46 46),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4278,(R Z7812 u46 46),(R u65 Z34 65)⟩,⟨Z1088,Z5106,Z1088,Z1088⟩,⟨(R u103 Z2005 103),(R Z5686 u127 127),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6784,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4508 u126 126),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1280 121),(R Z5228 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2245,(R (R Z5836 u124 124) u127 127),Z2245,Z2245⟩,⟨Z3495,Z7013,Z3495,Z3495⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4730 u126 126) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1508,(R (R Z5379 u106 106) u124 124),Z1508,Z1508⟩,⟨Z2607,Z6198,Z2607,Z2607⟩,⟨Z3739,(R Z7261 u46 46),Z3739,Z3739⟩⟩,⟨⟨Z885,(R Z4844 u78 78),Z885,Z885⟩,⟨(R u103 Z1803 103),(R (R Z5498 u91 91) u127 127),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2786 117),Z6534,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨(R Z4016 u78 78),Z7578,(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4334 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1121,(R (R Z5154 u106 106) u124 124),Z1121,Z1121⟩,⟨(R u103 Z2060 103),(R (R Z5761 u106 106) u112 112),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6826,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4600,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1330,(R Z5272 u106 106),Z1330,Z1330⟩,⟨(R (R Z2293 u112 112) u124 124),Z5923,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3564,Z7086,Z3564,Z3564⟩⟩,⟨⟨(R u68 Z592 68),(R Z4770 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1568,(R Z5411 u127 127),Z1568,Z1568⟩,⟨Z2666,Z6322,Z2666,Z2666⟩,⟨Z3787,Z7423,Z3787,Z3787⟩⟩,⟨⟨Z941,(R (R Z4875 u78 78) u127 127),Z941,Z941⟩,⟨(R u68 Z1851 68),(R (R Z5544 u106 106) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2918 57),Z6589,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z4126,Z7643,Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4368 u91 91) u127 127),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1161,(R (R Z5177 u112 112) u127 127),Z1161,Z1161⟩,⟨Z2151,(R (R (R Z5786 u106 106) u124 124) u126 126),Z2151,Z2151⟩,⟨Z3357,(R Z6874 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z415 65),(R Z4644 u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1363,(R Z5293 u112 112),Z1363,Z1363⟩,⟨(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R Z6016 u46 46),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126)⟩,⟨Z3599,Z7134,Z3599,Z3599⟩⟩,⟨⟨(R u79 (R u77 Z733 77) 79),(R (R Z4792 u78 78) u112 112),(R u79 (R u77 Z733 77) 79),(R u79 (R u77 Z733 77) 79)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5446 u91 91),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R Z2716 u124 124),(R Z6388 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3859,(R Z7449 u46 46),Z3859,Z3859⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4896 u78 78) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),(R Z5563 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2938 121),Z6662,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R Z4188 u127 127),Z7691,(R Z4188 u127 127),(R Z4188 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4245 u126 126),(R Z7763 u46 46),(R u65 Z21 65)⟩,⟨(R u117 Z1053 117),(R Z5087 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1965,(R Z5666 u106 106),Z1965,Z1965⟩,⟨Z2999,Z6742,Z2999,Z2999⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R Z4410 u124 124),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R (R Z5212 u91 91) u106 106),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2225,(R (R Z5816 u126 126) u127 127),Z2225,Z2225⟩,⟨Z3430,Z6972,Z3430,Z3430⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4704 u126 126),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1472 u13 13),Z5331,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6142,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3710,(R Z7211 u46 46),Z3710,Z3710⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4818 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1761,(R Z5483 u91 91),Z1761,Z1761⟩,⟨(R (R u117 Z2752 117) u119 119),(R Z6480 u46 46),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,⟨(R Z3967 u126 126),(R Z7518 u46 46),(R Z3967 u126 126),(R Z3967 u126 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4290,(R Z7833 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1099,Z5110,Z1099,Z1099⟩,⟨(R u103 Z2012 103),(R Z5700 u126 126),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z3074 u64 64),Z6790,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z4562 u106 106) u112 112),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1291,(R Z5233 u126 126),Z1291,Z1291⟩,⟨Z2254,(R (R Z5845 u112 112) u126 126),Z2254,Z2254⟩,⟨Z3527,Z7038,Z3527,Z3527⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4753 u78 78) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1518,(R Z5387 u124 124),Z1518,Z1518⟩,⟨Z2613,Z6214,Z2613,Z2613⟩,⟨Z3758,(R Z7283 u46 46),Z3758,Z3758⟩⟩,⟨⟨Z899,(R (R Z4859 u78 78) u106 106),Z899,Z899⟩,⟨Z1818,(R (R (R Z5507 u91 91) u124 124) u127 127),Z1818,Z1818⟩,⟨(R u53 Z2821 53),Z6550,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨(R Z4032 u78 78),Z7591,(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4344 u91 91) u112 112),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1126,(R Z5158 u112 112),Z1126,Z1126⟩,⟨(R u120 Z2072 120),(R (R Z5767 u106 106) u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3233 u64 64),(R Z6835 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4612 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1337,Z5277,Z1337,Z1337⟩,⟨(R (R Z2318 u13 13) u46 46),Z5970,(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,⟨Z3577,(R Z7114 u46 46),Z3577,Z3577⟩⟩,⟨⟨(R u79 (R u77 Z640 77) 79),(R Z4776 u78 78),(R u79 (R u77 Z640 77) 79),(R u79 (R u77 Z640 77) 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5419 u91 91),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2674,(R Z6336 u46 46),Z2674,Z2674⟩,⟨Z3801,Z7429,Z3801,Z3801⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4881 u78 78) u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1859 68),(R (R Z5549 u106 106) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2926 57),Z6610,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z4134,Z7649,Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4382 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1178 u119 119),(R Z5185 u126 126),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R Z2162 u46 46),Z5791,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3382,Z6887,Z3382,Z3382⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4668 u112 112) u126 126),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1398,Z5298,Z1398,Z1398⟩,⟨Z2407,Z6050,Z2407,Z2407⟩,⟨Z3620,(R Z7159 u46 46),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4797 u78 78) u126 126),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5464 u91 91) u106 106),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u53 Z2725 53),Z6410,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3866,Z7456,Z3866,Z3866⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4903 u78 78) u126 126) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),(R Z5567 u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2942 121),(R Z6676 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R Z4195 u91 91),(R Z7701 u46 46),(R Z4195 u91 91),(R Z4195 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4200,(R Z7723 u46 46),(R u1 Z9 1)⟩,⟨(R u68 Z1010 68),Z5067,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1945 u46 46),(R Z5574 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2947 57),(R Z6694 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4393 u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1203 u32 32),(R Z5193 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2207,(R (R Z5800 u112 112) u126 126),Z2207,Z2207⟩,⟨Z3390,(R Z6913 u46 46),Z3390,Z3390⟩⟩,⟨⟨Z447,Z4674,Z447,Z447⟩,⟨(R Z1415 u32 32),(R Z5306 u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z6086 u46 46),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3642,Z7188,Z3642,Z3642⟩⟩,⟨⟨(R u79 (R u77 Z746 77) 79),(R (R Z4804 u78 78) u91 91),(R u79 (R u77 Z746 77) 79),(R u79 (R u77 Z746 77) 79)⟩,⟨(R u65 Z1692 65),(R (R (R Z5470 u91 91) u106 106) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2732 53),Z6430,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3876,(R Z7475 u46 46),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4250 u127 127),(R Z7783 u46 46),(R u65 Z26 65)⟩,⟨(R u117 Z1064 117),(R (R Z5095 u91 91) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1971,Z5672,Z1971,Z1971⟩,⟨(R u57 Z3010 57),Z6754,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z249,(R Z4416 u126 126),Z249,Z249⟩,⟨(R u57 Z1244 57),(R (R Z5219 u91 91) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2237,(R Z5825 u124 124),Z2237,Z2237⟩,⟨Z3471,(R Z6988 u46 46),Z3471,Z3471⟩⟩,⟨⟨Z517,(R (R Z4721 u124 124) u126 126),Z517,Z517⟩,⟨(R u77 Z1487 77),(R Z5337 u124 124),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6156 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3725,Z7243,Z3725,Z3725⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4824 u78 78) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,(R (R Z5489 u91 91) u112 112),Z1773,Z1773⟩,⟨(R u53 Z2761 53),Z6502,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨(R (R Z3989 u78 78) u91 91),(R Z7557 u46 46),(R (R Z3989 u78 78) u91 91),(R (R Z3989 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4311 u127 127),(R Z7849 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1108,(R Z5131 u112 112),Z1108,Z1108⟩,⟨(R (R u103 Z2028 103) u119 119),(R Z5753 u106 106),(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6803,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z334,(R (R Z4579 u106 106) u124 124),Z334,Z334⟩,⟨Z1310,Z5252,Z1310,Z1310⟩,⟨Z2264,(R (R Z5860 u124 124) u126 126),Z2264,Z2264⟩,⟨Z3539,Z7073,Z3539,Z3539⟩⟩,⟨⟨(R u68 Z574 68),(R Z4760 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1528 96),(R Z5395 u126 126),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2639,Z6294,Z2639,Z2639⟩,⟨Z3775,(R Z7407 u46 46),Z3775,Z3775⟩⟩,⟨⟨Z913,(R (R (R Z4865 u78 78) u106 106) u124 124),Z913,Z913⟩,⟨(R u4 Z1831 4),(R Z5525 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u128 (R u120 Z2903 120) 128),Z6570,(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩,⟨(R (R Z4044 u78 78) u126 126),Z7609,(R (R Z4044 u78 78) u126 126),(R (R Z4044 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4358 u91 91) u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1135,Z5166,Z1135,Z1135⟩,⟨(R u121 Z2121 121),(R (R (R Z5773 u106 106) u112 112) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3331,(R Z6844 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z373 68),(R Z4623 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1343,(R Z5285 u112 112),Z1343,Z1343⟩,⟨(R u77 Z2330 77),Z5994,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3586,(R Z7124 u46 46),Z3586,Z3586⟩⟩,⟨⟨Z666,(R (R Z4782 u78 78) u126 126),Z666,Z666⟩,⟨(R u96 Z1638 96),(R Z5425 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2691 u56 56),Z6358,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3833,Z7438,Z3833,Z3833⟩⟩,⟨⟨Z970,(R (R (R Z4887 u78 78) u112 112) u126 126),Z970,Z970⟩,⟨Z1871,Z5554,Z1871,Z1871⟩,⟨(R u121 Z2931 121),Z6634,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R Z4164 u112 112),Z7675,(R Z4164 u112 112),(R Z4164 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4222,Z7738,(R u1 Z13 1)⟩,⟨(R u68 Z1016 68),Z5079,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1951,(R Z5579 u126 126),Z1951,Z1951⟩,⟨(R u57 Z2951 57),Z6725,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4397,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5201 u112 112),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2214,(R Z5805 u126 126),Z2214,Z2214⟩,⟨Z3417,Z6938,Z3417,Z3417⟩⟩,⟨⟨Z462,(R Z4687 u126 126),Z462,Z462⟩,⟨(R u96 Z1431 96),(R Z5313 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2463,Z6114,Z2463,Z2463⟩,⟨Z3651,Z7194,Z3651,Z3651⟩⟩,⟨⟨Z771,(R (R Z4808 u78 78) u91 91),Z771,Z771⟩,⟨Z1726,(R (R Z5474 u91 91) u112 112),Z1726,Z1726⟩,⟨(R u117 Z2740 117),Z6458,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3880,(R Z7484 u46 46),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4258,(R Z7791 u46 46),(R u65 Z31 65)⟩,⟨Z1070,(R (R Z5100 u91 91) u126 126),Z1070,Z1070⟩,⟨Z1975,(R Z5679 u127 127),Z1975,Z1975⟩,⟨(R u57 Z3014 57),Z6761,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4505 u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1270 121),(R Z5225 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,(R Z5830 u126 126),Z2241,Z2241⟩,⟨Z3489,(R Z6997 u46 46),Z3489,Z3489⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4725 u124 124) u127 127),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1505,(R Z5362 u127 127),Z1505,Z1505⟩,⟨Z2582,Z6186,Z2582,Z2582⟩,⟨Z3735,Z7252,Z3735,Z3735⟩⟩,⟨⟨Z864,(R Z4841 u78 78),Z864,Z864⟩,⟨(R Z1790 u39 39),(R Z5494 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6518 u46 46),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨(R Z3994 u78 78),Z7568,(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4322 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1115,(R Z5149 u106 106),Z1115,Z1115⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5758 u106 106) u124 124),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6814 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4591,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1325,(R Z5269 u106 106),Z1325,Z1325⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z5867 u124 124) u127 127),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3547,Z7079,Z3547,Z3547⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4767 u78 78) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1553,(R (R Z5401 u112 112) u126 126),Z1553,Z1553⟩,⟨(R Z2662 u119 119),Z6310,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3782,Z7418,Z3782,Z3782⟩⟩,⟨⟨Z935,(R (R Z4869 u78 78) u112 112),Z935,Z935⟩,⟨(R u4 Z1837 4),(R Z5531 u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2914 57),(R Z6585 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨(R (R Z4048 u78 78) u127 127),Z7633,(R (R Z4048 u78 78) u127 127),(R (R Z4048 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4365 u91 91) u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1155,(R Z5172 u112 112),Z1155,Z1155⟩,⟨(R u121 Z2128 121),(R (R Z5780 u106 106) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,Z6858,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z389 1),(R Z4638 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1349,(R Z5290 u126 126),Z1349,Z1349⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),Z6010,(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126)⟩,⟨Z3594,Z7131,Z3594,Z3594⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R (R Z4789 u78 78) u106 106),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R u96 Z1643 96),(R (R Z5430 u91 91) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u120 Z2699 120),Z6378,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3841,Z7444,Z3841,Z3841⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4892 u78 78) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5559 u112 112),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u121 Z2935 121),Z6654,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R Z4182 u126 126),(R Z7683 u46 46),(R Z4182 u126 126),(R Z4182 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4230,Z7756,(R u1 Z17 1)⟩,⟨(R u53 Z1032 53),Z5083,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1961,(R (R Z5586 u126 126) u127 127),Z1961,Z1961⟩,⟨(R u57 Z2955 57),Z6737,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z4402,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R u96 Z1219 96),(R Z5207 u127 127),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2221,(R Z5810 u127 127),Z2221,Z2221⟩,⟨Z3425,Z6944,Z3425,Z3425⟩⟩,⟨⟨(R Z487 u78 78),(R Z4692 u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1469,(R (R Z5325 u91 91) u126 126),Z1469,Z1469⟩,⟨(R (R Z2478 u46 46) u64 64),Z6130,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3696,Z7199,Z3696,Z3696⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4814 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1736,(R (R Z5480 u91 91) u127 127),Z1736,Z1736⟩,⟨(R u117 Z2749 117),Z6473,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3884,Z7509,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z35,Z4281,(R Z7819 u46 46),Z35⟩,⟨Z1090,Z5107,Z1090,Z1090⟩,⟨(R u103 Z2007 103),(R (R Z5690 u112 112) u124 124),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z3067,Z6785,Z3067,Z3067⟩⟩,⟨⟨Z281,(R Z4510 u127 127),Z281,Z281⟩,⟨Z1288,Z5229,Z1288,Z1288⟩,⟨Z2247,(R (R Z5837 u126 126) u127 127),Z2247,Z2247⟩,⟨Z3498,(R Z7023 u46 46),Z3498,Z3498⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4732 u126 126) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1509,(R (R Z5381 u106 106) u127 127),Z1509,Z1509⟩,⟨Z2608,Z6202,Z2608,Z2608⟩,⟨Z3741,Z7269,Z3741,Z3741⟩⟩,⟨⟨Z887,(R (R Z4846 u78 78) u124 124),Z887,Z887⟩,⟨Z1805,(R (R Z5500 u91 91) u124 124),Z1805,Z1805⟩,⟨(R u117 Z2789 117),Z6538,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨(R Z4020 u78 78),(R Z7584 u46 46),(R Z4020 u78 78),(R Z4020 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4338 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1123,(R (R Z5155 u106 106) u126 126),Z1123,Z1123⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z5763 u106 106),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R Z3183 u46 46),Z6829,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z351 4),Z4602,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1331,(R (R Z5274 u106 106) u124 124),Z1331,Z1331⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z5954,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3566,(R Z7091 u46 46),Z3566,Z3566⟩⟩,⟨⟨(R u79 (R u77 Z637 77) 79),(R Z4772 u78 78),(R u79 (R u77 Z637 77) 79),(R u79 (R u77 Z637 77) 79)⟩,⟨Z1571,(R (R Z5415 u124 124) u126 126),Z1571,Z1571⟩,⟨Z2668,Z6326,Z2668,Z2668⟩,⟨Z3789,Z7424,Z3789,Z3789⟩⟩,⟨⟨Z942,(R (R Z4876 u78 78) u112 112),Z942,Z942⟩,⟨(R u68 Z1853 68),(R Z5545 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2920 57),Z6594,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨(R Z4129 u91 91),Z7646,(R Z4129 u91 91),(R Z4129 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4373,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1166,(R Z5180 u124 124),Z1166,Z1166⟩,⟨(R Z2157 u46 46),(R (R (R Z5787 u106 106) u124 124) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3359,Z6875,Z3359,Z3359⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z4645 u127 127),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1364,(R (R Z5295 u112 112) u124 124),Z1364,Z1364⟩,⟨Z2401,Z6018,Z2401,Z2401⟩,⟨Z3606,Z7135,Z3606,Z3606⟩⟩,⟨⟨(R u79 (R u77 Z734 77) 79),(R Z4793 u78 78),(R u79 (R u77 Z734 77) 79),(R u79 (R u77 Z734 77) 79)⟩,⟨(R u96 Z1649 96),(R (R Z5447 u91 91) u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2721 53),Z6394,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3860,Z7450,Z3860,Z3860⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4897 u78 78) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5564 u126 126),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u121 Z2939 121),Z6666,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z4190,Z7692,Z4190,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4246 u126 126),(R Z7764 u46 46),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),(R Z5088 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1966,(R Z5667 u106 106),Z1966,Z1966⟩,⟨(R u57 Z3000 57),(R Z6744 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z228,(R Z4412 u124 124),Z228,Z228⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5213 u91 91),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2230,(R (R Z5820 u112 112) u124 124),Z2230,Z2230⟩,⟨Z3456,Z6976,Z3456,Z3456⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4705 u127 127),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1473 u13 13),Z5332,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6146,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3712,Z7212,Z3712,Z3712⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4819 u78 78) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),(R (R Z5485 u91 91) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2753,Z6486,Z2753,Z2753⟩,⟨(R Z3978 u78 78),Z7522,(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4294,(R Z7837 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1100,(R Z5112 u124 124),Z1100,Z1100⟩,⟨(R u103 Z2014 103),(R Z5701 u127 127),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R Z3075 u64 64),Z6791,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z4563 u106 106) u112 112),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1299,(R Z5234 u127 127),Z1299,Z1299⟩,⟨Z2256,(R (R (R Z5850 u112 112) u124 124) u126 126),Z2256,Z2256⟩,⟨Z3530,Z7042,Z3530,Z3530⟩⟩,⟨⟨(R u4 Z561 4),(R Z4754 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1519,(R Z5388 u126 126),Z1519,Z1519⟩,⟨Z2623,(R Z6218 u46 46),Z2623,Z2623⟩,⟨Z3759,Z7284,Z3759,Z3759⟩⟩,⟨⟨Z901,(R (R Z4860 u78 78) u106 106),Z901,Z901⟩,⟨(R u4 Z1822 4),(R (R (R Z5508 u91 91) u126 126) u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u128 (R u120 Z2896 120) 128),(R Z6553 u46 46),(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩,⟨(R (R Z4038 u78 78) u124 124),Z7592,(R (R Z4038 u78 78) u124 124),(R (R Z4038 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4345 u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1127,(R Z5162 u124 124),Z1127,Z1127⟩,⟨Z2083,(R (R Z5768 u106 106) u112 112),Z2083,Z2083⟩,⟨(R Z3234 u64 64),Z6836,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4616 u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1338,(R Z5278 u112 112),Z1338,Z1338⟩,⟨(R (R Z2319 u13 13) u46 46),Z5974,(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,⟨Z3581,Z7118,Z3581,Z3581⟩⟩,⟨⟨(R u79 (R u77 Z641 77) 79),(R (R Z4777 u78 78) u112 112),(R u79 (R u77 Z641 77) 79),(R u79 (R u77 Z641 77) 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z5421 u91 91) u106 106),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2675,Z6338,Z2675,Z2675⟩,⟨Z3803,(R Z7430 u46 46),Z3803,Z3803⟩⟩,⟨⟨Z966,(R (R Z4882 u78 78) u127 127),Z966,Z966⟩,⟨(R u68 Z1860 68),(R (R Z5550 u106 106) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2927 57),(R Z6614 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z4136,(R Z7656 u46 46),Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4384 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1179 u119 119),(R Z5186 u127 127),(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨Z2189,(R Z5793 u124 124),Z2189,Z2189⟩,⟨Z3384,(R Z6897 u46 46),Z3384,Z3384⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4669 u112 112) u127 127),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1403,(R Z5300 u124 124),Z1403,Z1403⟩,⟨Z2413,Z6054,Z2413,Z2413⟩,⟨Z3632,Z7160,Z3632,Z3632⟩⟩,⟨⟨(R u79 (R u77 Z742 77) 79),(R (R Z4798 u78 78) u127 127),(R u79 (R u77 Z742 77) 79),(R u79 (R u77 Z742 77) 79)⟩,⟨(R u96 Z1653 96),(R (R Z5465 u91 91) u106 106),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u53 Z2726 53),Z6414,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3868,(R Z7457 u46 46),Z3868,Z3868⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5058 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),(R (R Z5569 u112 112) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2943 121),Z6678,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R Z4196 u91 91),(R Z7708 u46 46),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27984 ok27984)
