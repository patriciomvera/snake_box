import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s14033 : Store4 := (node (node (node (node (node (lf 90117) (lf 1405154423445192728) (lf 1153054011731837104) (lf 1008926169741606942)) (node (lf 1187857) (lf 109964519030918) (lf 3277079) (lf 125358016593996)) (node (lf 52231030431767) (lf 52232775720983) (lf 3539315) (lf 972880880249536572)) (node (lf 90673421184014633310388236) (lf 107598678076771388835266596) (lf 14630469637) (lf 855766397941694486))) (node (node (lf 1351813) (lf 68723570860077) (lf 1777849) (lf 11543756844)) (node (lf 11879587985) (lf 1663051) (lf 3424565) (lf 1032278)) (node (lf 88255274378863047984037892) (lf 1794139) (lf 3539327) (lf 792710505600253964)) (node (lf 105015240155303) (lf 909421) (lf 1106046) (lf 1153049058693939232))) (node (node (lf 1187975) (lf 69823216705591) (lf 1720444884832075870) (lf 119858847760436)) (node (lf 2214797335) (lf 130305886822541) (lf 3162439) (lf 16912449638)) (node (lf 7046766631) (lf 69825498701915) (lf 11678031918) (lf 1153011674090078222)) (node (lf 132503030849705) (lf 8389533805) (lf 119855827959898) (lf 1153025970023153712))) (node (node (lf 11476787339) (lf 97926681115941660810297348) (lf 3326217) (lf 112162668904506)) (node (lf 1794195) (lf 53331750395921) (lf 3514795) (lf 123153758814294)) (node (lf 1400875) (lf 6510288929) (lf 131950455947318) (lf 87966299193364)) (node (lf 33538661720085) (lf 15906480301) (lf 98964502642718) (lf 1153040264479834172)))) (node (node (node (lf 286739) (lf 101716906541208) (lf 811059) (lf 131949851967518)) (node (lf 5435957263) (lf 5973286983) (lf 3178785) (lf 14227783764)) (node (lf 1297054836638023696) (lf 12617996332616565440534) (lf 3219847) (lf 140750105829436)) (node (lf 103915728511141) (lf 129757741613220) (lf 15033171975) (lf 792721500716531744))) (node (node (lf 188423) (lf 139100906021045) (lf 140753059381432) (lf 102266258800686)) (node (lf 10182836929063844724740) (lf 14698520779) (lf 3309881) (lf 131956025983066)) (node (lf 6641602578041397330052) (lf 6510305357) (lf 245767) (lf 1153025967607234572)) (node (lf 105015105872015) (lf 909355) (lf 112159246565452) (lf 1153018272636338212))) (node (node (lf 1187973) (lf 69823216672815) (lf 14093884496544365527102) (lf 131953475846196)) (node (lf 3825410069) (lf 129756131049612) (lf 3260753) (lf 16912466044)) (node (lf 3825606697) (lf 69825498701855) (lf 1008901983103090734) (lf 1153022669206519822)) (node (lf 1080961229026328720) (lf 7315693645) (lf 1026943869403299936) (lf 140749300170800))) (node (node (lf 42334217707533) (lf 117111747322053) (lf 3293453) (lf 123157785346106)) (node (lf 14698373267) (lf 12396716465226405969936) (lf 3260777) (lf 846754801915494414)) (node (lf 11745468587) (lf 141302345441441) (lf 954865384644313146) (lf 101160438923284)) (node (lf 12617973941) (lf 7449927727) (lf 13690830878) (lf 972881979022901310)))) (node (node (node (lf 1597587) (lf 11585104751533025091626) (lf 8389566549) (lf 116559775957036)) (node (lf 3288604689) (lf 5973352521) (lf 3227941) (lf 14227914836)) (node (lf 15100813465) (lf 12691792317210304249880) (lf 3441021) (lf 140746883760140)) (node (lf 6936768500368374268044) (lf 62129454227529) (lf 16107044871) (lf 1153022670414479392))) (node (node (lf 1237127) (lf 12685058221) (lf 1007675) (lf 138550143057966)) (node (lf 84022336846697872777953286) (lf 14698504387) (lf 3473723) (lf 15033221216)) (node (lf 56628540203047) (lf 8389353549) (lf 11543830572) (lf 140746884251660)) (node (lf 8781505959233624260750) (lf 1958125) (lf 981901276059746388) (lf 882795692287361060))) (node (node (lf 1253521) (lf 1564858) (lf 141304157569248) (lf 12482723894)) (node (lf 5973155865) (lf 14966907023) (lf 3211609) (lf 8265123241897275113548)) (node (lf 12416524455) (lf 69825364418591) (lf 1135002772669693998) (lf 1153030365788028942)) (node (lf 3959857203) (lf 16980517101) (lf 125353386098788) (lf 1153024871048380472))) (node (node (lf 11611021453) (lf 8412634141899923931268) (lf 3195157) (lf 138550948364346)) (node (lf 12684894349) (lf 6107619411) (lf 3285391) (lf 846766896543399972)) (node (lf 12550758563) (lf 140752589619360) (lf 1135009369739460666) (lf 127550328799252)) (node (lf 34638441930775) (lf 1958063) (lf 15033171998) (lf 140750776565830)))) (node (node (node (lf 172037) (lf 104466222637226) (lf 7852433461) (lf 125355869110316)) (node (lf 10805715087) (lf 15638012103) (lf 3375405) (lf 14630469718)) (node (lf 11208532131) (lf 14564368537) (lf 3408255) (lf 1153011673955860492)) (node (lf 8707709974640019669132) (lf 15638241481) (lf 16912449543) (lf 855771895499833376))) (node (node (lf 598033) (lf 1135011022429913260) (lf 17181941996) (lf 8412553066105004310580)) (node (lf 10201784454) (lf 44535388872717) (lf 3547567) (lf 131956697071716)) (node (lf 1384489) (lf 8389304397) (lf 1080958477629521964) (lf 140747017977870)) (node (lf 62125695672337) (lf 1958059) (lf 1135023663390621780) (lf 1153024869840420902))) (node (node (lf 1006739467) (lf 13624713411) (lf 3211529) (lf 15033172022)) (node (lf 12416458905) (lf 130855441318030) (lf 3391835) (lf 9298140914424935563348)) (node (lf 15637749925) (lf 6510338129) (lf 1080962875676033076) (lf 1153049057485979662)) (node (lf 33538930286613) (lf 15906676941) (lf 1135039056553410672) (lf 1153029269363392572))) (node (node (lf 1171471) (lf 1630279) (lf 3326229) (lf 116561923440716)) (node (lf 52229017165847) (lf 5704818709) (lf 3359091) (lf 855787289937690684)) (node (lf 33538393350157) (lf 1876069) (lf 13691314252) (lf 7010555464011580047382)) (node (lf 11437260579116744491030) (lf 13577312605488510992464) (lf 1032222) (lf 11437260579116744491030))))) (node (node (node (node (lf 155659) (lf 1405154423310975000) (lf 1153054011731804336) (lf 1135026961187029022)) (node (lf 1140973581) (lf 1646665) (lf 3408159) (lf 131955086458956)) (node (lf 10551960982613844549654) (lf 48934106488855) (lf 3252619) (lf 999902478013808700)) (node (lf 90673421238057828838834188) (lf 128108474179749) (lf 14630469639) (lf 1153025968278323222))) (node (node (lf 1613957) (lf 68723570810925) (lf 17248887001) (lf 1080958476085805100)) (node (lf 1543675923) (lf 6107537483) (lf 3424567) (lf 123159932829786)) (node (lf 125905692565667) (lf 12765696389844703002698) (lf 9060139013) (lf 8560081960708442816524)) (node (lf 105015240155279) (lf 892971) (lf 954875280248963148) (lf 7010555471708161441828))) (node (node (lf 1253511) (lf 34638576082975) (lf 1720444884832075838) (lf 123157382692916)) (node (lf 3825410071) (lf 129756131049668) (lf 3342663) (lf 1032294)) (node (lf 3288670245) (lf 53332690034719) (lf 11678048302) (lf 1153012773601722382)) (node (lf 132503030849681) (lf 7584194637) (lf 1135026961925505114) (lf 882802289357127728))) (node (node (lf 13624270987) (lf 117111747289283) (lf 3195149) (lf 116560715481146)) (node (lf 1532043) (lf 62128917192777) (lf 3375461) (lf 9298167939321234718810)) (node (lf 3154485291) (lf 6510223393) (lf 12483338298) (lf 1044923081459761172)) (node (lf 93091568025198314593337380) (lf 1957999) (lf 442398) (lf 1153043563014766652)))) (node (node (node (lf 1335431) (lf 1531963) (lf 679987) (lf 98967589650476)) (node (lf 2214731789) (lf 7047028807) (lf 3211553) (lf 119860995244116)) (node (lf 10625756950164884619280) (lf 1777753) (lf 3375485) (lf 6493893502061884063756)) (node (lf 97318390243469) (lf 57731273252903) (lf 15301910628) (lf 1153018272367902752))) (node (node (lf 319495) (lf 12685107373) (lf 1024123) (lf 116559910174766)) (node (lf 10182981044251920580612) (lf 13758980235) (lf 3359035) (lf 138553095848026)) (node (lf 8412490009117514285188) (lf 8389402715) (lf 1105950) (lf 8191237151226128269324)) (node (lf 131404458745999) (lf 811051) (lf 1080976069815566412) (lf 8191201135623248773156))) (node (node (lf 1253509) (lf 69823216672799) (lf 17249050865) (lf 138550545711156)) (node (lf 5972893717) (lf 1062962225558880396) (lf 3342673) (lf 8043735291414593568844)) (node (lf 7046832169) (lf 69825364451415) (lf 1026916381612605486) (lf 1153024868229808142)) (node (lf 1080961229026295952) (lf 7315693613) (lf 123154362843232) (lf 1153040263674527792))) (node (node (lf 9887652990688889487364) (lf 125908377215173) (lf 3162383) (lf 125356808634426)) (node (lf 1319053) (lf 12396716473473078722576) (lf 3309929) (lf 103360737280020)) (node (lf 12550774955) (lf 140752589668568) (lf 1008908580172857402) (lf 1044936275599491092)) (node (lf 12349513892) (lf 8523735087) (lf 14227767326) (lf 140750239694910)))) (node (node (node (lf 1597603) (lf 11585104750433446281258) (lf 8389566517) (lf 11543429164)) (node (lf 5436088337) (lf 7047094345) (lf 3260709) (lf 131955623329876)) (node (lf 15100813457) (lf 15101272277) (lf 3473789) (lf 6493929530858903093260)) (node (lf 8707709976289488486564) (lf 108807456308923179341512744) (lf 16107233392) (lf 846764696245076000))) (node (node (lf 1368199) (lf 139100905971885) (lf 8389566525) (lf 11677974574)) (node (lf 84023517438318590189256710) (lf 1679437) (lf 3506491) (lf 131956428636256)) (node (lf 88858040197222780681601030) (lf 6510256205) (lf 954857688062918700) (lf 1153049057351761932)) (node (lf 1450033) (lf 1941707) (lf 1008922873824018516) (lf 1153029267752779812))) (node (node (lf 1384593) (lf 1564846) (lf 3416479) (lf 13690830902)) (node (lf 10805780631) (lf 16040845455) (lf 3227993) (lf 9298140910026889052236)) (node (lf 15637749927) (lf 15101321435) (lf 12080685108) (lf 140747018469390)) (node (lf 3959873587) (lf 16175177933) (lf 1080989263955099748) (lf 1044936275599687736))) (node (node (lf 13758505101) (lf 8412670170696942895236) (lf 3227925) (lf 12483280954)) (node (lf 12617777292) (lf 1744981) (lf 3375473) (lf 846767996055027750)) (node (lf 1417261) (lf 827491) (lf 13690830853) (lf 17180524564)) (node (lf 31339772698647) (lf 1974385) (lf 15301640222) (lf 140752387293264)))) (node (node (node (lf 303109) (lf 1548349) (lf 2105577) (lf 11543560236)) (node (lf 11879456911) (lf 14564270277) (lf 3457325) (lf 15033172054)) (node (lf 1351717) (lf 15101272265) (lf 3441023) (lf 6789194529629104635916)) (node (lf 8707709976289488437388) (lf 15638241449) (lf 16912539772) (lf 7969849211738563002400))) (node (node (lf 598041) (lf 1564735) (lf 140754468831420) (lf 112162266251316)) (node (lf 10134634630) (lf 5436448781) (lf 3227973) (lf 138553766936676)) (node (lf 2751782949) (lf 1567305452923551820) (lf 1135001673158066220) (lf 1153003977508569102)) (node (lf 11215841098488869093392) (lf 1663147) (lf 123154362794070) (lf 1153025969352065062))) (node (node (lf 9597722763) (lf 1613893) (lf 3227913) (lf 16107044918)) (node (lf 14563942553) (lf 130856783528078) (lf 3490139) (lf 9298167936022699835476)) (node (lf 12416589993) (lf 6510338081) (lf 1089590) (lf 855766396733407252)) (node (lf 64325524332597) (lf 15906676909) (lf 11543085086) (lf 1153030368875036732))) (node (node (lf 81604190059559036492267526) (lf 12027664485213765386246) (lf 3162391) (lf 13690912844)) (node (lf 34636831121423) (lf 1769685) (lf 3391859) (lf 882808887701962812)) (node (lf 33538124849165) (lf 57731139018789) (lf 14228168788) (lf 1153018271696814102)) (node (lf 1515577) (lf 13577312605488510992432) (lf 119852807929886) (lf 1515577))))) (node (node (node (node (lf 286731) (lf 12416622761) (lf 1153054011597586608) (lf 119855223881758)) (node (lf 2214731791) (lf 4899528773) (lf 3490079) (lf 138552156323916)) (node (lf 10551960982613777367054) (lf 52232641372183) (lf 3449251) (lf 1044938474623098940)) (node (lf 90673421238059478307602444) (lf 129757943210180) (lf 14630838362) (lf 140747555340310))) (node (node (lf 1105927) (lf 103916399665325) (lf 17248755897) (lf 98967723868206)) (node (lf 5570207763) (lf 1679563) (lf 3227961) (lf 125358956118106)) (node (lf 125905692598437) (lf 14899962058) (lf 245765) (lf 1153018271025725452)) (node (lf 131403519221903) (lf 909411) (lf 981896878013235276) (lf 7231916400593078714404))) (node (node (lf 1384583) (lf 69823216705583) (lf 1720444884831944766) (lf 125356405981236)) (node (lf 5972893719) (lf 112713499443340) (lf 3211601) (lf 138554572243056)) (node (lf 3825541157) (lf 69825498701911) (lf 918829990555516974) (lf 792711605111881742)) (node (lf 797232803100295312) (lf 7584194605) (lf 119855828156506) (lf 1153029268558086192))) (node (node (lf 1400971) (lf 125907840311491) (lf 3244301) (lf 12482953274)) (node (lf 1794187) (lf 62128917192721) (lf 3424613) (lf 1008926171754922074)) (node (lf 3959791659) (lf 53332287299617) (lf 12483354682) (lf 140748226035732)) (node (lf 93091568025196665124454420) (lf 8523751535) (lf 12482723870) (lf 1153049060572987452)))) (node (node (node (lf 1597575) (lf 94905178124558541550665770) (lf 13651140117477859147826) (lf 102266124582956)) (node (lf 3288473613) (lf 5436416069) (lf 3244321) (lf 123159530176596)) (node (lf 10625756950164884619280) (lf 53332287348821) (lf 3391869) (lf 1152999579327774732)) (node (lf 103915460010125) (lf 1908841) (lf 1106022) (lf 828750297735561248))) (node (node (lf 581639) (lf 139100906021037) (lf 1040507) (lf 123156980039726)) (node (lf 10182981059645284720644) (lf 1663171) (lf 3391803) (lf 14630764634)) (node (lf 8412526037914533249156) (lf 6107603021) (lf 783720902222528556) (lf 1153029266142167052)) (node (lf 8781505959783715651750) (lf 614443) (lf 1135019265344110668) (lf 1153024869706203172))) (node (node (lf 1384581) (lf 69823216607263) (lf 17249050849) (lf 12080627764)) (node (lf 3825475609) (lf 129756131000460) (lf 3424599) (lf 8265096220299510841420)) (node (lf 7046897705) (lf 52232909938719) (lf 95666572148782) (lf 1153025967741452302)) (node (lf 1080961228892078224) (lf 8389500973) (lf 1080987064931844192) (lf 1153043562209460272))) (node (node (lf 9887797105876965343236) (lf 125908377247941) (lf 3211535) (lf 12483084346)) (node (lf 1548449) (lf 101553901350691461164236816) (lf 3359083) (lf 846759199962005526)) (node (lf 11745452195) (lf 123709958062240) (lf 1026922978682372154) (lf 140750105313300)) (node (lf 12617949348) (lf 1974511) (lf 704542) (lf 1153049060707205182)))) (node (node (node (lf 7158066364012550996100) (lf 11585104751532957909034) (lf 7852564565) (lf 119858310889516)) (node (lf 5436219409) (lf 13490512069) (lf 3309861) (lf 138552693194836)) (node (lf 123156108083344) (lf 123709622493337) (lf 3359103) (lf 1153009474932572172)) (node (lf 8707655931444491223180) (lf 13282128667113555558440) (lf 16912449541) (lf 7969840204539308245024))) (node (node (lf 1630343) (lf 16980091061) (lf 14020088513050675347516) (lf 12080037940)) (node (lf 84023517546404981246148614) (lf 42336231399437) (lf 3522875) (lf 138553498501216)) (node (lf 783718705347707014) (lf 8389402709) (lf 1008900883591462956) (lf 675618010907705358)) (node (lf 62125695688749) (lf 1941675) (lf 116557293076564) (lf 140748494864420))) (node (node (lf 1384601) (lf 4765294659) (lf 3514795) (lf 14227767350)) (node (lf 12416393367) (lf 130856783528134) (lf 3277145) (lf 9298167931624653324364)) (node (lf 11879653541) (lf 15034212570) (lf 12080701492) (lf 1153040261392826382)) (node (lf 1482805) (lf 16175177901) (lf 1135032459483644004) (lf 140749837041720))) (node (node (lf 13758734477) (lf 8412670172895966150788) (lf 3277077) (lf 1080966173606936634)) (node (lf 18144022421519) (lf 46734814781461) (lf 3457393) (lf 846773493613166640)) (node (lf 33538393350181) (lf 843875) (lf 13691297868) (lf 140753058463764)) (node (lf 11437260579666835947542) (lf 62129856913457) (lf 16107044894) (lf 140753058463824)))) (node (node (node (lf 565253) (lf 33539064504365) (lf 2105561) (lf 131952938975276)) (node (lf 10805715085) (lf 15638012101) (lf 3260721) (lf 16107044950)) (node (lf 55528894341157) (lf 15101272217) (lf 3473791) (lf 7010555458514021908492)) (node (lf 1433647) (lf 16175145161) (lf 1089662) (lf 1153025968949411872))) (node (node (lf 598057) (lf 34638576148527) (lf 17181941948) (lf 116560312827956)) (node (lf 1253401) (lf 5167947789) (lf 3260741) (lf 15301853284)) (node (lf 3288670247) (lf 1826911) (lf 810743599498428462) (lf 6493974567954688507918)) (node (lf 11216124826914795094032) (lf 130857723052202) (lf 1008926172358901850) (lf 1153022671488221232))) (node (node (lf 1155211) (lf 55531042086981) (lf 3260681) (lf 16912449590)) (node (lf 14564139161) (lf 130856783495310) (lf 3342685) (lf 1008926169741606998)) (node (lf 15637815465) (lf 53332689952801) (lf 112159246352438) (lf 1044917583901540372)) (node (lf 31339638464533) (lf 16980484301) (lf 837768490630152222) (lf 972880879511273532))) (node (node (lf 9961376916589078724614) (lf 12027736542807803314182) (lf 3211543) (lf 119860458373196)) (node (lf 34636696838159) (lf 1745092) (lf 3424627) (lf 891816086956720188)) (node (lf 90671650296583557193433100) (lf 107598678076773038304280644) (lf 14228185172) (lf 1153022669743390742)) (node (lf 31339772813353) (lf 1153054011731837160) (lf 123151745466398) (lf 31339772813353))))) (node (node (node (node (lf 548875) (lf 12416622745) (lf 958515) (lf 123153758814238)) (node (lf 3288473615) (lf 5436416071) (lf 3522847) (lf 13691240524)) (node (lf 1318945) (lf 12617996333166656897046) (lf 3187075) (lf 140750105632828)) (node (lf 95119232770189) (lf 129757943210148) (lf 15033475168) (lf 1153049058022850582))) (node (node (lf 122887) (lf 12685107381) (lf 15638143161) (lf 11677384750)) (node (lf 1237139) (lf 13758980291) (lf 3277113) (lf 14630568026)) (node (lf 125906229502117) (lf 6510305365) (lf 1089566) (lf 1153024868095590412)) (node (lf 105015105904783) (lf 909387) (lf 1008918475777507404) (lf 792723699739787300))) (node (node (lf 1646727) (lf 69823216705567) (lf 14093884496544365527102) (lf 12080431156)) (node (lf 2214797333) (lf 1062962225558880396) (lf 3244369) (lf 16107159664)) (node (lf 7046766629) (lf 53332690001951) (lf 954858787574546478) (lf 1153018271159943182)) (node (lf 1080961229026328744) (lf 8389501029) (lf 1026943869269082208) (lf 1153030368069730352))) (node (node (lf 1155085) (lf 125908377182403) (lf 3260685) (lf 119859250413626)) (node (lf 1794235) (lf 12396644407632368042000) (lf 3457381) (lf 846753702403866636)) (node (lf 3959808043) (lf 123710025179297) (lf 918836587625283642) (lf 140749299908628)) (node (lf 103916265447589) (lf 8523735143) (lf 1080966172666970142) (lf 1153030369009254462)))) (node (node (node (lf 1335443) (lf 11585104751533025091634) (lf 8389566565) (lf 112161729380396)) (node (lf 5435957261) (lf 7047028805) (lf 3277089) (lf 125358553464916)) (node (lf 1297089471455625232) (lf 103971162662587912732344344) (lf 3416479) (lf 792710503452540940)) (node (lf 130303739076749) (lf 62129454243941) (lf 16107217008) (lf 8560118000500578123808))) (node (node (lf 1171591) (lf 16980091067) (lf 1007707) (lf 131953073193006)) (node (lf 47832447049751) (lf 1794251) (lf 3440955) (lf 125359358771296)) (node (lf 8412526040113757855876) (lf 8389353557) (lf 11543814188) (lf 999876089399083020)) (node (lf 8781442908838841073806) (lf 109412288176133264657432618) (lf 112159246762060) (lf 1153025969217847332))) (node (node (lf 1646725) (lf 12819316910) (lf 17248952545) (lf 1080962874132316212)) (node (lf 5972959257) (lf 14966939791) (lf 3490135) (lf 9298113888429124780108)) (node (lf 11342766245) (lf 69825364451359) (lf 1080959577141149742) (lf 1153029266276384782)) (node (lf 3691421747) (lf 16175177957) (lf 1135030260460388448) (lf 1153049059767681072))) (node (node (lf 9887797121270329483268) (lf 7822338331541218279556) (lf 3178773) (lf 131953878499386)) (node (lf 1548429) (lf 5839167571) (lf 3457387) (lf 846764697520144416)) (node (lf 12550791339) (lf 140752589668512) (lf 1080966174210916410) (lf 140750239547412)) (node (lf 103366442524836) (lf 16175194287) (lf 14630469662) (lf 999906875724660804)))) (node (node (node (lf 106501) (lf 12819341499) (lf 7852564533) (lf 123156845821996)) (node (lf 9731956877) (lf 14564270279) (lf 3227943) (lf 14228111444)) (node (lf 2617548835) (lf 14564368585) (lf 3383707) (lf 6493992581253686394892)) (node (lf 8707709976289488486540) (lf 16175145189) (lf 16912523388) (lf 1153024869437767712))) (node (node (lf 335889) (lf 16980091053) (lf 141304224653501) (lf 102266661453876)) (node (lf 83573018345606) (lf 5436448837) (lf 3350935) (lf 15033417824)) (node (lf 92370185240710) (lf 8389402701) (lf 1026915282100977708) (lf 855761998686879758)) (node (lf 62125695672361) (lf 1958091) (lf 1080980467862077524) (lf 1153018272770555942))) (node (node (lf 7379454317793767374980) (lf 13356277955) (lf 3383707) (lf 14630469686)) (node (lf 14563877015) (lf 122059348295822) (lf 3342681) (lf 8265123246295321624660)) (node (lf 12416524453) (lf 1843297) (lf 1008905281637974068) (lf 1153043559927758862)) (node (lf 33538661834789) (lf 16980484325) (lf 138547525812326) (lf 1153025970828460092))) (node (node (lf 7527046280383705464964) (lf 8412670172896167501956) (lf 3293461) (lf 1135009369135480890)) (node (lf 34636831121431) (lf 5973385237) (lf 3482023) (lf 846777891659677752)) (node (lf 26941055082509) (lf 811075) (lf 13690830855) (lf 1153009475603660822)) (node (lf 11437260579666835849238) (lf 62129454063665) (lf 16912449566) (lf 11437260579666835849238)))) (node (node (node (lf 1155205) (lf 68723570860085) (lf 1908953) (lf 138550008840236)) (node (lf 11879456909) (lf 15638143177) (lf 3375413) (lf 16912449622)) (node (lf 88253503491431971867082756) (lf 1008925627771322520) (lf 3506559) (lf 7231916387398939181068)) (node (lf 97318524510351) (lf 16175145129) (lf 1032199) (lf 140748226428960))) (node (node (lf 79791760605869320014184452) (lf 34638576148511) (lf 16980476092) (lf 12080300084)) (node (lf 1677910037) (lf 112713566560397) (lf 3342661) (lf 16107044966)) (node (lf 3825541159) (lf 53332690034775) (lf 837765197262700590) (lf 1153009475066789902)) (node (lf 132503030849709) (lf 7584194661) (lf 1026940570868416602) (lf 1153024870511509552))) (node (node (lf 1171595) (lf 97926090784102505085681668) (lf 3293449) (lf 1032246)) (node (lf 1532051) (lf 62128917192781) (lf 3318163) (lf 119855223881814)) (node (lf 15637881001) (lf 6510288977) (lf 123154362794038) (lf 140747554865172)) (node (lf 64325255864357) (lf 16980484269) (lf 12080021534) (lf 140750105477180))) (node (node (lf 783705509597364358) (lf 98531217821732469624815622) (lf 3227927) (lf 123158993305676)) (node (lf 52228882882575) (lf 14497259716) (lf 3506547) (lf 103360737443900)) (node (lf 90673421238059478307651620) (lf 107598678076773038304280612) (lf 1089622) (lf 1153024868766679062)) (node (lf 31339772813337) (lf 1085498367919587504) (lf 8456421406) (lf 31339772813337))))))
set_option maxRecDepth 524288 in
private def p14033 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1426284864b0c3e0874338483380b601da3c4c2a51065021e04380850f111cf604980890e79226e04d81a30a2913c614a84f0822f045c08f4899831604aa44bc0a9112b11c423e489382de21e2448c1471069223e2338474911b05ac11582189117091c3374889823a105c1bf4887849611121d6c3ad0429221612688809107087c272488187d6111a43fc169077921f608e81e290f7049c0f64879844e08620fcc13103f11296252820290ef0f9c439851b101d21d6093838690e70dd427e4675847e19d2438c1d303f112d625a830690df02bc417c2ef105d21b60e9820e90d7035c05c4869871a0e1a433c47108b12196154883290c7059410e821290bf0f7c11b843e90b30fc41de45078a0e0ba2420c2a9064920ce1f08075059113b62768306899f209c21a44b5899e12d20a9c1530269201e1eb84388dab018416c451787ae0e1228ac05f00fd029e05380d5016d143e0a0845a89ef074410743c9879213da282c2a50a070f644194501854a0b5227fc3dd087113e639f80f70e7513de12e825e89eb059c10a42d7876e0b5a278c2570501018e016806280c300bc03044eb8482201a274c42d10bd0fa621683e889cb10c428a44e180521b521bec43110810846218821084bf0dcc1be40a9803202a2090c01b0241047e00d811e803b007412f4261803a0982035c01700d501b600b806c80df005c03740b5805202d2059c029016502c601480b080f7009c03d407d804e01f2099c02b026502b600c80ac81570064055427d805a09f213fc02d04fd09ee016827a88c3145c23044bd89e212f2249c4f10925119e2788466899313c4274449d89e2127225dc4f1099112e628184ba892f140c24b447f8a0611fa239c50308e5121e25c8486899f1384267448589c212121d7c4f7075d137e27b84f48943141425044dd8a0a139225bc4b709b912fe25b84be89af12dc26b44cb896e132a261c4b70985136626f84ea892b137c24a440d8a02103225ac4ff0819118627c840c807f118401f445f88be00fa22cc459007d10be25a84b90a42111a205c34f048e083c205842d04220eb41d484470a32143c26c8322841b10c4106421588620852107c431041d084e2188212864710bc191437f86e60dfa1c0c373070110061e98400845b05ac11640bb806202ea40dc14f103520560a98814826b00cc09a4137806604da140c035050104ae010812a817300c405c407f805e01fa03bc01f00ed02de01880b682530084094412f804204ba096c021025909c6011827084df008c1374275804609d2139c02304e509de01182768fff10ac3ff484f804221621e7c3cf109d06561ea819490c305e40ba871890bf09341a883e88dc7024404a878c80c70a1c371406180fe018403183bc90bb03cc02e807688930f2c08e817e87d30fa422446db86361b6a42dc3ed054a0b6a42cc045001604b2165c42b0595215e3fb84e2895710ac25548218192208242ac02305fd214e20783c7086b10ac21a449b89ee126a428c7ad0eda07743e842ff86260bfa411c2270ff700840f6451582ce1fea200c3ed080112ae21a88230a29115e1a584408597115c25541bf859615d20cac01f004206fc0b48194901b203420641c5809201340e2484f872e0e12273c4f709cd21362f288438496194222dc50308b600fa371c2eb0a0f210c01f447b8a0e11ea36dc31d00ad13ee28784fb08191426284860d043e182a284c221044618da22ec45d007d134626884718a1211c236cc48d021d1b3619586cc8daf0cc419585a68da31b5c19c86d08d9b0cc419786cc8dab028c05946d3865e1a32367c6d30d9e1b5419686da8d9f0c9c19486ce8da71b8c36983330db1212e42286c8894714142514849882e13f628284fd0819211e244846b8a0e11aa269c4d30a061232422c67104821972231c50908c5207e06d80a100ad171e2e385c900ad117622e80ab09e211d226ac311007e207c26a484388b6140c26344918a061242420c16504420842068c0c301a20c1a41fc0a10229133628284cc907b12e425a48258862090441245158a2a110a41dc8090a151c760bd871c90730f9c22041f9815e07e241bc2a505850a7614e8056906b207c01f450d891a129628184a48953137c25444ef87a60ff21d7c4ef075d114e229850c88af115c2858434906709b416144ed89da1332223c42d088d02ee05380ba90630f94220482f861a0c1a0e4c15d0389071e0e48053038d13b6282851a800f0a9400344db88ae13b41d7445588aa136a18ac31500ad0aae28784d8854f0aac1538014900b201426c422d845a0f7c0c9482d8fee13ca003c3e1000d20ae1f28443885a110a414c3d7070d209e4118514904b074c1064441885a1102411c5170a152086100803f094e207e278845c903b11c4284848a902b0a6440a481b823204aa003c16b07790006003800105f2097a40ac033102920660b483e1102f0aa41de4815826e004c1404813806a0a6402b47a18f420fdc3cf481181b20452260c5070981203e216824b0891203627e8505095d202e1a988009013145c2554807885a074c10a87fd088520162298518900710b412283eb02ce111c3fe82108ff30dcc20b83cb0ff1040e057810290030abc19247ff88260f341118434888b10b422247fd8a3212b628784ac8ff7074410647f9823a0e023fbc5170a29) (q (ReplayFast.packedGroup 6 0x139c1e44899855e2262449c23b049a224c31541c989de239c2008789013e0722482c3491109240e4138446920308841324897814602fc44b480d885a074c406882491ff0f9422344b585de0c3421881d3015e12d2409c0c7102511061f283510881028605081cc91fb223c23b48d987a2112c21c4497868a20c223fc16d11b1002623f8497001101ee02c807a90b3027c0e644ef87da13ba0b7c16f10b123ee051845c91f30f4421f48f7846a231a47ac21f0c990e9e12383a680270f6400948f387a60b1a1e4c415079122261e5888882bf00bc0af48f1818e117221dc3df087523be057878291db0f4439e48eb846a10f2470c3350d09232e1eb88e0916312bc10940b3814602ca192c325076610fa1d6c25704e10aae25682ab0759220e1f682d89013232c084431585fa0bec1358314824f21d44588126875b0eb419144b384e20bf21d7c43102ca0f141d7445585360bf2205c25b05f90e9e20587fd11050a9e41e852109661154178834b088e0e9c19141af877606ba132c1d304820e8421a8809116d065e1ec82a704ca00520b5c16b032d099613282c2916f0e8425548098a160ea44048824913f0fb447546dd82ca22da2fec80508ad1036123887682cf09141f58167113d0ffe40484e287f30d2c2fe4243848620ea1f7c3510db90eae1f683fe874b10b41d2840d09fa20f428d83f8874b0eac1d243d587de0f52475c061080123a63f1874b01fe1dfa473c3d309510b1e15282c68163028c05f80b091cb036c08a48e3853609da470c02300420e2246fc2a90591237623984c691b70bbc4394847908e042a058c897016122f640e810a8027004c13288bc91b30fc415783bc91af0f7439e48d580ea229a469c2d5102f0b3414a82c48323008400f819085830f4c40b42bf857e0b041de48d188c2138a40dc3b1076e0b0a265c03f09960b9a086c293021906b640d81ad0362055404d46d587720eec36a409b8136073245ec389117a04a2459c4e709be0dfc0ba83fa90db074c178880d10d922be07082b185620c92451c4ad042922661f6835305b50e8e28583a907450f560b483d50779220e1a78444907722bc41d888290ef074410e88b2861f033c18746cf81821b3a269c0c71145121e216887688130d44243410386a2040a16ec0c105b90e961d2840889a3074c268429d851e134a08bc13b022d057e0af829c82b30d4c1b7412d82b204b239ec235087d0866114821889c3055444c40878112021a04ac0950e79053e05f84e080b7025c02d4135889a13fa013c14f0269003e013800e80230a54008481b8042206a45bc241116e2092268c16504820832065c0cb09a110ee11b843a8747202410643a187420e8c44f48cf87ba10fa466c3ed07fe0ecc16d419387e20b62096c383025900ee04d851480730ec41dc8192800700ec01c800291971274247418587da0a941e983bc81d303a400a406187a60a9442d818501360182464c3d10871231e1eb843e843308641da843e890f040c2438521101d0b1616282c907b20042462c3bf04bd11de05f8476872b13c4099425984de231412c82d4821b04341ca419b857601b602c808300d9061e0c383bc832306441da819a9027204c05448c584ae0a5413748c385360c7a460c0db0132045203ec08300f92286055881388e2122c08446d18916043a367c0a31145007615b801c892305644094121857a01b2001c03d02ee228409084910926119423a806b000602aa366c14f1181117600c845c8d970064065829108b9134e12a838b04f9016e1f8805a834b069436786d1066a0cdc36541a58d9a1b3a0c2c19f034a0ef20bec17d07460612187c36105ee042c269830e89a302ac268830e9147042c40e80aa909b2134339865f047e17e2426c84d0482091c2f144d98cd2090432c445f848e177a15cc2b9011e01ba1bdc1d9019202a2139c0bf014602c208bc1e1022d066604b805b80b601fa0a8c021003e066209bc45b08b2119423888a2821b136422f40d588b60352072c41706f6078a070c0e501c20052007c029001e1cea06bc3db070902de0ee87388023095c139400f805a1d4400780d7052e02dc008828081ab1234086400f80561d0c0168751102a003c06a8428801f02dc40a800f0852054409b48c1823204a245fc171043122f61c4815907090f861f081989177026428a44cf85e20c8a202c4cf0881100e20283b1080522e60e784608db3116c36c419787b6065a45bc83d0a42110a45ac2af05a90fe622183a904190f0e1f283c305be0fe2459c165041922c61c681b307f50f3e13683ce826b046409a41038496040a093c12707b6064a12fc38f04bd22be209821f086921d61ed887490ff0a941f8887e859b0b341d982c4915b0a1412a80ab114a0072091c12311570f6c1c348a98126131c17342dd8116005c01480a308b90b5e1da83bb05910a7606c8099053904ce16b82dc801302c40048132914f0ec41db82c890ff0f8443f48a5897e11e2419c145003600a4061883489530a941644495812e20ca23bc0a3015511a623b84a90405047e01d8039007a047c24a847708d2228e054800300d5228601d8039000a00240358895911e02aa23ec47d08e202aa03ec05900f911b635b8687066e1b22059c0a9112a02ca03ec07d08da118c03644098812227e221889d8ffa083214ec0230539) (ReplayFast.packedGroup 6 0x16841aa82af05b2064c1f183ed0a5600e42e6854f0d7e09341f48519095a114c09385d9087e039c39e82370ade156443b8538824f049c42983350ba616dc0e583370b55049e19b84330b5621940738539121a15ba01cc5a1006a00bc09983550a560abc16c83e30772064c124804300820114023816302ce16ec2a485cb09d2147428c84e709be114c0c085cf078210d410d81270b8e0e3c1bf83891166046c0d980390a69049e1e080e70ad624341218535024e155a0c0c5bb09d2147427381f90b9223dc4638557043607140c041f9871e231412d82c30b4e0f2417e85b282cf00bc01a82490b4204cc1aa82af03260b641f1852b02c6163419e88390a3a139c28c8167095a039c2b282470b3610fc39e821b041e200c0e8853c82cf0cd419b857907820b0c12d825f02ce2194299890d0451059e0e5886501ce14dc486856c82c7168401a802f02660d5415781930492101c0b185cb0a9a07e42eb843f0436059c073866c83f30cd420783370b6a17440e585a882c7101c2d08035005e04cc1aa852b055e064c0b185bb0a9213a4126851b094607e42af418181ce15aa0b1c035005e04cc19e85a106aa14ac15781930492058c2038181066e151407388250acd06064188519095a06042a880e70e7a217c29f853d081a14b20c0c407030210fc073821b02ce15920c0c40701ce20942b84163806a00bc099833d0b4220c428e84df09360d5429582af05b20f8c0c982490592019c1668865045a154429d83c502c606d40c083fb02360e341c783870ba908b619a840f080e0cf407382d30a0608b4412854685a7101c2a588250ad90b3601a802f02660d541578249059203bc46742a984360e9a127c22f118d09261d883b305b108ce17c80a3017e22b2116c2a90a0608a6073856883970aa428141bf900e108c28b41718a0204cc02d88a681d3007c0b880e8832b0b4c16783bc83230264408415184aa0a14130404f878a058c0da817e809b006c448404b83e209ca00fc01f0b3901263df872502f61ea2011c41710f900861f683531169007e0ca801f0492156a00fc19504520f64011858f02a2012402681cb07d610b400f8021009614bc0b181b5009e0f7c2b1855b049e1b7438e87a2809f161c465858b0b1e0544024804d039600842a9811d0f52013c467857505be1e9a027c21b086e06fa025c19504520f64011858702a2012402681cb004208cc0c8822d0aa6086c2b184e5107a148448285268047232c2c5858f02a2012402681cb0096008c0278855026a11342bd857504ba1f140da82cd0a5d0b1e226843c85430aec3e14229858e165c114821b11f108a622583bb032a0fac150855311f208a42b186dd0ab50a86465858b0776008408e87ad054208bc2b142a1832a07160e88166837f232c0b98151003e008401181c50aa6162c1e5811d076e1c5c3d282a1056a06fa1f0c22f11f10eee1dd82c711f2165a1ddc2c70776165a1ecc2c70b2d0eee11b852e84670544024804d0466072c0c842cd846e0642163c2cd109215d2112c221088506560a8854082eb073c3d8415182a20b1c0ba8225032a05a41dd859d0ab6163c2b18597116e209c1ec415182a205d21ecc3d9003e0084434833904360f842ba4175858e0eec2ce852f0ab60f640ba85971202136a0bac52f058e0eec024801f00460134465858b08c2235c2ba849904ba05ec0ba872d0e3e112c0e64461858e156c1ef856303a6167412083bb07b20e942bf43d9882a10442c588cb0b2d0e261f283fa858f0eec01080230aa6248c163858b11960e241ec8597067215d2163c52f023a11842cb82c709330eec01080230aea09743d9844d0896161c24c858e88c314bc08e83730776167411188530a26144428584e709421fe42ad8419085a073c23082f503c9248e49182cd0ae9248e42481510b2d212619c83ba9047059440644db9046158a069c02901a50eee26d83ba8ff70f941e0840481cb03943fc42c7803e008c1ee82c68f630dcc42444db80460bf224cc2df0f610f7e11487fa8777013c025804d009215ea112c2250ff50ede1b984db093211221d6c44d08710b3600f80230599054611b816907be05420d8c033005e0eec1db81b0852b0a541d6490d879a2432490c1d30429247e048810e923b0a1c41a491b851620d2368c0ad08e21b42059c0bf016523ee233806a81a702fc47d40b981a602e2301c32d0672180a48cc05900d5245e15d806e9013024c08541bb819a024440481ba90cf02b4016828b10cd08f6339823d0cbd0ffe44483ff10ed23d636488f50ce50156029805502292456063810892270fb401a802f110b0a9416c43fd87da0ecc1fe42d5852e0b52248c021092121c6073866e904b091c44287fd09e915ee2bd857d00ad0b5e15d807c84af0a9412b82d8813f027c16b42ab8a3212b428d84a10a3a126c27383cb02ca074410e8417023a2224412817f03c624240f28381051e052c41042a7847e21c210ac34b05e20a9c15582150a320ea42234907920e147244ec351088d14362038434874b0bbc1d242cb8596084a255c50d021d110e2558443080e227245bc241105521a61e084348f231dfc07a874a874710dc43483fa87430e8445b83a308691df63a4877d01ea1e42488c3d3106d243e12282490ca1243612382210955242e12586569213060c046817e920f))) (q (ReplayFast.packedGroup 6 0x24c0ad4059851a0982026c73112321d4a01bc2b900d601643a7400385f60c4c01b80db000601340408767010e1c9408a809910d60252043c0eb006d02060408036809b013442f82dc8103036c41f403785f6021c026823101e601d4272887500060754179808101a607b40c5876705fa0f7c00c829503d602f406e80ad013611d401b878b0f9203a43e340d3809a08c42744087809a08c4079800303aa0bcc04081ed0316021c281809b89ca000c0ea878b0f921f3c3de83630405020611884b4809b013417d407b89760aec173404d809a01ec04c802f01b6034c18b805680f70bec02680b900061394026807b07e6034c050808101361d9c04ac2f3012a119423984770ef5026e212809b03d1020617987230e4a02e4040814d084a1c6a069c09b09d10206040870e813703b402640958e8e066c3e440818e161c8c39087130112034a03dc0eb009b0bec18983f309ca01ec04080f302aa0bec435800305e612e4026408180f603bc274407b85f6139400182f307e60a0c079838100f613ec435809b009b1d9c0ea87c90f161dec049804d02c501ee14180f3044e139400181d505e61434288835b03aa0fcc0e381cd010202542898095033a0754179807b03aa031c05684750032003c1b484ed052620d40a6877d03ce0d8c27c407b818e02b4237846b09b60d8c03d40958eca025412880fa812b067404a87390e220edc3af45138f3e1c543bb873f02c6223c0cd451190d60bea286c381050613ee079823505bb0fcc22840d38526034a026c475018e1f243e787250ef60a4c01482dd009a05343d481e70f7913e600780c709b602b41b4847508ce13b4149804d0e32066c3a044ed8ea603d43c2428385f6000c0ea82f307e6216427c850d092a0acc27d80dd03d60a0c3e4878b0ece031c056836309d9143617d84fb07e6000c27c885903aa0bcc281c0a706b513ee07781e889f303bc25ac42503d107ae017809700ad056e0428752812b1d941b18772810f021c04a874481f703ec25a873482ab05540ad81ea89d313a40f444ed88e622a2272c41f05f50446088811300ad0d6e3c5835b07230d8c3e4435b8e8e1e2c3b3877b010a03d426d42258d560ca43424179866e0cac33e40d986621a8a001c2fb083e000a064c543036a14c2001c0c906b6036417980ed01d613b427283f702961dcc39887df011a05e405c878501a60894141828b072201643f880030ea600d43da809902ae015a272c1d50e661dd404687f50fca0aec0bc806f08ca11cc0b180b90f0d0d6e27687a101220bec0ea82f309f213ec1fb8773018e13941ad80ad0fe21fcc238886b09161e1448a80f505a21d4a27dc3630fe913e63d084f907ee124c3b944f98f42124c3ba44ed85f6109406444e982ae07b2272c019029602440638866840b081402b40b5814602d226dc0c7117a02b2234c28b01a50da63c380f50eb103ee07a80fb0eb5032623483f701921f541b483f303d212e611a8450805b00b448d44ab8c2e06d43164493818e02b440e891e86d3032423483f70faa0da423483f701921da41ab81d505e61e3437180c70da10326179849303aa11a40a580c8892712ac249846907ee1d82252c1a9004d124e0ea846902960334179849303d211a4252823507ee0fcc2288772894b024425244b581ee1cda252c1d506ae080a234c4ab08d21e3c04882f30ed6031c0ea84b488d312e406181490956075417984e50186052423484db094913963b1846988d211da252c0c30292247c252848c897305240ea82f3019212e226dc3630ee112e605d875c896b02b4238848b021e0d8c3e944ab81da07a21b4c36905f512661dd863281930324249c4690159118606d88c2877b22940a8422591fa01aa0bbc2f901a50126024886102ed08361108165079a1434106416982d20f6c1de412182ca0892000c2b7051a023c17384c7098a12e423180010241007612a801c88ab17b42fc834b0bdd04de00c813687df036c18f43b781820eda0fdc1fb07de181c370834d0dc910a6123887707f31ff447f43ef87f20fbc30043f9869e0fe2072c21d01c9080e0a680cd0956080a0fdc1fb06870d241a383430dbd07ee0fd8605067e17fa0fdc345068217ea03dc75300f61cc2072c1d107fe21dc1c684b1095e10a427384a103f60392132c413043e0992223c34911fd110e076843c886f052436c405180a20822219c38f11110e9620c81d107490fa61a283e78fee20c21f1c1d10f610f7e22a82fa846f08dc19783390cf90f66051837a8793005c04688348777243c31382410c510ee62268806876f020c423807a87670914440438787ce111a1c0c31305f50b4e1e382d286ff055c104431584360b1a16cc351015e13b416c41af835e064a16cc351101d0b4e2078380859b198410f863a859307cc0584117822e078424982c388ea058a00fc01f0629065e00f81968543007c45740e1803e038212fc01f10b9092600f86da802b007c00a4057803e015a121c2bd054108de34583310cf108b610381e882ef1c9c0bb87ac84530dcc20b81cf09f507e6481886881fb13e407e80fb0eed049e1a384b481d300b4093406580ca03a20b1c0bf02c501ee041807a838b10c44364181877e22ca0b3c3b50da901861f6806082bb007c14f815d103d058e05180a8824f024c48e4039805e00d4099833d0492) (q (ReplayFast.packedGroup 6 0x1d9c03382f7013a1f2a033c04d0f1602e43bd80bf0161016e026878b01721dec03387cb018a08cc3b3805b0f9a01f418187c705ee03ac16887250e8e02c60b487c880fb1d9c026878b00ce1f2c05c84550ef5016e3b380670f9601343c580b900b5019e033804d0f1601ec03e8276813b01343c5807b05e61184101407d8f9201343c5806700f6204415d804d0f16026403e40678f7a0ae43df804d0f1602e43bd807b0ece07641ec80b1059211d40f887b708ce1f240338725013a2392033c0670966066c02484a50e8d0ae602680ed0f1509de392809d10210136026807b072217c212fc1d5041108ce05c877b01461d9a0d3c337059901ee03d877b034e21ac3e541a786160dc403d80b90ef501ee03d82330f920d5c0758725062e1d9c05f80a3034e1f1c143825985760b9c46e80aa834f069c27887c48467069c3e282f30ece0bdc3e58367053608cc07588bb07e2096415282c502e108ce0d387c50ece0bdc3e583670729069e3b387c906ae03ac000872482d322540cd40fd81d61c9203dc07b06e10256248804880f71e2c060804d0f920dbc1b4848b08c611c403d874703361c9407787670f7e028c0b1837b03aa07843de87a901ba0dfa03dc517009a03041b4848f0976024c1ab835305ce0acc15d8725092a1d9c42f86030d9d016e3bd830108a9013608380bb012a1dec07c87cd0f92145c277804d0722016c087872500f6123a02dc0bb0ef603e43e68107012a0ae404b805b03320b3c16881a9034e1d9c3e387b702d204ec3d480fd00ba0acc15f823282d302ec3bd8107012a1d9c05180f90f9a025c16780ef0332016c29787c90a2e13bc014804d11e2132c17982f704060acc3e5829b04ee05a412f452f80321d9a28bc28705a21f1a277c0930f9101360638766806f02040268081006d001e46a800686d7113c1b544a98b7e17042d88907070d0e762dc85c3065a16b2124c24909520e741cf844f09de0dc2124c8e709520e7c4898073049113be48981108953113c277447d8e8607cc39d430d81460be405540e58cf6194c46c868307ca0c3433c885f0c1e0394340824f118e198410d86dc81cb236434180030c76217c30785730aee10b4072867f068a20c428d82ab02ea198417883a381ce19f2072c8d90d06000c31d885f0c1e0b1c2268313045e198412080e4861b194c177830d0cfe0b1c1dc885f043608bc340860f0a2e1982186c2ef0ca6236434183e5061a0b642f4416782360e8a008c3b5095220dc039801102cd115606280a3029e0bdc23e43fd8a5e115214fc29f07fa0b52297c52f0d5a0d4434c452f869e0d3435040a7814e07a2296c0af0cb9149e125882a881f104c20786448a0f0ce434144e3849619721e6c2470cc5014e149805286470d2c19142cb843e0b2a141c41709c5020e0338082847f0d1c43741bb829206ea0e2c23f038904861e6812084c3098414186d7066e169227ec4e101e50fde1a98236835f0fc40d743998fc20d7c3ef4195834e0652176c1410059014e1fb82ec80a3014c028431f81ba0c7a0c1c11d0796060a135c2870a0d035e1cc826b01ad0c8e1788322842b074410a44ab83a613f21d9c4ab0d6509161d987fd0489145e1b9841510450e6e1fe88828107022c041873e841b083434a4299873613c447940bd817a0a6446640bd87da02f416d45138bbe17dc10f85e485330a6409942cb8826074416541098182042227ac0a311e1091612284f48a230f7446f450d8a1a196c33a86088a1b196c120851086c314341af83610f31144612585e68a1b1fa41b1879a86470f942fe832289c70dcc21881d111a21fe21f4c3e909c50f8e21883e28a071a1c196869689f70ca4199868a89f30ca434344ed86521982274c66306661982272c0bb11dd083630882210cc5081e28c84ad08a60832102c2070409102e205836106c61f72205c79506be1e4a14ac6b50cd2087c321422588161fe20bcc1790449079e0f3829489b70f340b282ca815b00bc0564499848e12620e1c3ed110907060e081c300ad136612386708757100421183d307550ab615681e70d6a0cbc35144b9865e1aa225ac66f048a18ba24cc2ab070d117e26c86b68777178422f85dc847b0eec11e849886bb0d742f841f987ca07e2259c08f122d11de1208920816b02fc05a439b87da1402092c39b02490f7e12383de88d717ac19385ee87f30cb42f743df87f2083a1dbc29b04b107c63e0877b03e21ef2119c2330f890da61b18808835706ac0d382be857b20ac4168388856f0af439582b70e5d0af615d82bd0fdd049609288aa86b700644104317811a023c3e442dd8f221e5a15cc77b01ee1f02045c08501161c32156c68d052b1a54195868a83270a940c9428d8c2e088c321428384c216b419485c284c3169c2e783310b7908de11b86950d0a0cb435542038ece0be43e2407d80fa1d1a0f3c335064e1aaa03bc32f0bdd017602e807681ab00a406a418f87be063a0e3c1c70cfe238433c41c7838e1ad419c868c838f0ccc19b8694831f0ac442084b2830f091c421415b8446183a06cc0d90cfe19f4195868481b3036419b83290d55036606c86b481fb063c0c340fb8d0a0b7c35a40d3882621a205ec133055a0a02056c0350265026e323838f0c8902563c5874701ea1dea043c0fd0e9a1e7407a87828103023c041875280d7) (ReplayFast.packedGroup 6 0x2ec3768029011203d407b86e90df2226c37a8091007e04f40a581430de61c1437881190352054a045c0a30dd5022604486ef018e1baa044c0b90dda02fc37540878be217bc19585f681071a6c1a886b6810309b40df4005805205140ee813702c6047c23a800511f501f6123812080f7140c03e813500f501f634b83270d6d01ee364806d865e1a5a031c063045e23e4349406390be018c127868e80c71a5c031868b00da0e3c3484075845e233a036c341077e01b41f384f280db0f941e183fb0cf20f7430881b5054a05bc3154065854a05ba031c00d0d19015e2068247085d011e19683290d190116123844680830394343400b8016081201cc00b038100d600581108067002c03240318016057200fc00b003d00be00581968057002c15040258016038200ac00b0029006e0058056801f1ee40f987d0801701d400580390b26006c2cd800f015a0d4c3c4807a803710ec007c041006a00cc0178045039a01340d780c8801b08bc163400b801a011c005800f006a00bc44182af036201f4040852a801f244c2bc400b801a01d43b7800b03aa003403a87eb006a1f9c143802f001e02240188783008e0fcc0b1847509760bac19b82e88017003403a87eb006a1f9c143802f001e022401987bb00621e0c02383f3004a002c022876f003202fc00d82e904d6131409e813b08c601343d7806d0252062c394401b806a1f9c143802f001e02241f9801b0056131c19b82ea805700c43c180bf003200cc3dd802b072e1fb200dc84f0f5e00cc3dd813b003600d43f3802f001e00c43c180250ede022405f8063066e09aa040c24d0a85003601a802f001a0cf4099400d801a011c017803511060abc48985af00fb0cc42e2404791b2166a006c913006a08ec03a800d005e011c1cd8883071a0e5c1578271119201f417f826080fb0e7403e85a5065e168a03ec331095101d603a803880f71614198857880eb02b42c685a1089a113c2c9859b067a20e428c845306a61614198832f0af215f400185550ffe1e24298406180c20eaa037c41911b5016e02d880b0529019e1f5889c80b7142402d806f10ca0d5c47a82af00ea03ec362806707aa074431885130692091203ac05b11ea01bc28482af0a260d2403a806707aa0744122863080eb016c1ab845111ea144c26c82510fd501be02d867080d70cd433140678c960144320805b8a12202c14a8865034d014632585090f120cc4166404383a6091201bc149029a0fea016c669074e1ada00bc2a30645003e39c8043006e003c3a58031002e021c10b8564802f010c39f8017005a022a021c00f01da1d2a00bc0310e76030400c80170e9200d43a880330e8600c439d8043008a08240ea8163016611d418182ed0eaa109c3ac40378416003c3a580170e9200c439d8043008a00b438680ed0e721cfc041803704a2021a01bc0a304be204a016c00f01de1d2a007c02d0e7e03ac38680170e9200cc3a180310e76010c39c80510e8200dc1bf80310e7600cc3a1873900a21d04005800d008a011c0ea816308ea119c007812b04e205cc159808100dd003e39c80310e7607540b18475099200cc3a180510e8202fc016873f043600d43a88045001e0de443d83830eb205041c5828b07920e4c02683f3014100de386803703aa016a01bc0310e7600cc3a180510e8200dc427405b8e9e00c439d816308de130401a875104aa0a14018873b002e1d24019874304f60a7402d875880a305ec08b40378e9e00c439d80bf014600d43a8837905f20ef4055402d8436041c0798037005a1d044278045001604a4019874300ea062c026813d01221ce4018873b006a1d44028874f050a05da028c0350ea200c439d800d008e0e0c137875905e611a2016c0310e76030401a875100661d0c00d813b0e7201440168474806f01ac0ea80310e761ce40b18475097a119c23880190182041c10d80350ea200cc3a1800b001e0bb43ac80670e8201ec22c813d009a01f43a7803706f20be40a8403780661d0c09e804d0016011409584e102e600dc386407d870613f203dc0350ea20a2420f875480cf0754018873b0e72058c23a8019018200d43a880330e8604ec016c0e90ea5005e01980310e7611f403d801700ce1ce200bc00b008a075405b87410252005c0c6874b03b21ce200bc04503aa002c05b8741025201ec019803108fa1d0c09f873b018600d43a8800f0e1a005c39c80b503b212043a58189009a02341e4802d050a1d64096874e80f700c439d803308fa1d0c09f80c300f6129c100407b806a1d443a98287006600c423e85230e760c143ab83030eaa1d0c09f80c3001e03a441a873f06ce157c17282e10ac2070c2ae4067912e02d202dc303084e1d52028c1e102c500ae015850e809b01343c580b90ef6016c02887cd01fe1d1c04c876700f6019c17b88e50f95019e026878b01721dec02d80510f9a03fc3a38767014601ec08087c103221ef445d81a90f6e07cc06180eb0e4a02ac237847908f612dc05a8305068e0d343e3833b09e2090a028c07d00ce1f1c026878b01721dec03d87670f920a1c028874711821f2c18182f706be032a028c04d0f1602e43bd876701d61c943e480ed0f7e02fc03e807b02d2066c17b84650f9611cc47280a906f6075402887bc80fb0134119878a80cf01343c58233009a1e2c07e82d10e8e)))) (q (q (ReplayFast.packedGroup 6 0x59410e87f9111211240c183f5056a0eba01dc7ff0c3100ce296869e8017002c0f4403181ce1a8a00dc01b0bea006401888d9010d00c600d80210be9006e00d80190bde009c294852500620c4c2f885ed0bf20f9422b83290bd2233c04085f30006217c11785df0bb60aac2f240318036009c01883130be100c61ab8019010d006e17d80268033006407385e480330064013880b0be2006c2fa85f90bda125c28c84ad0062074442f803c8033006c2fa8027101617c42fb8451066e17a400180e710ca08e400c40318006177a00dc8d90bee009c01885e9030a24441e7816104c609a42f98033078e179416582fb0bbe0eac18c809f02aa006a018c80b066e17c2013c5eb007600c4013403b80760f5c01f83ad0be100ee01d85f1007f00c42f483330bd500ee01885e90bd617cc12e885f0bb617b4177844d11d6177c14185e501ce0fe2018c03b01ce00c423585f0807b218c2ed403b8bd600c42f8803b007a23642fa403d8bca00c42f885eb0bf20f9419a85f707ba10fc10d885f0bb61b742f1403b866a17da018c5eb026a17dc03b8353108100a6227837080430e04010802911b21a52010c029049219e4198868b089e0fb41a9802106d60ac414f8280805300a418d844f006200ec01a839f080500ee12482f311b2113c0ac8236806300a418e831b0072092417988d9046e00ec44c402986d60bcc46c824907ed009e2fb83390bd1000611c8509000100762f78657015e1a6200cc43d00b6000200ac4310955003e105884a8013224c1e6400581c60052000c001011a00040758727011e1f7a000c001073200043f080bb0efe1db40518029000a002436587de801302ec3bf876d014602fc00280ab08f2135c00087e1007a0c42002c00101121f82000c0bb0efe1db405180bf0e1200fc004835700021e5c02e8005001e134c0858489091611ec238814f04e6058c1778419039e07f445c87d1093e109c0f181470fc9003e00c87df000a0024000879700ba0d5c05d877f0eda02fc14382930fb61f94085848908f6003c1394019800a0024000879700ba0d5c05d877f0eda02fc00c80d4800b0024000879700ba0d5c05d877f0eda02fc00c802905ba03dc07c87d70fc6226c3ef804d000a007421b845b09ea1f4426382f305f203743ec829b00b2109c3d687e502ae014c0f5807e803b00043cb80bb0efe1f7c07c87e305ba0a1c02f4005827a050c3dc84a50f590006004835701761dfc3b680bf003200a406d83670fbe1f8c00e88e9020202643eb88bb01d6226c0d48727009a1ee404782bb000204f426587d9050e0a4c3ed87e502be12443e887ad0092001200ec00906ce1f8c3ef80db01761dfc3b680bf003200a400e846f08ea11ec233814f060a1f6c14b8113006a04e40758727011e12cc41a8293006202543f2401d81761dfc3b680a3017e02ac18682f30fb20a6c00483670fbe03ac39382d70e9622ec1f883b70a020a94162400980121f8c3ef80bb0efe00743cb80f906b9007646080090fc61f7c05d88e906b217c2004c0090fbe02ec3bf876d014602fc00e8027117603ac3a581690e4d009e00e80090fbe02ec3bf876d014602fc00c879701160b7401d804d05a202ac3ed847501d204f40a187b9004e1eb2045c7df0f2e024c00480bb0efe1db405180bf1141007604580eb0e4e02ec3bf876d014602fc00480ab08ea12f43ef808f01b600a40b4874b01320b443ed8287003a11743ec81390536006a045c0090fbe02ec3bf876d014602fc3cb809301160b74450408b81761dfc3b687970126067405180bf005202ac450847508e203dc24e848b0fae043c0d181a9009a1ee409e88f105c606f2004c7df0176002404582dd0122025c079409181761dfc3cb80f70fae0b7444d804d01f21f8c3b680bf0032145416881a90fb61ee409e80e9091e0d8c48f408b85e61db417c84610fb100263b680090536022a004c2f307de0bcc3ef879701260c7c3e880bb0efe1db4051881302122144004848908f609cc0f980270f71003e05d877f084e2054007408d80ba1e5a045c2f90fb1022617b876c80ff0aec393404b900207ea004c7d103aa214400487d7009611ec244805d021100260ce80cd00fe1ee40f9813f001212340848091010a1efc44d874a80ff067436681a102e606ec026405f85a21f6a02cc05f10d6016202fc7df0526109c3f240598efe0a6c02c879700ba10843b6811b0fa2214441982c280bb024c3ef405986ce0fba018c29305221f9401887e0807f00fc04580f2807f023402f86ff01161bbc049803f0e02016437d80bb0dda00a404b86eb011203dc07c807f0df21c0c0d481a30356065416886f30dea01741ed86fd027a238c14382f309e9022637f808b01121bba046c0bb0dda022c37786e901ea1bfc044c0590df602241b484890982023427886fc811b0ddc1ba828704f9022e01f87010dd6006437f80bb0dda00a4044837506e603ac3738707011e1094211809d0ded00fe05d86ed01161bfc01f86ef0dd6022407586e7011e0a441af82f704b100fe37f829101761bb404983650dd600fc381830101f20c3a01fc019007e0bdc05d86cf0dd900fe05d86ed01ea00fc37484c3011a0b4437e408d86ee0dd4181827e80b31bfc375808d06ee0dcc17c8058813b1c140a6810c811b1bac25f847901761bb4044830c807f) (q (ReplayFast.packedGroup 6 0x3426c400f801a003a04ac00d0a11024e0068294812300340f3408f801a05e2045c00d01b102260068236810f00340d24083801a11b203dc00d108901e6006845080ef003435d4075801a1652031c00d0c3d017e006868480af00342cc4053801a1972027c00d0d81011e0068670808b003433b4043801a1b22020c00d0d8900fe006864a807b003434a4035806a0db2018c00d0d6900b600686aa804700341064001801a000200ac00d0d3d004e0e3800d8046003446c869c801b00b40118015001a004c46b80030d16011c33c4013802618fa016c02d11ae00c446b8327002a004c320402d805a0054006867d06661a8a016c32d001a0c9c33f4023802a003401186a30062235c33f823511f21acc00180468047004c00a8023005a1904193863c805b008c46b801509f60102011c013002a008c01f88ed0c81008e011802d000623b43634023867e004c42f80230652039446788d7043608bc3058637088a059428c84ad0421008e0098023007a1894126801a807b08ec00188ed043212d2011c02306520102011c01307ba235c032802280630034009864280470eec011802d80261932015c42103d10056009885f01ce0054326860b0c6e059446c864907ca13ac31a401581ce235c39e88f700820f4400a802b0d8e000c19986968057200407388f711d61cf41e8801504a208d405383b50762235c020885f00320cf40c3833300560bec00184250cde196c02181ef035a18ba015c6890d26195416f80af0f010056006869b0cd21adc35786b308be19641b9800310561a3428d82ef082a0052011c2470c6d005e0578309020a09e403c819280270034009801b004600ac016801706422364022818f009e00c4359867f007a1aba027c023002600ac00b8045056209d4192801b069203bc15b80e4802f00b4011800d0036005c27f8075089601ec467821b09fe112c03a802d0056008c00d834f074e19bc335806300ad005e011800d009e014c02f867f002e1a6a02fc053065203940114053809e003400d80230d460d24016802b0d4a018c353404f805a00ac011800d0036013c35185830b021aa4352834907c2199c24c86a6809f003446c80870d6500b6011801b10be013c0168614809f003400d802310be185c1a4802b0026039c46c860d0c3a013c045821b064900ae011800d0036217c46c802b0c2e18741a4802d0c2a039c463860d043607441ef402d801a217c30b83290c1e01d446782a90c1900ae011801b005601d4467821b00be00b41d3805280bf00ac03a88d90046003400d807b0056011646780ef0a2100ae46c83d70046003400d801310be01dc02286a300621acc0158165081a0f9440388c70962017c23f83b2808b023c022824f09d1011600d802306922364123840d107a1484022808880f71a8c333834308521aa203bc0230036093c463821b005a0e9c276402380ee1ab403d800d00ee1ab435b8023001a1adc03b86ad09f21af420b837300ee1ab442f86210b3e006c03a88cf0ce6086c0e8816504261a8425881c509ce020c4444077802601dc047818e80ef1a84073867303a2217c3108165043a1a5c10984af08620242029c50500a500c600680310cd1018e21988571061014e193866280470ca428286868027217c00980230c421af4029867303a2059410e806300ee22c2031c00d00461a8400980530ce61af420b83730d6e006c34b81270cbd014e006805280470034011805381ce0d52027c3e510be0034257883d0a42203c02285890c2e1abc04180528047004c011801b10be018c28d8519099a12b4049804f05de025420683e30c3102560068669047e1942031c00d00c619a424b866480c70f940068247008a227434d404f8046004c00d885f009e024c031808d0879018e42f800d04360bf412d808b0cd20fa4031408b83a2091c10740638c1a1fe433540138046006c19e885f049e022c031801300ae0e1c28c84ad011e013e331840d0c21004e031808b049e0f5c011800d00360cf442f81d5012a046c1aa8057087e0e1c10d851d0a32126c2568093074a19a43068333009e0104009862880af0f9442f8056812b025441440578cda015c30d409587ae106c21c40938cca10343094063849e023c34b808b10be18843398877095e07442188062812301bc361408f87ae10e4046c41d05f5022e127884c8027004c23f80248047008c127885f0036236430e86c7067a19bc445840d107a1484044c3870d7d008e42f801b11b218742c886c70d720dcc20b83cb023a0224337888b03a208740b2840d07fe12c4257808309ce126c250880d0ff21124484802303ca029417a828f029607fc22e4089801a1acc07380750d52021e1948682810704741e5841702ca08740e884b1095e139c24d84a10ff21124484802303ca0a3c0a4835a8103090426887fd088901fe041834706921a8203bc4dd044900b6006802c80c71b0c03786a0801b0e0409a800d00c603942814063801a0c8403d807700c6198c18a83a7003501de196800d80ee17bc03b83b9001a236422688eb026a217c35686a50c82199c30a86a90cfa00f6206803d096101de03b844d088501de1a9844d06dd017e1e2821b0936137c0b3817e80bb000c34b4059848e0852029c4dd11110136402889c807f00fc3544049800618da01fc0030c8100f624d84e706e6) (ReplayFast.packedGroup 6 0xc4c0034009800200841aa8061010d001e1aa80610115000e00080210081000600480e70006006c015800700021ab430a80170c81000e00d8009000e039c35680010cae149c28f84850a361334251851d09be000c485868b01220f9401586150b02160c1e0869907fa0074177840906120c1c08280cf0512021408786d9091e00dc0db81f705da0af2004c00d00222194000801f0022029400480290c210026000801307ca002c0044029866a202c30b4013803e000401486b7002600a435b8001078208f4066833500b9004e01680a5002500b643f800c8053202c008401f8022202c03c40118012001c00680010d5a0f943c48615001701f400d40098012001c3338001101601aa004c66500020f040038667001a072c00180330142142c3fb801b088219ca003c01f000e19cc033800107ca003400f800700760f0419784050cc6000c3c48094800f0c84006800100220024003800b0052184c31f841304460ff43fd800080530034003800107ca0cbc22b834b05e2147428d851908a600a431e8043006900a622980010ffe011c308400b800200fc34d80a30052190a004c001001200fc00186d3044e000c00682a501aa01cc05583f101d60db416a800a80130024008c6a105e20004036800d0f12188400080030a0a193420786bd06e602b432f400986420d54004802d07021a22004c00107ca003419083550f12006c19e832f08ae0bc428e851b0a32147c2668453090a011c30887ff0c7a089c004865501be0042023c45309ce000400687890856000c282840f0ff6010c30586190f62075c05940438002000c0068505081e1fec1f287ff0c8a026c0c0403f8656000201dc0010822104c0248662806b00343c4860a805b0cbc000402b8f12003200fc01f0006082c00680010f1200ac19780228057007c001800100360e9c036401f8036082c00680010076007c20981d10f120e9c0538620803f003400087890c1619341f2807c802f1ffc28587f70a4e195a006c00d01120e040454013866a1a5a006c0131016020c073800107ca000c01983c10036012c202840708260f7c31b40018086005400b8031092e14642568001000a01c400f80030036039c04b805a8003005402180170062125c28d842d000200b4178800d0006141401f807702ea014a006c017013d000600a8043002e00c424b851b099a0d14000803d105e003400d4001802e01e400180e710ca000200bc02b00860f940268003007a011c02f8227003600541788043006a014c04e880f01be146c28f84cd090a004600b82530021011e00a8043008e11dc029404d80360054021803507ca00fc02c8047009e001c00282a3111a08ec02684ce809f018c01f801b002a0bc4021803506ae0f94216807500ae014c04e800d05b2203c0e7851d0a36126c25184cd019607d418481fd01a20a24027806f10e600f426a81df03b614140dc800500d205f2033c34f0035016e023803f00b613da02fc32d000900d61a5802b901600b200fc3290059001600286868027202c0094005800a0084033802a800b00ac0738653000a1a0433e801b085a149c28d8089000618ec0ba82f10cf50016002801b0496194a002c01b0056039c01a835500be00d419e88ff0a3a137c06d867900060f04015808104560014092838d071206cc00f816a8103017c04084130c75020602f80d903f100d604088ff0a32114c04580db0cf2000c02f83130c76034c0ad812501ae00d206dc05f00560cbc1d14081869e19f2015c6530cc2017c01582650c7500ae040802100550206015800310160222015c081002600ac17d40818462183c33080810ca6090410d84d1107a1484415833d0042200404540818ca6086c04040d98c76056c02f40d5914e234a066c6730c6620ec326403b843e00ea037c03f009e01bc00a404b867a012a002c1230009032e0ba807680d701ac33440298696104c3fd401980520062010c02100310186030801881930a6400c40bd817a006201cc0390031031e4888018818b072400c40c3913e0062060c8e7003102fe160801881770f3c00c40b990b6006205bc401003101e61f98078816b0fb400c40b187a60062055c2a502e2205c0cc82db09e2206a033c0e701150146351833100610106003808a8077016c028402f844e08b2013c24d00cd006600c86c6802321e445f80e3005e004200cc027003201040558019008202c432d803b003219bc23b869c8077001c282801b0cb600641a78041110e146422980b5016e0bc43248453085608a401d40b78082193c3ff8622816b006c00c834f0cb6221c28e84e70082089c0f6811b0d7202ce169825b05fd02c61988682815b10ac3ff88b90a1502ae19586b28033006407386a88033006440586a8803314343548251003201e432d84e50d39009e34980ab01ce19bc363869d004e0d441238041015a18741038444815b02c43178041067202b434140b18d8e009c12688710d3a019c28c84ad016201043c4837d0c3902c62838040815b235440c40ab89720102013c2f3004d02a612581030812120c1d488a280e300f41998030803f01c400f40a78442136a052c003000100161ed80df070a099c002405180a21902051c28d0061028621a8853082618e2019c0e700b50036006803280b7003402d4051801a014204fc00d0559027600684e2812f))) (q (q (ReplayFast.packedGroup 3 0xe8435b400980121a3434d82ef0d6e006c03f80310822039c334865903a6121c35840098012039c33486b70036091c0ea800105e60bec17e829b10d60c6401c869b0cb2094405781d301521d6c249877880131964316800b0c5a1adc00d869b004e146c2518009054e00360738668801704c435840098002000e3518031001a0cbc00580030d1a185c051800900aa0d540fd864300a2001405d86af025e04743d580f101810036005800906aa00bc08a883f013202f2005c6b70d4619a434d84770cb10026003800100320d54000800900160144002400980120242005c0b1017201940cc80c880130bec003c0010012) (ReplayFast.packedGroup 2 0x3ac1b04009800600240068001016a0cdc00280bf016e031c062819f02da095c012400d8002000c007808e80130004004800d001f0d54061400d8116002607380530012005400d825109c9002e1998004801301ec00780448007000400186b700360024123800c8013039c00486430cd2074404980310826)) (q (ReplayFast.packedGroup 1 0x14007800b000610740608789004603bc075840a801f0234004400d80060cdc0058009011a00f2005c00300160004073800900062134128841d0182) (ReplayFast.packedGroup 0 0x80210006001c17d809f0007039c0008009001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14033 : (runProg 6 (evenMask 217) (s14033,get4 s14033 0) p14033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h74 h77 h78 h79 h96 h103 h104 h110 h122 h123 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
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
  have good : Claims4 f s14033 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z1419 u32 32) u60 60),(R Z2909 u104 104),(R Z5029 u79 79)⟩,⟨Z334,(R (R Z1815 u107 107) u115 115),Z3427,(R (R Z5592 u32 32) u96 96)⟩,⟨Z724,Z2196,Z3841,Z6549⟩,⟨Z1099,Z2585,(R (R Z4437 u32 32) u96 96),(R Z7259 u104 104)⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),Z1509,(R u124 (R u123 Z3088 123) 124),(R (R (R Z5126 u32 32) u96 96) u127 127)⟩,⟨(R u68 Z377 68),Z1871,Z3566,(R (R (R (R Z5624 u32 32) u96 96) u107 107) u127 127)⟩,⟨Z887,Z2295,Z3886,(R Z6823 u104 104)⟩,⟨Z1160,(R u53 Z2721 53),(R (R (R Z4468 u32 32) u96 96) u127 127),(R Z7488 u64 64)⟩⟩,⟨⟨(R u68 Z160 68),Z1566,(R (R Z3232 u59 59) u64 64),(R (R Z5344 u32 32) u96 96)⟩,⟨(R u4 Z551 4),Z1969,Z3642,(R (R (R Z5645 u32 32) u96 96) u115 115)⟩,⟨(R u4 Z980 4),Z2404,(R (R Z4202 u32 32) u96 96),(R Z6958 u64 64)⟩,⟨Z1215,(R u53 Z2755 53),(R Z4632 u115 115),(R Z7659 u64 64)⟩⟩,⟨⟨(R u65 Z213 65),Z1736,Z3359,(R (R Z5509 u32 32) u96 96)⟩,⟨(R u78 (R u77 Z632 77) 78),Z2045,Z3763,(R (R Z5801 u107 107) u127 127)⟩,⟨Z1023,(R u46 Z2467 46),(R Z4356 u91 91),(R (R Z7076 u74 74) u104 104)⟩,⟨Z1305,(R u117 Z2789 117),(R (R Z4951 u79 79) u127 127),(R Z7762 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R (R Z1441 u91 91) u96 96),(R u57 Z2927 57),(R (R Z5053 u79 79) u127 127)⟩,⟨(R u4 Z341 4),(R u4 Z1827 4),Z3469,(R (R (R Z5608 u32 32) u96 96) u107 107)⟩,⟨(R (R Z779 u14 14) u32 32),(R Z2215 u59 59),Z3868,(R Z6567 u64 64)⟩,⟨Z1113,(R (R Z2611 u113 113) u122 122),(R (R Z4443 u32 32) u96 96),(R Z7428 u104 104)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),Z1533,(R u124 (R Z3104 u122 122) 124),(R (R Z5222 u32 32) u96 96)⟩,⟨(R Z461 u14 14),(R u117 Z1905 117),Z3586,(R (R Z5628 u32 32) u96 96)⟩,⟨Z911,(R u46 Z2350 46),(R (R (R Z4071 u32 32) u79 79) u96 96),(R Z6855 u64 64)⟩,⟨Z1172,(R u53 Z2729 53),(R Z4496 u115 115),(R Z7511 u64 64)⟩⟩,⟨⟨(R u68 Z164 68),Z1571,(R Z3237 u59 59),(R (R Z5348 u32 32) u96 96)⟩,⟨(R u4 Z560 4),(R (R Z1974 u104 104) u110 110),Z3692,(R (R (R Z5652 u32 32) u96 96) u127 127)⟩,⟨(R u4 Z987 4),Z2411,Z4228,(R Z6991 u64 64)⟩,⟨(R Z1232 u96 96),(R u53 Z2759 53),Z4652,(R (R Z7677 u64 64) u104 104)⟩⟩,⟨⟨Z244,Z1749,Z3378,(R (R Z5514 u32 32) u96 96)⟩,⟨(R u77 Z644 77),(R Z2053 u39 39),Z3797,Z6061⟩,⟨(R u117 Z1053 117),Z2499,Z4384,(R (R Z7122 u74 74) u104 104)⟩,⟨(R (R (R Z1337 u74 74) u89 89) u122 122),(R u53 Z2819 53),(R (R (R Z4979 u32 32) u79 79) u96 96),(R Z7782 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1471 u13 13),(R u57 Z2952 57),(R (R Z5117 u32 32) u96 96)⟩,⟨(R u4 Z351 4),(R u4 Z1836 4),Z3491,(R (R (R Z5612 u32 32) u96 96) u115 115)⟩,⟨(R u78 Z797 78),(R Z2268 u60 60),Z3876,(R (R Z6747 u64 64) u74 74)⟩,⟨Z1123,Z2678,(R (R Z4455 u32 32) u96 96),(R Z7443 u64 64)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R u78 Z1543 78),(R u57 (R u53 Z3123 53) 57),(R (R Z5245 u32 32) u96 96)⟩,⟨Z514,(R u117 Z1914 117),Z3594,(R (R (R Z5633 u32 32) u96 96) u115 115)⟩,⟨Z935,(R u46 Z2356 46),(R (R Z4140 u32 32) u96 96),(R (R Z6873 u64 64) u104 104)⟩,⟨Z1181,(R u117 Z2737 117),Z4560,(R Z7540 u104 104)⟩⟩,⟨⟨(R u68 Z168 68),(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),(R (R Z3314 u96 96) u127 127),(R (R (R Z5418 u32 32) u91 91) u96 96)⟩,⟨(R u4 Z566 4),(R u103 Z2021 103),Z3726,Z5680⟩,⟨(R u68 Z1004 68),Z2420,Z4248,(R Z7021 u64 64)⟩,⟨(R u57 Z1242 57),(R u117 Z2781 117),(R Z4676 u115 115),(R Z7696 u64 64)⟩⟩,⟨⟨(R u78 Z268 78),Z1761,Z3413,(R (R Z5519 u32 32) u96 96)⟩,⟨(R u78 Z692 78),(R u57 Z2095 57),Z3823,Z6361⟩,⟨(R u117 Z1067 117),(R (R Z2506 u104 104) u110 110),Z4416,(R (R Z7161 u74 74) u104 104)⟩,⟨Z1347,(R u117 (R u103 Z2848 103) 117),(R (R (R Z4984 u32 32) u79 79) u96 96),(R (R Z7822 u64 64) u104 104)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z1495 u89 89) u125 125),(R u57 Z2956 57),(R (R Z5121 u32 32) u96 96)⟩,⟨(R u68 Z365 68),(R u68 Z1854 68),Z3527,(R (R (R Z5617 u32 32) u96 96) u107 107)⟩,⟨(R u65 Z840 65),(R u124 Z2284 124),Z3882,(R Z6805 u64 64)⟩,⟨Z1127,(R u124 Z2706 124),(R (R Z4463 u32 32) u96 96),(R Z7455 u104 104)⟩⟩,⟨⟨(R u4 Z154 4),(R Z1548 u96 96),(R (R (R Z3205 u110 110) u122 122) u125 125),Z5334⟩,⟨(R (R (R Z544 u79 79) u91 91) u107 107),Z1937,Z3620,(R (R Z5639 u32 32) u96 96)⟩,⟨Z970,(R u46 Z2365 46),Z4176,(R (R Z6900 u64 64) u74 74)⟩,⟨Z1198,(R u117 Z2745 117),Z4584,(R Z7596 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),(R u65 Z1692 65),Z3352,(R (R (R Z5436 u32 32) u91 91) u96 96)⟩,⟨(R u68 Z589 68),(R (R u103 Z2026 103) u104 104),Z3735,Z5766⟩,⟨(R u68 Z1012 68),(R u46 Z2456 46),Z4300,(R Z7036 u64 64)⟩,⟨Z1300,(R u117 Z2785 117),Z4716,(R Z7747 u64 64)⟩⟩,⟨⟨Z281,Z1765,Z3420,(R (R Z5588 u32 32) u96 96)⟩,⟨Z712,(R u46 Z2154 46),Z3833,Z6533⟩,⟨Z1090,Z2560,(R (R Z4424 u32 32) u96 96),Z7229⟩,⟨(R Z1367 u59 59),(R Z2880 u64 64),(R (R (R (R Z4990 u32 32) u79 79) u96 96) u127 127),(R Z1367 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1420 u32 32) u60 60),(R Z2910 u104 104),(R Z5034 u79 79)⟩,⟨(R u4 Z335 4),Z1818,Z3462,(R (R Z5594 u32 32) u96 96)⟩,⟨(R Z728 u13 13),Z2198,Z3854,Z6557⟩,⟨Z1101,Z2602,(R (R Z4439 u32 32) u96 96),(R Z7264 u64 64)⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),Z1518,(R u124 Z3095 124),(R Z5161 u107 107)⟩,⟨(R u1 Z389 1),(R u53 Z1879 53),Z3575,(R (R Z5625 u32 32) u96 96)⟩,⟨Z897,(R Z2321 u13 13),(R Z3914 u91 91),Z6827⟩,⟨Z1163,(R u53 Z2725 53),Z4476,Z7503⟩⟩,⟨⟨(R u68 Z161 68),Z1567,(R (R Z3233 u59 59) u64 64),(R (R Z5345 u32 32) u96 96)⟩,⟨(R u4 Z554 4),(R (R Z1971 u104 104) u110 110),Z3651,(R (R (R (R Z5646 u32 32) u96 96) u115 115) u127 127)⟩,⟨(R u4 Z982 4),Z2405,(R (R Z4204 u32 32) u96 96),(R Z6970 u64 64)⟩,⟨Z1218,(R u53 Z2756 53),Z4644,(R Z7661 u104 104)⟩⟩,⟨⟨(R u65 Z214 65),Z1743,Z3373,(R (R Z5511 u32 32) u96 96)⟩,⟨(R u78 (R u77 Z633 77) 78),Z2047,Z3775,Z5821⟩,⟨(R u53 Z1027 53),(R u46 Z2469 46),(R (R Z4370 u32 32) u96 96),(R Z7080 u74 74)⟩,⟨Z1310,Z2806,(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),(R Z7767 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1447,(R u57 Z2928 57),(R (R Z5075 u32 32) u96 96)⟩,⟨(R u4 Z345 4),(R u4 Z1828 4),Z3470,(R (R Z5609 u32 32) u96 96)⟩,⟨(R Z780 u14 14),Z2242,Z3873,Z6719⟩,⟨Z1114,Z2623,(R (R Z4446 u32 32) u96 96),(R Z7433 u64 64)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R u78 Z1534 78),(R u57 (R u53 Z3110 53) 57),(R (R Z5237 u32 32) u96 96)⟩,⟨(R Z462 u14 14),(R u117 Z1907 117),Z3589,(R (R Z5630 u32 32) u96 96)⟩,⟨Z913,(R u46 Z2351 46),(R (R (R Z4072 u32 32) u79 79) u96 96),Z6860⟩,⟨Z1175,(R u53 Z2732 53),Z4500,Z7528⟩⟩,⟨⟨(R u68 Z165 68),Z1572,(R u124 Z3301 124),(R (R Z5350 u32 32) u96 96)⟩,⟨(R u4 Z561 4),(R Z1975 u110 110),Z3696,Z5664⟩,⟨(R u4 Z989 4),Z2413,Z4232,(R Z7000 u64 64)⟩,⟨(R Z1233 u96 96),(R u53 Z2760 53),(R Z4656 u115 115),(R Z7681 u64 64)⟩⟩,⟨⟨(R Z249 u14 14),Z1752,Z3382,(R (R Z5515 u32 32) u96 96)⟩,⟨(R u78 (R u77 Z680 77) 78),(R Z2055 u39 39),Z3799,(R Z6129 u74 74)⟩,⟨(R u117 Z1058 117),(R (R Z2501 u104 104) u110 110),Z4396,(R Z7126 u74 74)⟩,⟨(R (R (R Z1338 u74 74) u89 89) u122 122),(R u53 Z2821 53),(R (R (R Z4981 u32 32) u79 79) u96 96),(R (R Z7786 u64 64) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1472 u13 13),(R u57 Z2953 57),(R (R (R Z5118 u32 32) u96 96) u107 107)⟩,⟨(R u4 Z352 4),(R u4 Z1837 4),Z3493,(R (R Z5613 u32 32) u96 96)⟩,⟨(R u78 Z799 78),(R u124 Z2280 124),Z3877,Z6752⟩,⟨Z1124,Z2689,(R (R Z4456 u32 32) u96 96),(R Z7447 u104 104)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z1544,(R u46 Z3177 46),(R (R (R Z5246 u32 32) u96 96) u127 127)⟩,⟨Z515,Z1924,Z3595,(R (R Z5634 u32 32) u96 96)⟩,⟨Z938,(R u46 Z2359 46),Z4152,(R Z6883 u64 64)⟩,⟨Z1182,(R u117 Z2740 117),Z4564,(R Z7545 u64 64)⟩⟩,⟨⟨(R u68 Z169 68),(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),Z3331,(R (R (R Z5431 u32 32) u91 91) u96 96)⟩,⟨(R u68 Z577 68),(R u103 Z2023 103),Z3727,Z5685⟩,⟨(R u68 Z1006 68),(R u103 Z2429 103),(R (R Z4262 u32 32) u96 96),(R (R Z7026 u64 64) u104 104)⟩,⟨(R u57 Z1248 57),(R u117 Z2782 117),Z4680,(R Z7721 u104 104)⟩⟩,⟨⟨(R u78 Z269 78),Z1762,Z3415,(R (R (R Z5520 u32 32) u96 96) u127 127)⟩,⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z2136,Z3826,Z6409⟩,⟨Z1076,(R u57 (R u53 Z2512 53) 57),(R (R Z4421 u32 32) u96 96),(R (R (R Z7162 u64 64) u74 74) u104 104)⟩,⟨Z1349,Z2859,(R (R (R Z4985 u32 32) u79 79) u96 96),(R (R Z7841 u64 64) u104 104)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z1500,(R u124 (R u123 Z3083 123) 124),(R (R (R Z5122 u32 32) u96 96) u115 115)⟩,⟨(R u68 Z366 68),(R u68 Z1859 68),Z3531,(R (R (R Z5618 u32 32) u96 96) u107 107)⟩,⟨Z864,(R u124 Z2285 124),Z3883,Z6818⟩,⟨Z1128,(R u124 Z2707 124),(R (R Z4464 u32 32) u96 96),Z7456⟩⟩,⟨⟨(R u4 Z156 4),Z1553,(R (R Z3206 u122 122) u125 125),(R (R Z5340 u32 32) u96 96)⟩,⟨(R (R (R Z545 u79 79) u91 91) u107 107),(R u46 Z1939 46),Z3635,(R (R Z5641 u32 32) u96 96)⟩,⟨(R u4 Z973 4),(R u46 (R Z2370 u14 14) 46),Z4184,(R Z6916 u64 64)⟩,⟨(R Z1203 u32 32),(R u117 Z2751 117),(R Z4596 u107 107),(R Z7604 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),Z1712,Z3353,(R (R (R Z5439 u32 32) u91 91) u96 96)⟩,⟨(R u68 Z590 68),(R (R u103 Z2027 103) u104 104),Z3739,Z5772⟩,⟨(R u68 Z1013 68),(R u46 Z2458 46),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7044 u74 74)⟩,⟨Z1301,(R u117 Z2786 117),(R (R (R Z4908 u32 32) u79 79) u96 96),(R Z7753 u64 64)⟩⟩,⟨⟨Z302,(R Z1787 u39 39),Z3422,(R (R (R Z5589 u32 32) u96 96) u107 107)⟩,⟨Z713,(R (R (R (R Z2185 u74 74) u105 105) u110 110) u122 122),Z3835,Z6537⟩,⟨Z1093,Z2576,(R (R Z4430 u32 32) u96 96),(R Z7237 u64 64)⟩,⟨Z1394,(R Z2881 u64 64),(R (R Z5021 u79 79) u107 107),Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u124 Z1435 124),(R Z2911 u104 104),(R (R Z5035 u79 79) u127 127)⟩,⟨(R u4 Z339 4),(R u4 Z1822 4),Z3465,(R (R Z5596 u32 32) u96 96)⟩,⟨(R Z731 u13 13),Z2207,Z3861,Z6561⟩,⟨Z1102,(R (R Z2607 u113 113) u122 122),(R (R Z4440 u32 32) u96 96),(R (R Z7282 u64 64) u104 104)⟩⟩,⟨⟨Z88,Z1531,(R u124 Z3097 124),(R (R Z5195 u32 32) u96 96)⟩,⟨(R u1 Z396 1),(R u117 (R u103 Z1900 103) 117),Z3583,(R (R Z5626 u32 32) u96 96)⟩,⟨Z903,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z4069 u32 32) u79 79) u96 96),(R Z6828 u64 64)⟩,⟨Z1165,(R u53 Z2726 53),Z4484,Z7504⟩⟩,⟨⟨(R u68 Z162 68),Z1568,(R (R Z3234 u59 59) u64 64),(R (R Z5346 u32 32) u96 96)⟩,⟨(R u4 Z555 4),(R (R Z1972 u104 104) u110 110),Z3690,(R (R Z5648 u32 32) u96 96)⟩,⟨(R u4 Z984 4),Z2407,Z4208,(R Z6976 u104 104)⟩,⟨(R Z1229 u96 96),(R u53 Z2757 53),(R Z4648 u127 127),(R Z7666 u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z1744,Z3375,(R (R (R Z5512 u32 32) u96 96) u107 107)⟩,⟨(R u78 (R u77 Z634 77) 78),Z2050,Z3778,(R Z5822 u127 127)⟩,⟨(R u53 Z1032 53),Z2472,(R (R Z4372 u32 32) u96 96),(R (R Z7081 u64 64) u74 74)⟩,⟨Z1313,(R u53 Z2808 53),(R (R (R Z4966 u32 32) u79 79) u96 96),(R Z7768 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1469,(R (R u57 Z2929 57) u59 59),(R (R Z5102 u32 32) u96 96)⟩,⟨(R u4 Z346 4),(R u4 Z1831 4),Z3471,(R (R Z5610 u32 32) u96 96)⟩,⟨(R Z783 u32 32),Z2243,Z3874,(R Z6730 u64 64)⟩,⟨Z1119,Z2666,(R (R (R Z4452 u32 32) u96 96) u115 115),(R Z7438 u104 104)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z1535,(R u57 (R u53 Z3116 53) 57),(R (R Z5240 u32 32) u96 96)⟩,⟨(R Z466 u14 14),(R u117 (R u103 Z1909 103) 117),Z3591,(R (R (R Z5631 u32 32) u96 96) u127 127)⟩,⟨Z914,(R u46 Z2353 46),Z4124,(R Z6862 u64 64)⟩,⟨Z1177,(R u53 Z2735 53),Z4508,(R Z7530 u64 64)⟩⟩,⟨⟨(R u68 Z166 68),Z1573,(R u124 Z3302 124),(R (R (R Z5351 u32 32) u96 96) u127 127)⟩,⟨(R u4 Z563 4),(R (R Z1976 u104 104) u110 110),Z3719,Z5665⟩,⟨(R u4 Z990 4),Z2414,(R Z4236 u115 115),(R Z7008 u64 64)⟩,⟨(R Z1234 u96 96),(R u53 Z2762 53),Z4660,(R Z7686 u64 64)⟩⟩,⟨⟨(R Z250 u14 14),Z1755,Z3384,(R (R (R Z5516 u32 32) u96 96) u115 115)⟩,⟨(R u78 (R u77 Z681 77) 78),Z2056,Z3801,Z6193⟩,⟨(R u117 Z1062 117),(R (R Z2502 u104 104) u110 110),Z4400,(R (R Z7136 u64 64) u74 74)⟩,⟨(R (R (R Z1339 u74 74) u89 89) u122 122),(R u117 (R u103 Z2835 103) 117),(R (R (R (R Z4982 u32 32) u79 79) u96 96) u107 107),(R Z7796 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z1473 u13 13),(R u57 Z2954 57),(R (R Z5119 u32 32) u96 96)⟩,⟨(R u4 Z353 4),(R u68 Z1848 68),Z3495,(R (R Z5615 u32 32) u96 96)⟩,⟨(R (R Z809 u79 79) u96 96),Z2281,Z3880,(R Z6792 u64 64)⟩,⟨Z1125,(R Z2690 u60 60),(R (R Z4461 u32 32) u96 96),Z7448⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u78 Z1545 78),(R Z3180 u64 64),(R (R (R Z5314 u32 32) u91 91) u96 96)⟩,⟨Z517,Z1931,Z3596,(R (R Z5636 u32 32) u96 96)⟩,⟨(R Z964 u91 91),(R u46 Z2360 46),Z4164,(R Z6884 u74 74)⟩,⟨Z1186,(R u117 Z2741 117),(R Z4572 u115 115),(R (R Z7556 u64 64) u104 104)⟩⟩,⟨⟨(R u68 Z171 68),(R u1 Z1663 1),Z3337,(R (R (R Z5433 u32 32) u91 91) u96 96)⟩,⟨(R u68 Z580 68),(R (R u103 Z2024 103) u104 104),Z3729,Z5691⟩,⟨(R u68 Z1008 68),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R Z4264 u32 32) u96 96),(R Z7030 u64 64)⟩,⟨Z1288,(R u117 Z2783 117),Z4688,(R (R Z7722 u64 64) u104 104)⟩⟩,⟨⟨(R u78 Z274 78),Z1763,Z3417,(R Z5583 u127 127)⟩,⟨Z710,Z2145,Z3829,Z6453⟩,⟨Z1087,(R u57 (R u53 Z2518 53) 57),(R (R Z4422 u32 32) u96 96),(R (R Z7172 u64 64) u74 74)⟩,⟨(R Z1364 u59 59),Z2866,(R (R (R Z4987 u32 32) u79 79) u96 96),(R (R Z7842 u64 64) u104 104)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z1505,(R u124 (R u123 Z3084 123) 124),(R (R Z5123 u32 32) u96 96)⟩,⟨(R u68 Z371 68),(R u68 Z1860 68),Z3548,(R (R (R Z5621 u32 32) u96 96) u107 107)⟩,⟨Z882,(R u124 Z2287 124),Z3884,Z6820⟩,⟨Z1129,(R u124 Z2709 124),(R (R (R Z4466 u32 32) u96 96) u127 127),(R Z7460 u64 64)⟩⟩,⟨⟨(R u4 Z157 4),Z1564,(R (R (R Z3207 u110 110) u122 122) u125 125),(R (R Z5342 u32 32) u96 96)⟩,⟨Z546,(R u46 Z1942 46),Z3637,(R (R (R Z5642 u32 32) u96 96) u127 127)⟩,⟨(R u4 Z976 4),Z2401,Z4192,Z6934⟩,⟨(R Z1207 u32 32),(R (R u117 (R Z2752 u113 113) 117) u125 125),Z4624,(R Z7642 u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z1729,Z3355,(R (R (R Z5441 u32 32) u91 91) u96 96)⟩,⟨(R u68 Z592 68),(R (R u103 Z2028 103) u104 104),Z3749,(R Z5789 u107 107)⟩,⟨(R u68 Z1015 68),Z2463,(R Z4324 u91 91),(R Z7051 u74 74)⟩,⟨Z1302,(R u117 Z2787 117),(R Z4938 u79 79),(R Z7754 u104 104)⟩⟩,⟨⟨(R Z303 u39 39),(R Z1788 u39 39),Z3424,(R (R Z5590 u32 32) u96 96)⟩,⟨Z722,(R (R (R (R Z2187 u74 74) u105 105) u110 110) u122 122),Z3837,Z6541⟩,⟨Z1097,Z2581,(R (R Z4432 u32 32) u96 96),(R Z7247 u64 64)⟩,⟨Z1396,(R Z2906 u104 104),(R (R Z5022 u79 79) u107 107),Z1396⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u124 Z1436 124),(R u57 Z2918 57),(R (R Z5041 u79 79) u127 127)⟩,⟨(R u4 Z340 4),(R u4 Z1825 4),Z3467,(R (R (R Z5597 u32 32) u96 96) u127 127)⟩,⟨Z758,(R Z2212 u59 59),Z3866,(R Z6565 u64 64)⟩,⟨Z1108,(R (R Z2608 u113 113) u122 122),(R (R Z4442 u32 32) u96 96),(R Z7292 u64 64)⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),(R u78 Z1532 78),(R u124 Z3098 124),(R (R (R Z5209 u32 32) u91 91) u96 96)⟩,⟨(R u77 (R u65 Z424 65) 77),(R u117 Z1903 117),Z3585,(R (R (R Z5627 u32 32) u96 96) u115 115)⟩,⟨Z908,(R u46 Z2349 46),(R (R (R Z4070 u32 32) u79 79) u96 96),(R Z6847 u64 64)⟩,⟨Z1169,(R u53 Z2728 53),Z4488,(R Z7506 u104 104)⟩⟩,⟨⟨(R u68 Z163 68),Z1569,(R Z3235 u64 64),(R (R (R Z5347 u32 32) u96 96) u115 115)⟩,⟨(R u4 Z557 4),(R Z1973 u104 104),Z3691,(R (R (R Z5649 u32 32) u96 96) u127 127)⟩,⟨(R u4 Z986 4),Z2408,Z4216,(R Z6981 u64 64)⟩,⟨(R Z1230 u96 96),(R u53 Z2758 53),Z4650,(R Z7672 u64 64)⟩⟩,⟨⟨Z228,Z1746,Z3376,(R (R Z5513 u32 32) u96 96)⟩,⟨(R u78 (R u77 Z635 77) 78),(R Z2052 u39 39),Z3780,Z5989⟩,⟨(R u53 Z1038 53),Z2487,Z4376,(R (R Z7117 u64 64) u74 74)⟩,⟨Z1325,(R u53 Z2817 53),(R Z4975 u79 79),(R Z7781 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1470 u13 13),(R u57 Z2951 57),(R (R Z5115 u32 32) u96 96)⟩,⟨(R u4 Z347 4),(R u4 Z1834 4),Z3472,(R (R Z5611 u32 32) u96 96)⟩,⟨(R (R Z784 u14 14) u32 32),Z2264,Z3875,(R Z6736 u74 74)⟩,⟨Z1121,Z2667,(R (R Z4454 u32 32) u96 96),Z7442⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R u78 Z1536 78),(R u57 (R u53 Z3122 53) 57),(R (R Z5243 u32 32) u96 96)⟩,⟨Z512,(R u117 (R u103 Z1911 103) 117),Z3593,(R (R Z5632 u32 32) u96 96)⟩,⟨Z916,(R u46 Z2354 46),(R (R Z4138 u32 32) u96 96),(R Z6871 u104 104)⟩,⟨Z1178,(R u53 Z2736 53),(R Z4512 u127 127),(R Z7538 u64 64)⟩⟩,⟨⟨(R u68 Z167 68),(R (R (R Z1601 u91 91) u96 96) u127 127),(R u124 Z3307 124),(R Z5386 u107 107)⟩,⟨(R u4 Z564 4),(R u103 Z2018 103),Z3722,Z5670⟩,⟨(R u68 Z999 68),Z2417,Z4240,(R Z7015 u64 64)⟩,⟨(R u57 Z1239 57),(R u117 Z2780 117),Z4668,(R Z7687 u64 64)⟩⟩,⟨⟨(R Z254 u14 14),Z1760,Z3412,(R (R Z5517 u32 32) u96 96)⟩,⟨(R u78 (R u77 Z686 77) 78),(R u57 Z2086 57),Z3806,Z6309⟩,⟨(R u117 Z1064 117),(R (R Z2504 u104 104) u110 110),Z4408,(R (R Z7144 u64 64) u74 74)⟩,⟨(R (R Z1340 u74 74) u122 122),(R u117 Z2836 117),(R (R (R Z4983 u32 32) u79 79) u96 96),(R Z7805 u104 104)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u77 Z1476 77),(R u57 Z2955 57),(R (R Z5120 u32 32) u96 96)⟩,⟨(R u68 Z361 68),(R u68 Z1853 68),Z3501,(R (R (R Z5616 u32 32) u96 96) u127 127)⟩,⟨(R u1 Z814 1),(R u124 Z2282 124),Z3881,Z6794⟩,⟨Z1126,(R u124 Z2703 124),(R (R Z4462 u32 32) u96 96),(R Z7452 u64 64)⟩⟩,⟨⟨(R u4 Z153 4),(R u78 Z1546 78),Z3199,(R (R Z5327 u32 32) u96 96)⟩,⟨(R (R Z540 u79 79) u91 91),(R u46 Z1935 46),Z3613,(R (R (R Z5637 u32 32) u96 96) u127 127)⟩,⟨(R (R Z967 u91 91) u115 115),(R u46 Z2362 46),Z4168,(R Z6892 u74 74)⟩,⟨Z1195,(R u117 Z2744 117),Z4576,(R Z7577 u64 64)⟩⟩,⟨⟨(R u68 Z174 68),(R u65 Z1689 65),Z3341,(R (R (R Z5435 u32 32) u91 91) u96 96)⟩,⟨(R u68 Z581 68),(R (R u103 Z2025 103) u104 104),Z3732,Z5761⟩,⟨(R u68 Z1010 68),Z2454,Z4288,(R Z7035 u64 64)⟩,⟨Z1293,(R u117 Z2784 117),(R Z4704 u115 115),(R Z7740 u64 64)⟩⟩,⟨⟨Z277,Z1764,Z3418,(R Z5586 u127 127)⟩,⟨Z711,(R u46 Z2149 46),Z3830,Z6493⟩,⟨Z1088,(R u57 (R u53 Z2524 53) 57),(R (R Z4423 u32 32) u96 96),(R Z7201 u64 64)⟩,⟨(R Z1366 u59 59),Z2878,(R (R (R Z4989 u32 32) u79 79) u96 96),(R Z1366 u59 59)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z1507,(R u124 (R u123 Z3086 123) 124),(R (R Z5125 u32 32) u96 96)⟩,⟨(R u68 Z372 68),(R u68 Z1864 68),Z3563,(R (R (R Z5623 u32 32) u96 96) u107 107)⟩,⟨Z885,(R Z2290 u107 107),Z3885,Z6821⟩,⟨Z1158,(R u124 Z2710 124),(R (R (R Z4467 u32 32) u96 96) u127 127),(R (R Z7478 u64 64) u104 104)⟩⟩,⟨⟨(R u4 Z158 4),Z1565,(R (R (R Z3209 u110 110) u122 122) u125 125),(R (R (R Z5343 u32 32) u96 96) u107 107)⟩,⟨(R u4 Z548 4),Z1957,Z3641,(R (R (R Z5643 u32 32) u96 96) u115 115)⟩,⟨(R u4 Z978 4),Z2402,Z4200,(R Z6945 u64 64)⟩,⟨Z1212,(R u53 Z2754 53),Z4628,(R Z7651 u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z1734,Z3357,(R (R (R (R Z5442 u32 32) u91 91) u96 96) u127 127)⟩,⟨(R u78 (R u77 Z631 77) 78),Z2044,Z3756,(R (R Z5795 u107 107) u127 127)⟩,⟨(R u68 Z1016 68),(R u46 Z2465 46),(R Z4344 u91 91),(R (R Z7052 u64 64) u74 74)⟩,⟨Z1303,(R u117 Z2788 117),(R (R (R Z4939 u32 32) u79 79) u96 96),(R (R Z7758 u64 64) u104 104)⟩⟩,⟨⟨(R Z328 u79 79),Z1789,Z3425,(R (R Z5591 u32 32) u96 96)⟩,⟨Z723,(R (R (R Z2188 u74 74) u110 110) u122 122),Z3840,(R Z6545 u104 104)⟩,⟨Z1098,Z2582,(R (R (R Z4434 u32 32) u96 96) u107 107),(R Z7256 u64 64)⟩,⟨Z1397,(R Z2908 u104 104),(R (R (R Z5028 u79 79) u107 107) u127 127),Z1397⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14033 ok14033)
