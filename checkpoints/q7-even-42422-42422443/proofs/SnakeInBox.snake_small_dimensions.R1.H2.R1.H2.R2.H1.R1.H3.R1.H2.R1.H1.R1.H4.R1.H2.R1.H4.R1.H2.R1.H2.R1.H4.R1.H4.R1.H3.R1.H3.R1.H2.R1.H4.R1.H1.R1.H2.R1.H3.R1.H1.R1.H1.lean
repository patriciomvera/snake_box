import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s37808 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 66527500640313) (lf 8191147080333092323342) (lf 90117)) (node (lf 122608365592719) (lf 1035922481355735084) (lf 122608365592719) (lf 122608365592719)) (node (lf 12685058221) (lf 9371927868729675431980) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 1022413881831981068) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1384581) (lf 3277079) (lf 990893083426488346) (lf 1384581)) (node (lf 1035923583015338118) (lf 1026922978548154426) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736550504451858438) (lf 963869282075836468) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1859683) (lf 1130491477735243802) (lf 1859683) (lf 1859683))) (node (node (lf 10805715085) (lf 3342661) (lf 6789194543922755797030) (lf 10805715085)) (node (lf 8707655931444491223180) (lf 1080990363466727526) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 14630715482) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789404841) (lf 1022425978204897318) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14563942553) (lf 3457393) (lf 999920076306759742) (lf 14563942553)) (node (lf 31339638579221) (lf 117658348355670) (lf 31339638579221) (lf 31339638579221)) (node (lf 1531272257522401300) (lf 117655797940308) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16040911023) (lf 1044959921408114758) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1335429) (lf 1720444884563640414) (lf 8560289127390813863950) (lf 1335429)) (node (lf 15100813471) (lf 95666572296238) (lf 15100813471) (lf 15100813471)) (node (lf 12819341489) (lf 119858445107246) (lf 12819341489) (lf 12819341489)) (node (lf 69825364451415) (lf 1022405085873045518) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 9597722763) (lf 3227941) (lf 990883188224344096) (lf 9597722763)) (node (lf 11879653541) (lf 117656804573268) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 8486529193584326639668) (lf 5973286981) (lf 5973286981)) (node (lf 130307766132901) (lf 1130525562596212762) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10403111059) (lf 3391829) (lf 8560289140584953397286) (lf 10403111059)) (node (lf 97318524510375) (lf 11678236718) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040648847) (lf 17046683768) (lf 16040648847) (lf 16040648847)) (node (lf 811083) (lf 1044959919931719728) (lf 811083) (lf 811083))) (node (node (lf 12550627467) (lf 3375485) (lf 999920078051590232) (lf 12550627467)) (node (lf 134702591025317) (lf 1144040759793533030) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 131949449314388) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507057856721) (lf 127558584336488) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1155205) (lf 3293443) (lf 990910675210141716) (lf 1155205)) (node (lf 12013887651) (lf 13691297868) (lf 12013887651) (lf 12013887651)) (node (lf 855787295642878112) (lf 95665565368366) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 140202699579551) (lf 1130491477332590612) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 9887797121270329483268) (lf 3211569) (lf 8560136014899087638560) (lf 9887797121270329483268)) (node (lf 11611234443) (lf 139646433132551) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 126456320278586) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 1022425977802244128) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 810731505810817156) (lf 3490139) (lf 8560289146082511536176) (lf 810731505810817156)) (node (lf 8781505959233624260750) (lf 14362591318) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206733) (lf 8265123232001670463546) (lf 15101206733) (lf 15101206733)) (node (lf 2056363) (lf 1022425979681292348) (lf 2056363) (lf 2056363))) (node (node (lf 14832607387) (lf 117656804573189) (lf 14832607387) (lf 14832607387)) (node (lf 101716906541208) (lf 11543412780) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076798001593970114710) (lf 1144031961552978006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1666396739890462770) (lf 8191147079233580695564) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 335879) (lf 3326221) (lf 7010609507207108591638) (lf 335879)) (node (lf 8412490009117514285188) (lf 15301640197) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926090784102505085681668) (lf 123157382692916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321433) (lf 1022405086409916438) (lf 15101321433) (lf 15101321433))) (node (node (lf 6420178585566483398790) (lf 3391803) (lf 6789194542823244169252) (lf 6420178585566483398790)) (node (lf 90673421238057828838834188) (lf 119855828107354) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124497688531386436) (lf 15301640276) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66527500755017) (lf 846766896543399972) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3825410071) (lf 3408231) (lf 7969930291925018607676) (lf 3825410071)) (node (lf 11879686313) (lf 1026932875830526028) (lf 11879686313) (lf 11879686313)) (node (lf 5704933395) (lf 8412697194487219961932) (lf 5704933395) (lf 5704933395)) (node (lf 15906676941) (lf 1130517868430622782) (lf 15906676941) (lf 15906676941))) (node (node (lf 990895282853150860) (lf 131951999639664) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 9224218816401005428890) (lf 8043699245025388494892) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123159866687688) (lf 1144037459111116896) (lf 123159866687688) (lf 123159866687688)) (node (lf 9224480056518695862450) (lf 7305586271203111387150) (lf 9224480056518695862450) (lf 9224480056518695862450))))) (node (node (node (node (lf 155655) (lf 1693419987324829752) (lf 7674692289463813898254) (lf 155655)) (node (lf 8191210140627843104910) (lf 1144008872278605868) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 174830805049390) (lf 1026915281094344748) (lf 174830805049390) (lf 174830805049390)) (node (lf 9224371956933029609626) (lf 1022421578413490188) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 1646737) (lf 3244315) (lf 8191210137324945391642) (lf 1646737)) (node (lf 3825541159) (lf 963882479503720524) (lf 3825541159) (lf 3825541159)) (node (lf 127008023060679) (lf 98964100251700) (lf 127008023060679) (lf 127008023060679)) (node (lf 811043) (lf 1022413882771505178) (lf 811043) (lf 811043))) (node (node (lf 14027071633) (lf 3260743) (lf 990893084231794726) (lf 14027071633)) (node (lf 1433647) (lf 1144040758250029158) (lf 1433647) (lf 1433647)) (node (lf 14966989003) (lf 131956428636256) (lf 14966989003) (lf 14966989003)) (node (lf 1080992019110461608) (lf 124809335062566) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 50031738707987) (lf 3424627) (lf 8191327254005001420868) (lf 50031738707987)) (node (lf 33538930286613) (lf 1035947771666677850) (lf 33538930286613) (lf 33538930286613)) (node (lf 65427317923927) (lf 1144034160575987796) (lf 65427317923927) (lf 65427317923927)) (node (lf 1974385) (lf 138003474939984) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1204363) (lf 14093884494345342271550) (lf 6789122476433113088020) (lf 1204363)) (node (lf 15100813465) (lf 12080685108) (lf 15100813465) (lf 15100813465)) (node (lf 1564857) (lf 131953073193006) (lf 1564857) (lf 1564857)) (node (lf 15101321431) (lf 1022418280012775438) (lf 15101321431) (lf 15101321431))) (node (node (lf 10403045515) (lf 3162407) (lf 7969786161343779700768) (lf 10403045515)) (node (lf 15637815465) (lf 123151745449991) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 8855473082258443518004) (lf 7047159881) (lf 7047159881)) (node (lf 134705543946405) (lf 1022408385615937568) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 14161240211) (lf 3424599) (lf 7969840213335401267248) (lf 14161240211)) (node (lf 105015240155279) (lf 1035923582410866734) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071971074081079438) (lf 9371864826031473524794) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1958125) (lf 1022425979412856888) (lf 1958125) (lf 1958125))) (node (node (lf 102815008776331) (lf 3473789) (lf 102815008776331) (lf 102815008776331)) (node (lf 9002857885867424759956) (lf 8855220876281263800364) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 8855419057754612645974) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057660081) (lf 7674485122781442850828) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1105927) (lf 3383707) (lf 8191048005539336503318) (lf 1105927)) (node (lf 55528894308389) (lf 1089620) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277955) (lf 963865985822670894) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 1022418280415428628) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 13758505101) (lf 3326257) (lf 8191210140623480274976) (lf 13758505101)) (node (lf 12550758563) (lf 1026938369496236039) (lf 12550758563) (lf 12550758563)) (node (lf 1679563) (lf 13690896460) (lf 1679563) (lf 1679563)) (node (lf 131407277777063) (lf 1022435873407041568) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1252047977019793414) (lf 3375457) (lf 8191201146618365050936) (lf 1252047977019793414)) (node (lf 62125695688721) (lf 15436333158) (lf 62125695688721) (lf 62125695688721)) (node (lf 16175079633) (lf 9371954898024021098554) (lf 16175079633) (lf 16175079633)) (node (lf 7584194661) (lf 972880880249536572) (lf 7584194661) (lf 7584194661))) (node (node (lf 12684894349) (lf 1294341) (lf 12684894349) (lf 12684894349)) (node (lf 33539064487963) (lf 125355869110316) (lf 33539064487963) (lf 33539064487963)) (node (lf 66526963769431) (lf 1026940569861783642) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007251) (lf 7010609501709550452748) (lf 2007251) (lf 2007251)))) (node (node (node (lf 335889) (lf 3260687) (lf 8191210135125922136086) (lf 335889)) (node (lf 1368103) (lf 15435874309) (lf 1368103) (lf 1368103)) (node (lf 112713432342723) (lf 12080578612) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101321377) (lf 846759199962005526) (lf 15101321377) (lf 15101321377))) (node (node (lf 3288473615) (lf 3522875) (lf 6936804524210208047140) (lf 3288473615)) (node (lf 97318390292621) (lf 1144037459580928096) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 17046683732) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454227497) (lf 1022425978070679588) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5972893717) (lf 3211625) (lf 990910677894496316) (lf 5972893717)) (node (lf 16174686353) (lf 1144026466142371916) (lf 16174686353) (lf 16174686353)) (node (lf 6107586579) (lf 8855464088253328293964) (lf 6107586579) (lf 6107586579)) (node (lf 7584211047) (lf 1044959920871243838) (lf 7584211047) (lf 7584211047))) (node (node (lf 105014166282391) (lf 139648581034110) (lf 105014166282391) (lf 105014166282391)) (node (lf 4094124085) (lf 1008900880974118956) (lf 4094124085) (lf 4094124085)) (node (lf 1008925627905540248) (lf 9372026978707803340900) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523817079) (lf 6493974567954688507918) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 286731) (lf 3113068) (lf 7305793436785970806798) (lf 286731)) (node (lf 1297089471455625232) (lf 11678048302) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819226783) (lf 1144008871808794668) (lf 12819226783) (lf 12819226783)) (node (lf 15101305051) (lf 1130517865075179532) (lf 15101305051) (lf 15101305051))) (node (node (lf 7379454317793767374980) (lf 3244321) (lf 8191327230915257237530) (lf 7379454317793767374980)) (node (lf 7046766629) (lf 1035940073541779532) (lf 7046766629) (lf 7046766629)) (node (lf 15503909063) (lf 8486466143189543338036) (lf 15503909063) (lf 15503909063)) (node (lf 1859747) (lf 1022421579353014298) (lf 1859747) (lf 1859747))) (node (node (lf 1543675923) (lf 3457357) (lf 8560136018197622521894) (lf 1543675923)) (node (lf 61026184060967) (lf 139647037456504) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027382927) (lf 131956697071716) (lf 14027382927) (lf 14027382927)) (node (lf 1080992018976014504) (lf 846773493613166640) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1270064576834265106) (lf 3252619) (lf 8560226107782356140102) (lf 1270064576834265106)) (node (lf 11363464596172608782356) (lf 1026943870946803808) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 65427317907527) (lf 1144037459110920276) (lf 65427317907527) (lf 65427317907527)) (node (lf 13577312605488510992432) (lf 120960775381080) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 1597587) (lf 2089201) (lf 990882087907393556) (lf 1597587)) (node (lf 2885984291) (lf 1026919677798285319) (lf 2885984291) (lf 2885984291)) (node (lf 1548473) (lf 918829987132964910) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 1022425976594284558) (lf 14967070935) (lf 14967070935))) (node (node (lf 13624369291) (lf 3309863) (lf 7231952427191074488352) (lf 13624369291)) (node (lf 3154485291) (lf 126450682986503) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 9372026952319524274228) (lf 15638012103) (lf 15638012103)) (node (lf 9003056068993060733092) (lf 1022418281220735008) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 46732801155093) (lf 3227993) (lf 8191210149419573297200) (lf 46732801155093)) (node (lf 105015105904783) (lf 918833290633904180) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 102262635135034) (lf 1712209) (lf 1712209)) (node (lf 1941675) (lf 124809335210040) (lf 1941675) (lf 1941675))) (node (node (lf 8043618172539877081226) (lf 3383707) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515577) (lf 8043591158634331406380) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 8855464093750886432854) (lf 122609976533143) (lf 122609976533143)) (node (lf 16174948529) (lf 6493974566855176880140) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 581639) (lf 3260681) (lf 8560009908611962896406) (lf 581639)) (node (lf 88255274414891845003001860) (lf 14362001415) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 8486529190285791756334) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315920) (lf 1022425976996937748) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1215980696489771014) (lf 3522869) (lf 990900780410650656) (lf 1215980696489771014)) (node (lf 24741897609229) (lf 1080981567373705302) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663171) (lf 125358016593996) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266394278) (lf 138003474546720) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 711652314142883974) (lf 3490145) (lf 8191327247407931654200) (lf 711652314142883974)) (node (lf 91882494582086001678942224) (lf 102265185271866) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178579145) (lf 963882476215369804) (lf 132505178579145) (lf 132505178579145)) (node (lf 893029) (lf 124809335242812) (lf 893029) (lf 893029))) (node (node (lf 14832279693) (lf 102265185689658) (lf 14832279693) (lf 14832279693)) (node (lf 11584834534455803985946) (lf 139649520484396) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 66526426865689) (lf 9371981937213971415130) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023635) (lf 7969849200743446724620) (lf 2023635) (lf 2023635)))) (node (node (node (lf 598057) (lf 3195157) (lf 990906277297782806) (lf 598057)) (node (lf 10847144904496058220550) (lf 16107233392) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412634141899923931268) (lf 8043618184630142189620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101305041) (lf 1022431474689376278) (lf 15101305041) (lf 15101305041))) (node (node (lf 5435957261) (lf 3309887) (lf 7674692301558441803812) (lf 5435957261)) (node (lf 130304007577765) (lf 1080989263820882020) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 126458199326806) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642281) (lf 1022439172210409508) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10268893333) (lf 3342697) (lf 7674728344649111994430) (lf 10268893333)) (node (lf 3959840787) (lf 131951999451220) (lf 3959840787) (lf 3959840787)) (node (lf 14698569923) (lf 9371981929517390020684) (lf 14698569923) (lf 14698569923)) (node (lf 7449927727) (lf 124809335308356) (lf 7449927727) (lf 7449927727))) (node (node (lf 105014032031895) (lf 11543814188) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685107381) (lf 1144008871808499756) (lf 12685107381) (lf 12685107381)) (node (lf 52232909840411) (lf 1022395190134030348) (lf 52232909840411) (lf 52232909840411)) (node (lf 8523800663) (lf 8191075022739054264334) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 548899) (lf 25502253116) (lf 990906276760911886) (lf 548899)) (node (lf 1297089471455625232) (lf 963865983540641799) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 140200551866543) (lf 102266258800686) (lf 140200551866543) (lf 140200551866543)) (node (lf 1826911) (lf 1022439170599796748) (lf 1826911) (lf 1826911))) (node (node (lf 2885787659) (lf 3359011) (lf 6789140497428692369440) (lf 2885787659)) (node (lf 11342766245) (lf 1144026463994478597) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 8265123228703135580212) (lf 5436416071) (lf 5436416071)) (node (lf 13134568226422340206660) (lf 1130517866014703642) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 1812127763) (lf 3244369) (lf 990910676418101286) (lf 1812127763)) (node (lf 91277957943850287122169894) (lf 94568603877420) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966939847) (lf 15436021862) (lf 14966939847) (lf 14966939847)) (node (lf 892971) (lf 1022431476434206768) (lf 892971) (lf 892971))) (node (node (lf 12550660251) (lf 3449251) (lf 990910679236673616) (lf 12550660251)) (node (lf 99517816152213) (lf 125354929750116) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511405016791359471638) (lf 1144039658134208596) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16175194321) (lf 1130525566756962392) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 106501) (lf 3162371) (lf 7969840197942238478356) (lf 106501)) (node (lf 11208532131) (lf 12482723845) (lf 11208532131) (lf 11208532131)) (node (lf 12416589985) (lf 981880382318870574) (lf 12416589985) (lf 12416589985)) (node (lf 14967070879) (lf 1022439170734014478) (lf 14967070879) (lf 14967070879))) (node (node (lf 9887652990688889487364) (lf 3522861) (lf 7674692299359418548256) (lf 9887652990688889487364)) (node (lf 3959775243) (lf 8053751815) (lf 3959775243) (lf 3959775243)) (node (lf 14564335817) (lf 117660227125306) (lf 14564335817) (lf 14564335817)) (node (lf 61029942616103) (lf 1130506871300915232) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10182981059645284720644) (lf 3359067) (lf 990910677089189936) (lf 10182981059645284720644)) (node (lf 8781505959783715651750) (lf 1144013272002838580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396644407632368042000) (lf 8412679170193105797178) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1958059) (lf 855787289937690684) (lf 1958059) (lf 1958059))) (node (node (lf 10403094669) (lf 3506559) (lf 10403094669) (lf 10403094669)) (node (lf 1405189058262794264) (lf 8855247897879028072492) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8191327264458147414166) (lf 1035945570093285462) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974899) (lf 7674584201973245181964) (lf 974899) (lf 974899)))) (node (node (node (lf 1630343) (lf 3195149) (lf 6936804516513626652694) (lf 1630343)) (node (lf 99517413531813) (lf 14630469639) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412161093) (lf 112162266251316) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025212121) (lf 124809334915092) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 11745239183) (lf 3277113) (lf 8191327234213792120864) (lf 11745239183)) (node (lf 33538124849165) (lf 1008926172358901850) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504331) (lf 139651667968076) (lf 14698504331) (lf 14698504331)) (node (lf 62129454243941) (lf 1130531060557086752) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 963857191810515078) (lf 3424613) (lf 7674701321951836094524) (lf 963857191810515078)) (node (lf 11879702701) (lf 102265185566778) (lf 11879702701) (lf 11879702701)) (node (lf 8855446076609772716176) (lf 112158239785036) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 892973) (lf 1044938474623098940) (lf 892973) (lf 892973))) (node (node (lf 990879889287708812) (lf 119857371734106) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 105015911211163) (lf 8264979109117012951084) (lf 105015911211163) (lf 105015911211163)) (node (lf 103972048106303450790821912) (lf 9371972933313251541088) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056371) (lf 8191291194421656813580) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1384583) (lf 3326229) (lf 1044956069896192022) (lf 1384583)) (node (lf 783718705347707014) (lf 17046683655) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1630279) (lf 918833285667848244) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 1022439171270885398) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9731956877) (lf 3178821) (lf 7674701308757696561188) (lf 9731956877)) (node (lf 103915460010125) (lf 125352379449351) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629901) (lf 123159932829786) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789404901) (lf 1130504672680280102) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10805780629) (lf 3285391) (lf 8560226103384309628990) (lf 10805780629)) (node (lf 12550824099) (lf 1008923974879150166) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 1008923970718318676) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974511) (lf 1022435875957178438) (lf 1974511) (lf 1974511))) (node (node (lf 122608365592731) (lf 918828887084204039) (lf 122608365592731) (lf 122608365592731)) (node (lf 12685107373) (lf 963864886311043116) (lf 12685107373) (lf 12685107373)) (node (lf 1558295504352788506) (lf 1022405085738827788) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 16577781975) (lf 990883187016384526) (lf 16577781975) (lf 16577781975)))))) (node (node (node (node (node (lf 155653) (lf 1693419988264484952) (lf 7305739393590442262542) (lf 155653)) (node (lf 7010483411371519295630) (lf 1080958476085460999) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564735) (lf 9371954890327439704108) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 1022418279878557708) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1646725) (lf 3293463) (lf 7010609509406131847194) (lf 1646725)) (node (lf 1384489) (lf 1080966174076698682) (lf 1384489) (lf 1384489)) (node (lf 12027736550504384708614) (lf 1008905279020630068) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 827491) (lf 1022407285701640218) (lf 827491) (lf 827491))) (node (node (lf 11879456909) (lf 3162439) (lf 7969786164642314584102) (lf 11879456909)) (node (lf 8707709976289488486540) (lf 126452897874022) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 139652607492186) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789388489) (lf 1022431475763118118) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14564139161) (lf 3482023) (lf 7969930296323065118788) (lf 14564139161)) (node (lf 33538661834773) (lf 1144031963700510806) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761367) (lf 1144031961552699476) (lf 1761367) (lf 1761367)) (node (lf 2089199) (lf 1022435876628267088) (lf 2089199) (lf 2089199)))) (node (node (node (lf 1138823) (lf 1720444884563640382) (lf 7969669061156398088212) (lf 1138823)) (node (lf 10805829785) (lf 1144009971790233646) (lf 10805829785) (lf 10805829785)) (node (lf 1564861) (lf 123156980039726) (lf 1564861) (lf 1564861)) (node (lf 1576329145255452758) (lf 1022407284896333838) (lf 1576329145255452758) (lf 1576329145255452758))) (node (node (lf 10403029131) (lf 3260709) (lf 8560036935707285307424) (lf 10403029131)) (node (lf 12416524453) (lf 119855827861588) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 8855464075059188760628) (lf 7047028805) (lf 7047028805)) (node (lf 134705812644005) (lf 1044959918455324698) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 12013723795) (lf 3424597) (lf 6936804530807277813808) (lf 12013723795)) (node (lf 97318524510351) (lf 837765198806204462) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040845455) (lf 918836584202731578) (lf 16040845455) (lf 16040845455)) (node (lf 811051) (lf 846777891659677752) (lf 811051) (lf 811051))) (node (node (lf 14698111115) (lf 3391869) (lf 1044956074325377112) (lf 14698111115)) (node (lf 134702591025301) (lf 1144046257351671920) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653084887) (lf 1144046255204073556) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507057856689) (lf 1044959923018727518) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1220741) (lf 3326211) (lf 8191327227616722354196) (lf 1220741)) (node (lf 1351717) (lf 13690830855) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 1144009971320127534) (lf 1597507) (lf 1597507)) (node (lf 17114587295) (lf 1022407285298987028) (lf 17114587295) (lf 17114587295))) (node (node (lf 11610988683) (lf 3244337) (lf 7674701306558673305632) (lf 11610988683)) (node (lf 11745452195) (lf 139647037456468) (lf 11745452195) (lf 11745452195)) (node (lf 6107537483) (lf 131953878499386) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563847118798886) (lf 1022431475360464928) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1237015) (lf 3162463) (lf 7674692312553558081592) (lf 1237015)) (node (lf 1450033) (lf 14631026778) (lf 1450033) (lf 1450033)) (node (lf 16174948557) (lf 8412697184591615311930) (lf 16174948557) (lf 16174948557)) (node (lf 1663147) (lf 936852083230507068) (lf 1663147) (lf 1663147))) (node (node (lf 10805747853) (lf 94568604295212) (lf 10805747853) (lf 10805747853)) (node (lf 1531963) (lf 117659287601196) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 8412724223781565628506) (lf 1777753) (lf 1777753)) (node (lf 2023669) (lf 6936804511016068513804) (lf 2023669) (lf 2023669)))) (node (node (node (lf 598023) (lf 3162383) (lf 7969840199041750106134) (lf 598023)) (node (lf 8412526037914533249156) (lf 15301910628) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 125356405981236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179297) (lf 1130491477466808342) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1187857) (lf 3440955) (lf 990888686051000356) (lf 1187857)) (node (lf 90673421238059478307602444) (lf 1144034161046044762) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124497688531386380) (lf 15435874388) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 66527500754985) (lf 1022420480512458788) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5972893719) (lf 3424615) (lf 990906279847919676) (lf 5972893719)) (node (lf 11879686289) (lf 1035940075085283404) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 8486484170782192386124) (lf 6107619411) (lf 6107619411)) (node (lf 15906676909) (lf 1022435875420307518) (lf 15906676909) (lf 15906676909))) (node (node (lf 88521357615255) (lf 10604306552) (lf 88521357615255) (lf 88521357615255)) (node (lf 9224227823600260169882) (lf 8412634126500250615852) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008925627905540248) (lf 8855473108646722584676) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16443547829) (lf 990874390923231246) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 286727) (lf 2089211) (lf 7969840194643703595022) (lf 286727)) (node (lf 8191210140627843072142) (lf 1144008871808172039) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325103) (lf 8855473077860397006892) (lf 12819325103) (lf 12819325103)) (node (lf 9224362949183415074970) (lf 1022424876948422668) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 1384601) (lf 3277083) (lf 990900780007997466) (lf 1384601)) (node (lf 7046766631) (lf 981896878013235276) (lf 7046766631) (lf 7046766631)) (node (lf 14430036163) (lf 1144013269855010868) (lf 14430036163) (lf 14430036163)) (node (lf 1876195) (lf 1022418280818081818) (lf 1876195) (lf 1876195))) (node (node (lf 14027202705) (lf 3293511) (lf 8560118003799113007142) (lf 14027202705)) (node (lf 26941189349415) (lf 1144046255673950320) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027415695) (lf 15033368672) (lf 14027415695) (lf 14027415695)) (node (lf 8855486620552901755048) (lf 1022439172344627238) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 50031738707979) (lf 3473779) (lf 8560262135479863541828) (lf 50031738707979)) (node (lf 31339638464533) (lf 1080983767940464730) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775720983) (lf 1026943867054456916) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856913489) (lf 1022439175163199568) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1335435) (lf 17114718431) (lf 6936696429023057936404) (lf 1335435)) (node (lf 1319057) (lf 12080701492) (lf 1319057) (lf 1319057)) (node (lf 1564849) (lf 11677925422) (lf 1564849) (lf 1564849)) (node (lf 123710025162911) (lf 846754801915494414) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 11476787339) (lf 3211559) (lf 990888685782564896) (lf 11476787339)) (node (lf 15637881001) (lf 125351037140997) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 1035926878395613236) (lf 13490512069) (lf 13490512069)) (node (lf 9003074085041039229124) (lf 1130494776672829472) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7748434236364146507923) (lf 3490135) (lf 990895283926171696) (lf 7748434236364146507923)) (node (lf 131403519221903) (lf 1144009973467955246) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065159822) (lf 963872580610719802) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1941731) (lf 1022431476971077688) (lf 1941731) (lf 1941731))) (node (node (lf 120409073901723) (lf 3506557) (lf 120409073901723) (lf 120409073901723)) (node (lf 9002839869819446395028) (lf 98967589650476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 9371927891819419615318) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175145169) (lf 6051198665889813790732) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 122887) (lf 3178761) (lf 6789122477532624715798) (lf 122887)) (node (lf 55528894341157) (lf 1106004) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 9371909855430677545006) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 846758100450377748) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 13758734477) (lf 3375413) (lf 7305793446681575456800) (lf 13758734477)) (node (lf 12550758539) (lf 1026938371845161046) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 117661435084876) (lf 13758980291) (lf 13758980291)) (node (lf 135805324288167) (lf 1130522264463933472) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 118207768879251) (lf 3408225) (lf 7969849224932702535736) (lf 118207768879251)) (node (lf 62125695672361) (lf 16107421808) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101206673) (lf 8486529196882861523002) (lf 15101206673) (lf 15101206673)) (node (lf 925805) (lf 1022435875286089788) (lf 925805) (lf 925805))) (node (node (lf 14832377997) (lf 1294469) (lf 14832377997) (lf 14832377997)) (node (lf 34638576115739) (lf 126455380754476) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769429) (lf 9371972930014716657754) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007219) (lf 7674692288364302270476) (lf 2007219) (lf 2007219)))) (node (node (node (lf 598033) (lf 3293455) (lf 8191237156723686408214) (lf 598033)) (node (lf 56628003282983) (lf 15436128358) (lf 56628003282983) (lf 56628003282983)) (node (lf 125907840311491) (lf 139650057355316) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890961617) (lf 1022420479572934678) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5435957263) (lf 3195197) (lf 7674674287159932289060) (lf 5435957263)) (node (lf 95119232770189) (lf 1035953267547095140) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849485) (lf 119861129461846) (lf 121509793849485) (lf 121509793849485)) (node (lf 66527500738633) (lf 1022431475628900388) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3825475609) (lf 3228009) (lf 8191327249606954909756) (lf 3825475609)) (node (lf 8855234388183685070992) (lf 117658348077140) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698602707) (lf 1026932873280389196) (lf 14698602707) (lf 14698602707)) (node (lf 8523751535) (lf 1022425980218163268) (lf 8523751535) (lf 8523751535))) (node (node (lf 122606352326807) (lf 810742499852582956) (lf 122606352326807) (lf 122606352326807)) (node (lf 4094124077) (lf 1035922479140995116) (lf 4094124077) (lf 4094124077)) (node (lf 123159866572952) (lf 9372026979807314968678) (lf 123159866572952) (lf 123159866572952)) (node (lf 8121147495) (lf 7674566188674247294990) (lf 8121147495) (lf 8121147495))))) (node (node (node (node (lf 548875) (lf 25502253116) (lf 7969885230639977381902) (lf 548875)) (node (lf 158336117121048) (lf 837765197128482862) (lf 158336117121048) (lf 158336117121048)) (node (lf 17114325167) (lf 98967723868206) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 972854491970469900) (lf 14832853197) (lf 14832853197))) (node (node (lf 1138699) (lf 3277089) (lf 999920073890840602) (lf 1138699)) (node (lf 3825606697) (lf 1080976068271767559) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 8855401024664405458996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 1022424877887946778) (lf 1876069) (lf 1876069))) (node (node (lf 1812111379) (lf 3490125) (lf 7969849215037097885734) (lf 1812111379)) (node (lf 34637904994319) (lf 810742501530304556) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040845521) (lf 15301804132) (lf 16040845521) (lf 16040845521)) (node (lf 909421) (lf 1022420481317765168) (lf 909421) (lf 909421))) (node (node (lf 1270064576834265098) (lf 3375481) (lf 8191327255104513048646) (lf 1270064576834265098)) (node (lf 11363464594523139899412) (lf 1144037461258649696) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 52232641372183) (lf 1035953265466703956) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312605488510795824) (lf 124809335472216) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 1597603) (lf 2089185) (lf 7674674278363839266836) (lf 1597603)) (node (lf 2886000675) (lf 1035926877187244039) (lf 2886000675) (lf 2886000675)) (node (lf 12685025441) (lf 7896125293534955274286) (lf 12685025441) (lf 12685025441)) (node (lf 140202699612375) (lf 1022431474152505358) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 7453250302387237781643) (lf 3326247) (lf 7969822190140798730272) (lf 7453250302387237781643)) (node (lf 3959791659) (lf 126452897726548) (lf 3959791659) (lf 3959791659)) (node (lf 14027399365) (lf 1144013269855305780) (lf 14027399365) (lf 14027399365)) (node (lf 9003074083391570215076) (lf 1130504672277626912) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10182836929063844724740) (lf 3277145) (lf 7674737344151785357360) (lf 10182836929063844724740)) (node (lf 105015105872015) (lf 98966650388532) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192781) (lf 1144016568389894202) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958115) (lf 1022439173552586808) (lf 1958115) (lf 1958115))) (node (node (lf 10805797013) (lf 3408255) (lf 10805797013) (lf 10805797013)) (node (lf 66524279119913) (lf 8264952087519248678956) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804653068439) (lf 1026938370838528086) (lf 135804653068439) (lf 135804653068439)) (node (lf 8892402629997261095088) (lf 7674566187574735667212) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1171591) (lf 3293449) (lf 8191093041535610290198) (lf 1171591)) (node (lf 99517413499043) (lf 14362402902) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 9372026949020989390894) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315872) (lf 1022431474555158548) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 9961448974183116652550) (lf 3178809) (lf 8560181050895361425440) (lf 9961448974183116652550)) (node (lf 33538393350181) (lf 117656804851798) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794251) (lf 126457528238156) (lf 1794251) (lf 1794251)) (node (lf 8781695141208057757862) (lf 1022439171941974048) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7895918115861830975622) (lf 3514795) (lf 999920075904106552) (lf 7895918115861830975622)) (node (lf 11216124826914795094032) (lf 963872585442574394) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353741) (lf 1008918473160163404) (lf 132506252353741) (lf 132506252353741)) (node (lf 7315693645) (lf 999902478013808700) (lf 7315693645) (lf 7315693645))) (node (node (lf 14832607381) (lf 112160790339660) (lf 14832607381) (lf 14832607381)) (node (lf 11584825526706189451290) (lf 7527109346167288709164) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66526963769417) (lf 9372026973210245202010) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023603) (lf 8191210129628363997196) (lf 2023603) (lf 2023603)))) (node (node (node (lf 79791760605869320014184452) (lf 3227925) (lf 8191291199919214952470) (lf 79791760605869320014184452)) (node (lf 10847144907794660253702) (lf 1089656) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1026930679425286276) (lf 8264979113515059462196) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709890896033) (lf 1130517865746268182) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 3288604689) (lf 3350935) (lf 7969840206738331500580) (lf 3288604689)) (node (lf 103915728511117) (lf 1080989262411497479) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301325) (lf 131955757547606) (lf 121510062301325) (lf 121510062301325)) (node (lf 108807456308923179341512744) (lf 1044959919126413348) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10805780631) (lf 3359083) (lf 7969930293024530235454) (lf 10805780631)) (node (lf 12550840499) (lf 10604183636) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 1080976068808933452) (lf 14698569875) (lf 14698569875)) (node (lf 8523735087) (lf 1022439174357893188) (lf 8523735087) (lf 8523735087))) (node (node (lf 122606218076311) (lf 11543085063) (lf 122606218076311) (lf 122606218076311)) (node (lf 12685107373) (lf 8043744281021662281772) (lf 12685107373) (lf 12685107373)) (node (lf 1558297154224275530) (lf 1022398488668962828) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 7986798679) (lf 8560009904213916385294) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089087) (lf 990910674807488526) (lf 77978150488493595035746308)) (node (lf 10805829785) (lf 963865986829303854) (lf 10805829785) (lf 10805829785)) (node (lf 140200551866527) (lf 112161863598126) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690034775) (lf 1130525561656688652) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1812062219) (lf 3457315) (lf 6936714450018637217824) (lf 1812062219)) (node (lf 11879653543) (lf 1144026464464650316) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 8855419039062914973748) (lf 5973286983) (lf 5973286983)) (node (lf 13134568226422340206628) (lf 1022435873004388378) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 3422773267) (lf 3260753) (lf 8191327237512327004198) (lf 3422773267)) (node (lf 91277957880799342247591950) (lf 1026915283644481580) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 13624729743) (lf 139653412798566) (lf 13624729743) (lf 13624729743)) (node (lf 909411) (lf 1022435874480783408) (lf 909411) (lf 909411))) (node (node (lf 14698143899) (lf 3473785) (lf 8560262142076933308496) (lf 14698143899)) (node (lf 103916265447589) (lf 1144039660281905252) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110882003) (lf 1080990361923141716) (lf 122610110882003) (lf 122610110882003)) (node (lf 16175194289) (lf 1044959922616074328) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 172037) (lf 3195139) (lf 990895282047123476) (lf 172037)) (node (lf 11476967587) (lf 12483338298) (lf 11476967587) (lf 11476967587)) (node (lf 1515697) (lf 1008901980485746734) (lf 1515697) (lf 1515697)) (node (lf 140202699612319) (lf 1044959917650018318) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 9887797105876965343236) (lf 3359023) (lf 7969840204539308245024) (lf 9887797105876965343236)) (node (lf 11745468587) (lf 9060679764) (lf 11745468587) (lf 11745468587)) (node (lf 15638077641) (lf 119859250413626) (lf 15638077641) (lf 15638077641)) (node (lf 65427989127239) (lf 1022421579755667488) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 10268876947) (lf 3391835) (lf 8191327243009885143088) (lf 10268876947)) (node (lf 8781442908838841073806) (lf 12483543098) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716465226405969936) (lf 8855401027962940342330) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1859787) (lf 882808887701962812) (lf 1859787) (lf 1859787))) (node (node (lf 14832328853) (lf 3539327) (lf 14832328853) (lf 14832328853)) (node (lf 11511308765289616048152) (lf 9371756731943835041836) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061571222) (lf 9371981935014948159574) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 811091) (lf 8191093036038052151308) (lf 811091) (lf 811091)))) (node (node (node (lf 57349) (lf 3244301) (lf 7969822184643240591382) (lf 57349)) (node (lf 125906229469349) (lf 14630838362) (lf 125906229469349) (lf 125906229469349)) (node (lf 55530505183301) (lf 12080283700) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321437) (lf 1130525562193559572) (lf 15101321437) (lf 15101321437))) (node (node (lf 96217938911371) (lf 3309881) (lf 999920074293493792) (lf 96217938911371)) (node (lf 90671650296583557193433100) (lf 1035947767908483079) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 14362001492) (lf 1679437) (lf 1679437)) (node (lf 66527500755045) (lf 1022408385884373028) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1253401) (lf 3457381) (lf 7969849227131725791292) (lf 1253401)) (node (lf 132503030849709) (lf 1144016570537721914) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 8043744298613848326220) (lf 1728595) (lf 1728595)) (node (lf 16175177957) (lf 1044959920737026108) (lf 16175177957) (lf 16175177957))) (node (node (lf 990895282853200020) (lf 123155906617440) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 9224227824150620029098) (lf 837764096744439852) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103972048137830297584074776) (lf 8855473106447699329120) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1859795) (lf 990910674673270796) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1646727) (lf 3162391) (lf 8560289131788860375062) (lf 1646727)) (node (lf 8486285992611741450374) (lf 17046757502) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027664485213765386246) (lf 7896125296833490157620) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15101272225) (lf 1130525562327777302) (lf 15101272225) (lf 15101272225))) (node (node (lf 10805715087) (lf 3195205) (lf 8191210142822503530532) (lf 10805715087)) (node (lf 130303739076749) (lf 1144039658604183652) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 125358956118106) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108608659657) (lf 846767996055027750) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12416393365) (lf 3375473) (lf 990910678028714046) (lf 12416393365)) (node (lf 12550824083) (lf 1026938373388664918) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522516036) (lf 1026938369496236116) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16175194287) (lf 1130522267014070342) (lf 16175194287) (lf 16175194287))) (node (node (lf 105014031999119) (lf 1026915281966759980) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058221) (lf 9371909854331165917228) (lf 12685058221) (lf 12685058221)) (node (lf 122610379350219) (lf 1130491476795719692) (lf 122610379350219) (lf 122610379350219)) (node (lf 139654554501334) (lf 7674638246268285353998) (lf 139654554501334) (lf 139654554501334)))))) (node (node (node (node (node (lf 548869) (lf 1693419988264484920) (lf 990893082621181966) (lf 548869)) (node (lf 8191075032088930599054) (lf 94566053412871) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216705583) (lf 8486529189186280128556) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956933029675210) (lf 846753702403866636) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 1253521) (lf 3326231) (lf 7674692296060883664922) (lf 1253521)) (node (lf 2751782949) (lf 1144016568389681157) (lf 2751782949) (lf 2751782949)) (node (lf 13490512067) (lf 1026919677798547508) (lf 13490512067) (lf 13490512067)) (node (lf 843875) (lf 1022408385213284378) (lf 843875) (lf 843875))) (node (node (lf 14026940557) (lf 3211591) (lf 990888686185218086) (lf 14026940557)) (node (lf 8707709974640019669132) (lf 1144040757645852677) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 125359358771296) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789388457) (lf 1022435873809694758) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7969822190145161576596) (lf 3359091) (lf 8560226106682844512324) (lf 7969822190145161576596)) (node (lf 29140480991253) (lf 1008926173902405722) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587207) (lf 1008926169741606996) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114718383) (lf 1130522267685158992) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1204359) (lf 1720444884563509310) (lf 8191029990041315360788) (lf 1204359)) (node (lf 15100813471) (lf 1144009971924451374) (lf 15100813471) (lf 15100813471)) (node (lf 12819308721) (lf 125356003328046) (lf 12819308721) (lf 12819308721)) (node (lf 15101321435) (lf 1022408384407977998) (lf 15101321435) (lf 15101321435))) (node (node (lf 11476770955) (lf 3309861) (lf 6936768493214165762080) (lf 11476770955)) (node (lf 15637749925) (lf 123151745449989) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 1026919679140855860) (lf 5973352521) (lf 5973352521)) (node (lf 128108474179749) (lf 1022407286104293408) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14161207443) (lf 3473749) (lf 990893084902883376) (lf 14161207443)) (node (lf 97318524477583) (lf 95668115505198) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978771065159878) (lf 8043699252721969889338) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 614443) (lf 1022420481854636088) (lf 614443) (lf 614443))) (node (node (lf 14698373275) (lf 3416479) (lf 8560289168072744091736) (lf 14698373275)) (node (lf 6936804533563976614036) (lf 139648580960376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881943) (lf 139646433427540) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175177937) (lf 5903597691702104670220) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1351813) (lf 3416479) (lf 999920073488187412) (lf 1351813)) (node (lf 55528894275619) (lf 13691314252) (lf 55528894275619) (lf 55528894275619)) (node (lf 4765294659) (lf 8043744282121173909550) (lf 4765294659) (lf 4765294659)) (node (lf 9371954918371161194654) (lf 1022408384810631188) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 13758472331) (lf 3260721) (lf 7969849211738563002400) (lf 13758472331)) (node (lf 12550791339) (lf 981902375571374166) (lf 12550791339) (lf 12550791339)) (node (lf 6107521091) (lf 12483231802) (lf 6107521091) (lf 6107521091)) (node (lf 108203214755541699262988326) (lf 1130517866417356832) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1252013892092182534) (lf 3277151) (lf 7969840217733447778360) (lf 1252013892092182534)) (node (lf 62125695688749) (lf 15033679968) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101206729) (lf 981886981401952314) (lf 15101206729) (lf 15101206729)) (node (lf 9224444023323630321834) (lf 1022431477239513148) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12684894357) (lf 95668115906606) (lf 12684894357) (lf 12684894357)) (node (lf 34638710399027) (lf 119858310889516) (lf 34638710399027) (lf 34638710399027)) (node (lf 53332287348821) (lf 8486529214475047567450) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056437) (lf 990893082486964236) (lf 2056437) (lf 2056437)))) (node (node (node (lf 204805) (lf 3211535) (lf 990895282181341206) (lf 204805)) (node (lf 8412526040113556504708) (lf 15301640199) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 126455917625396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321425) (lf 1022413882503069718) (lf 15101321425) (lf 15101321425))) (node (node (lf 1140973581) (lf 3473723) (lf 8191147092427720228900) (lf 1140973581)) (node (lf 97318390292645) (lf 1144034161180262490) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124496039062568972) (lf 16107044948) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 66528037642341) (lf 1022421580024102948) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214797333) (lf 3457383) (lf 8191291220809935880252) (lf 2214797333)) (node (lf 16174686381) (lf 1080976071359070284) (lf 16174686381) (lf 16174686381)) (node (lf 5839151171) (lf 8855419052257054507084) (lf 5839151171) (lf 5839151171)) (node (lf 15906480301) (lf 1130522266477199422) (lf 15906480301) (lf 15906480301))) (node (node (lf 88521357615247) (lf 139648580960261) (lf 88521357615247) (lf 88521357615247)) (node (lf 1548349) (lf 9371864818334892130348) (lf 1548349) (lf 1548349)) (node (lf 123159866687640) (lf 1035953266674679908) (lf 123159866687640) (lf 123159866687640)) (node (lf 16443539636) (lf 8191029986742780477454) (lf 16443539636) (lf 16443539636))))) (node (node (node (node (lf 548871) (lf 2056411) (lf 990895281644470286) (lf 548871)) (node (lf 1318945) (lf 11678031918) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 1035922480349102124) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956382669815962) (lf 1022425976460066828) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1646745) (lf 3178785) (lf 990906277566218266) (lf 1646745)) (node (lf 3288670245) (lf 1008918475777507404) (lf 3288670245) (lf 3288670245)) (node (lf 15503777987) (lf 8043744285419708792884) (lf 15503777987) (lf 15503777987)) (node (lf 1892579) (lf 846761398985261082) (lf 1892579) (lf 1892579))) (node (node (lf 7674638256168252850316) (lf 3342663) (lf 7969840207837843128358) (lf 7674638256168252850316)) (node (lf 34637904994343) (lf 1144046255204073479) (lf 34637904994343) (lf 34637904994343)) (node (lf 14966988999) (lf 139653010145376) (lf 14966988999) (lf 14966988999)) (node (lf 1049465172316979368) (lf 1044959919260631078) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1270046982567772170) (lf 3506547) (lf 999920076709412932) (lf 1270046982567772170)) (node (lf 33538661720085) (lf 119857371611226) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106488855) (lf 1035951066443415636) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129454063665) (lf 1130525566220091472) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1597579) (lf 17114587327) (lf 7231862348601457147924) (lf 1597579)) (node (lf 1843361) (lf 98961684070407) (lf 1843361) (lf 1843361)) (node (lf 1564833) (lf 139649654702126) (lf 1564833) (lf 1564833)) (node (lf 17114603743) (lf 1022420479036063758) (lf 17114603743) (lf 17114603743))) (node (node (lf 13624270987) (lf 3227943) (lf 8191147090228696973344) (lf 13624270987)) (node (lf 8560118009301034123428) (lf 125351037140999) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399367) (lf 9371981916323250487348) (lf 14027399367) (lf 14027399367)) (node (lf 9003074085041039229092) (lf 1022413883174158368) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1220629) (lf 3178841) (lf 8191201142220318539824) (lf 1220629)) (node (lf 105015105904807) (lf 12080889908) (lf 105015105904807) (lf 105015105904807)) (node (lf 1071978771065127054) (lf 1008908577555513402) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056429) (lf 1130517868027969592) (lf 2056429) (lf 2056429))) (node (node (lf 120409073868947) (lf 3539325) (lf 120409073868947) (lf 120409073868947)) (node (lf 9002857884217955877012) (lf 7527082324569524437036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976631447) (lf 8412724221582542372950) (lf 122609976631447) (lf 122609976631447)) (node (lf 16175145137) (lf 8191020978444014092300) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 188423) (lf 3211529) (lf 7969714098252183502870) (lf 188423)) (node (lf 88253503491431971867082756) (lf 14362001413) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161584323) (lf 8855419035764380090414) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 1022420479438716948) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7527046280383705464964) (lf 3424565) (lf 990899680899006496) (lf 7527046280383705464964)) (node (lf 6862972516324592599178) (lf 1035945570965700694) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698520779) (lf 119860458373196) (lf 14698520779) (lf 14698520779)) (node (lf 128108608413863) (lf 120957017284640) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 118208171548823) (lf 3440993) (lf 8191210153817619808312) (lf 118208171548823)) (node (lf 62125695672337) (lf 1294456) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174948497) (lf 8855464078357723643962) (lf 16174948497) (lf 16174948497)) (node (lf 7584194637) (lf 1130522266342981692) (lf 7584194637) (lf 7584194637))) (node (node (lf 14832607393) (lf 1294343) (lf 14832607393) (lf 14832607393)) (node (lf 11584834534455804051498) (lf 131952938975276) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332287332377) (lf 8855473103149164445786) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056439) (lf 8191201122429109239820) (lf 2056439) (lf 2056439)))) (node (node (node (lf 335897) (lf 3326223) (lf 990900779739562006) (lf 335897)) (node (lf 10846892702916925472774) (lf 16107217008) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 125907840344261) (lf 837768492375031860) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305049) (lf 1022424877619511318) (lf 15101305049) (lf 15101305049))) (node (node (lf 2214731789) (lf 3309885) (lf 990893084097576996) (lf 2214731789)) (node (lf 103915728511141) (lf 1035953265466703879) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 123159664394326) (lf 121510062301381) (lf 121510062301381)) (node (lf 66527500738601) (lf 1022435873675477028) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5972959257) (lf 3260777) (lf 999920076172542012) (lf 5972959257)) (node (lf 1466419) (lf 119857371365460) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 8855473095452583051340) (lf 14430134467) (lf 14430134467)) (node (lf 7584210991) (lf 1022431477776384068) (lf 7584210991) (lf 7584210991))) (node (node (lf 122606352326799) (lf 810742494416699399) (lf 122606352326799) (lf 122606352326799)) (node (lf 4094074925) (lf 1080958476085788716) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 1144040757646000230) (lf 1794139) (lf 1794139)) (node (lf 8121147479) (lf 7969714093854136991758) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 286739) (lf 3113020) (lf 990900779202691086) (lf 286739)) (node (lf 158336117121040) (lf 95666572001326) (lf 158336117121040) (lf 158336117121040)) (node (lf 17114325151) (lf 7896017207143898185774) (lf 17114325151) (lf 17114325151)) (node (lf 15101305037) (lf 1022435872064864268) (lf 15101305037) (lf 15101305037))) (node (node (lf 1006739467) (lf 3293473) (lf 1044956070164627482) (lf 1006739467)) (node (lf 7046832169) (lf 1080976069815566412) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 963869284357554228) (lf 1646665) (lf 1646665)) (node (lf 59930430971941) (lf 1022425977399590938) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 3422724115) (lf 3178833) (lf 990896382766727206) (lf 3422724115)) (node (lf 34637770711055) (lf 11544018988) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966988943) (lf 139653278580836) (lf 14966988943) (lf 14966988943)) (node (lf 893027) (lf 1022424879364341808) (lf 893027) (lf 893027))) (node (node (lf 10671579283) (lf 3408249) (lf 8560262136579375169606) (lf 10671579283)) (node (lf 101716973740197) (lf 1035953269224816740) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 1080989262411497556) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488242360368) (lf 138003475005528) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 7158066364012550996100) (lf 1974497) (lf 990893083023835156) (lf 7158066364012550996100)) (node (lf 3422871587) (lf 1144013269854748677) (lf 3422871587) (lf 3422871587)) (node (lf 1548465) (lf 9371864819434403758126) (lf 1548465) (lf 1548465)) (node (lf 122610245099679) (lf 1022435872199081998) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1155085) (lf 3440941) (lf 990893083829141536) (lf 1155085)) (node (lf 3959808043) (lf 131948912214021) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 112162668904506) (lf 14564270277) (lf 14564270277)) (node (lf 1892455) (lf 846764697520144416) (lf 1892455) (lf 1892455))) (node (node (lf 10182981044251920580612) (lf 3293529) (lf 990906279042613296) (lf 10182981044251920580612)) (node (lf 131404458745999) (lf 981883685417205812) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750395921) (lf 8043744288718243676218) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056431) (lf 1130525564609478712) (lf 2056431) (lf 2056431))) (node (node (lf 10805797005) (lf 3441023) (lf 10805797005) (lf 10805797005)) (node (lf 66524279119897) (lf 8412526040109193527340) (lf 66524279119897) (lf 66524279119897)) (node (lf 135804116066455) (lf 9371972927815693402198) (lf 135804116066455) (lf 135804116066455)) (node (lf 974947) (lf 990879888347234316) (lf 974947) (lf 974947)))) (node (node (node (lf 1237127) (lf 3326217) (lf 8191102048734865047574) (lf 1237127)) (node (lf 125905692565667) (lf 14630469637) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505150531) (lf 1144009971320422446) (lf 55530505150531) (lf 55530505150531)) (node (lf 1585320401457250336) (lf 1130517865612050452) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1215997189231337478) (lf 3211577) (lf 990906277968871456) (lf 1215997189231337478)) (node (lf 26941055082509) (lf 1144031961552699399) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663115) (lf 131955086458956) (lf 1663115) (lf 1663115)) (node (lf 9076870067985174806694) (lf 1130525562998865952) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 963853893275631750) (lf 3375461) (lf 8560289150480558047288) (lf 963853893275631750)) (node (lf 11216124826914660876304) (lf 1026922980225876026) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085556881) (lf 1026932871938080844) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315693613) (lf 1022439173821022268) (lf 7315693613) (lf 7315693613))) (node (node (lf 14832607373) (lf 10604306516) (lf 14832607373) (lf 14832607373)) (node (lf 11584834533905444192282) (lf 837764094328520748) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526963769369) (lf 8486529217773582450784) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056419) (lf 7969930265536739541004) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1187975) (lf 3277077) (lf 990910675344359446) (lf 1187975)) (node (lf 96218610196643) (lf 17046683653) (lf 96218610196643) (lf 96218610196643)) (node (lf 1026932878448541828) (lf 8412553066105004310580) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15101304993) (lf 1022435872735952918) (lf 15101304993) (lf 15101304993))) (node (node (lf 5436088337) (lf 3547567) (lf 990895283120865316) (lf 5436088337)) (node (lf 130304812916909) (lf 1080989263955099748) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793800333) (lf 14362280022) (lf 121509793800333) (lf 121509793800333)) (node (lf 108807751456828358694338600) (lf 1022413883576811558) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12416393367) (lf 3391851) (lf 990906279982137406) (lf 12416393367)) (node (lf 12148170915) (lf 139648580960340) (lf 12148170915) (lf 12148170915)) (node (lf 981902380672499858) (lf 9372026965513663807564) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194343) (lf 1044959921273897028) (lf 16175194343) (lf 16175194343))) (node (node (lf 105014032031887) (lf 837764097616855084) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548475) (lf 8412679162496524402732) (lf 1548475) (lf 1548475)) (node (lf 1558297154224275482) (lf 1022399588180606988) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 17114783975) (lf 7305649321597894688782) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1138821) (lf 69826975096895) (lf 999920073085534222) (lf 1138821)) (node (lf 10805829777) (lf 981880385338818606) (lf 10805829777) (lf 10805829777)) (node (lf 140200551768223) (lf 11677630510) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825498701915) (lf 1044959917515800588) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 2885902347) (lf 3178789) (lf 990882088712699936) (lf 2885902347)) (node (lf 12416524455) (lf 1144026463994478599) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 9371927873127721943092) (lf 7047028807) (lf 7047028807)) (node (lf 13134568224772871192612) (lf 124809334964250) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 10134659219) (lf 3342673) (lf 999920074696146982) (lf 10134659219)) (node (lf 91277957943850287122169870) (lf 1080958479173025836) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14966939791) (lf 16107110512) (lf 14966939791) (lf 14966939791)) (node (lf 909387) (lf 124809335144496) (lf 909387) (lf 909387))) (node (node (lf 12550627475) (lf 3187075) (lf 999920077514719312) (lf 12550627475)) (node (lf 134702859493557) (lf 1080990365010231398) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748167) (lf 126451891093588) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507191877809) (lf 124809469722718) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 303109) (lf 3227907) (lf 8191201126827155750932) (lf 303109)) (node (lf 12013838499) (lf 12482723847) (lf 12013838499) (lf 12013838499)) (node (lf 1515681) (lf 1035923578652622894) (lf 1515681) (lf 1515681)) (node (lf 17114587351) (lf 1022399588717477908) (lf 17114587351) (lf 17114587351))) (node (node (lf 81000834017446539126980612) (lf 3457327) (lf 990895282852429856) (lf 81000834017446539126980612)) (node (lf 11611234467) (lf 139646433132549) (lf 11611234467) (lf 11611234467)) (node (lf 15638143177) (lf 123157785346106) (lf 15638143177) (lf 15638143177)) (node (lf 65427989127207) (lf 1022424878290599968) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 12147925139) (lf 3440987) (lf 999920075367235632) (lf 12147925139)) (node (lf 8781505959783715651726) (lf 13691502668) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396716473473078722576) (lf 963872582892437562) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1859755) (lf 1022424880169648188) (lf 1859755) (lf 1859755))) (node (node (lf 12684845197) (lf 1089543) (lf 12684845197) (lf 12684845197)) (node (lf 12416622761) (lf 102266124582956) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 1080981566367072342) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 811059) (lf 7674638245168773726220) (lf 811059) (lf 811059)))) (node (node (node (lf 139271) (lf 3260685) (lf 990893083158052886) (lf 139271)) (node (lf 125906229502117) (lf 15033475168) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042054213) (lf 117659824472116) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212065) (lf 1044959918052671508) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 10671480971) (lf 3326265) (lf 1044956070567280672) (lf 10671480971)) (node (lf 90673421238059478307651620) (lf 1035947770123173978) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921869) (lf 14630469716) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642343) (lf 1022413883442593828) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1677910037) (lf 3506533) (lf 8191210156016643063868) (lf 1677910037)) (node (lf 11879702697) (lf 963882481047224396) (lf 11879702697) (lf 11879702697)) (node (lf 5839167571) (lf 8486466156383682871372) (lf 5839167571) (lf 5839167571)) (node (lf 16175177933) (lf 1022424880303865918) (lf 16175177933) (lf 16175177933))) (node (node (lf 990895282853200012) (lf 126454441230343) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9224227824150620029082) (lf 9371783753541599313964) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709622509769) (lf 9371981940512506298464) (lf 123709622509769) (lf 123709622509769)) (node (lf 1859763) (lf 999920072951316492) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1187973) (lf 3211543) (lf 6936696432321592819738) (lf 1187973)) (node (lf 1035920284480454790) (lf 918836587491065914) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12027736542807803314182) (lf 8486421107193269551156) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15101206689) (lf 1044959918186889238) (lf 15101206689) (lf 15101206689))) (node (node (lf 11879456911) (lf 3227973) (lf 990910676283883556) (lf 11879456911)) (node (lf 6936768500368374268044) (lf 1144039658738401380) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 126458467762266) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108608659625) (lf 1022420480646676518) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14563877013) (lf 3408241) (lf 8191327250706466537534) (lf 14563877013)) (node (lf 1482805) (lf 1035945572643422294) (lf 1482805) (lf 1482805)) (node (lf 1531272257522515988) (lf 1035945568885194836) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17114718439) (lf 124809335324742) (lf 17114718439) (lf 17114718439))) (node (node (lf 122606218043535) (lf 1026915279751708679) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548469) (lf 8412697176895033917484) (lf 1548469) (lf 1548469)) (node (lf 122610379350171) (lf 1022407284762116108) (lf 122610379350171) (lf 122610379350171)) (node (lf 66528440295513) (lf 7969786151448175050766) (lf 66528440295513) (lf 66528440295513)))))) (node (node (node (node (node (lf 90119) (lf 1693419988264353848) (lf 7010609502809062080526) (lf 90119)) (node (lf 8191210140627843104918) (lf 1144008871808172037) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 174826577149998) (lf 8855464070661142249516) (lf 174826577149998) (lf 174826577149998)) (node (lf 9224371956933029675162) (lf 1022420478901846028) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 1384593) (lf 3162395) (lf 7969840201240773361690) (lf 1384593)) (node (lf 3288670247) (lf 1144016568860000314) (lf 3288670247) (lf 3288670247)) (node (lf 14430052551) (lf 1035926877187506228) (lf 14430052551) (lf 14430052551)) (node (lf 811075) (lf 1130494776270176282) (lf 811075) (lf 811075))) (node (node (lf 11879587985) (lf 3227975) (lf 8560081975002093977638) (lf 11879587985)) (node (lf 8707709976289488437388) (lf 1144040757645852679) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027415751) (lf 126458870415456) (lf 14027415751) (lf 14027415751)) (node (lf 1080992019110461640) (lf 1130522264866586662) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1269787) (lf 3391859) (lf 990910678431367236) (lf 1269787)) (node (lf 33538930286629) (lf 1026940572411920474) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775721031) (lf 119854821228628) (lf 52232775721031) (lf 52232775721031)) (node (lf 1958063) (lf 124809335406672) (lf 1958063) (lf 1958063)))) (node (node (node (lf 1335431) (lf 1720444884026638398) (lf 6051252713483388846100) (lf 1335431)) (node (lf 1319065) (lf 12080021509) (lf 1319065) (lf 1319065)) (node (lf 12819308705) (lf 126455514972206) (lf 12819308705) (lf 12819308705)) (node (lf 123710025195679) (lf 1022413881966198798) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 13624254603) (lf 3326245) (lf 7674638256163890004000) (lf 13624254603)) (node (lf 12416589993) (lf 123154228576340) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 9371972909123995729972) (lf 7047094345) (lf 7047094345)) (node (lf 130307497435301) (lf 1130493677161185312) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 12013756563) (lf 3490133) (lf 8560118009296671146032) (lf 12013756563)) (node (lf 131403519221927) (lf 963865988372807726) (lf 131403519221927) (lf 131403519221927)) (node (lf 999913480043151502) (lf 8412634134196832010298) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13355938164704931299370) (lf 1022424879901212728) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 102815008776339) (lf 3441021) (lf 1044957174105440350) (lf 102815008776339)) (node (lf 9002857885867424759972) (lf 95669054717996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 8412697199984778100822) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175177905) (lf 6493893502061884063756) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 1613957) (lf 3514795) (lf 990876590483390486) (lf 1613957)) (node (lf 55528357437477) (lf 688133) (lf 55528357437477) (lf 55528357437477)) (node (lf 97322144410151951708749891) (lf 8855401021365870575662) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1843297) (lf 1022413882368851988) (lf 1843297) (lf 1843297))) (node (node (lf 11611021453) (lf 3309873) (lf 990896382364074016) (lf 11611021453)) (node (lf 11745452171) (lf 1008923973335646294) (lf 11745452171) (lf 11745452171)) (node (lf 6107521035) (lf 139650460008506) (lf 6107521035) (lf 6107521035)) (node (lf 108203214782563297027211302) (lf 972865487086747680) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10256777027746147745798) (lf 3318163) (lf 990895284463042616) (lf 10256777027746147745798)) (node (lf 62125695688745) (lf 15302115428) (lf 62125695688745) (lf 62125695688745)) (node (lf 16174948553) (lf 9371927876426256826426) (lf 16174948553) (lf 16174948553)) (node (lf 1941613) (lf 1130517868296405052) (lf 1941613) (lf 1941613))) (node (node (lf 14832378005) (lf 95668115922990) (lf 14832378005) (lf 14832378005)) (node (lf 34638710399003) (lf 123156845821996) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426882133) (lf 8855464095949909688410) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007267) (lf 8191183108030599725068) (lf 2007267) (lf 2007267)))) (node (node (node (lf 204817) (lf 3244303) (lf 8191201127926667378710) (lf 204817)) (node (lf 8412526040113757855876) (lf 15301927012) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926681115943860034904068) (lf 131953475846196) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123710025113761) (lf 1022418280549646358) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 2214731791) (lf 3506491) (lf 8560081973902582349860) (lf 2214731791)) (node (lf 103915728511147) (lf 123154228772960) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082885) (lf 983124) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454227529) (lf 1022424878559035428) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3825410069) (lf 3178857) (lf 8560226102284798001212) (lf 3825410069)) (node (lf 16174686377) (lf 112160790216780) (lf 16174686377) (lf 16174686377)) (node (lf 6107586627) (lf 8486529206778466173004) (lf 6107586627) (lf 6107586627)) (node (lf 1957999) (lf 1130525565012131902) (lf 1957999) (lf 1957999))) (node (node (lf 88521357582479) (lf 139648580960263) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504365) (lf 963864884029325356) (lf 33539064504365) (lf 33539064504365)) (node (lf 119311374549144) (lf 9371981942711529554020) (lf 119311374549144) (lf 119311374549144)) (node (lf 2023543) (lf 990876589946519566) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 155659) (lf 2056379) (lf 990896381156114446) (lf 155659)) (node (lf 158331889188880) (lf 11677319175) (lf 158331889188880) (lf 158331889188880)) (node (lf 17114325179) (lf 9372026947921477763116) (lf 17114325179) (lf 17114325179)) (node (lf 123709890977997) (lf 1022431474018287628) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 1646761) (lf 3211553) (lf 990910675612794906) (lf 1646761)) (node (lf 3825541157) (lf 1026932871938015239) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 8265105214304626065460) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859779) (lf 1022420479841370138) (lf 1859779) (lf 1859779))) (node (node (lf 1204243) (lf 3440973) (lf 990895283255083046) (lf 1204243)) (node (lf 26941189316623) (lf 1144046255808168048) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040730823) (lf 126459138850916) (lf 16040730823) (lf 16040730823)) (node (lf 1080992019110232232) (lf 1022418282294476848) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1270064574753816586) (lf 3539315) (lf 7969930297422576746566) (lf 1270064574753816586)) (node (lf 11363464596172608782372) (lf 1144034162723766362) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 52232641470535) (lf 1080987063388209236) (lf 52232641470535) (lf 52232641470535)) (node (lf 13577312605488510992464) (lf 1044959922079203408) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1335443) (lf 9408965512754617893054) (lf 7674584206371291693076) (lf 1335443)) (node (lf 2617548835) (lf 1008905279020367879) (lf 2617548835) (lf 2617548835)) (node (lf 12685090993) (lf 9371783754641110941742) (lf 12685090993) (lf 12685090993)) (node (lf 15101321375) (lf 1022424877082640398) (lf 15101321375) (lf 15101321375))) (node (node (lf 11476885643) (lf 3260711) (lf 6936804522011184791584) (lf 11476885643)) (node (lf 1400875) (lf 126450682986501) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 1080962874669400116) (lf 14564270279) (lf 14564270279)) (node (lf 8707908163813707907236) (lf 1130500274231050272) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 46732801122323) (lf 3211609) (lf 990896383437815856) (lf 46732801122323)) (node (lf 96218744414351) (lf 837768497341087796) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978770662473870) (lf 1080966172667183162) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1941707) (lf 1022435875017654328) (lf 1941707) (lf 1941707))) (node (node (lf 120409073868939) (lf 3359103) (lf 120409073868939) (lf 120409073868939)) (node (lf 9002857885867424645268) (lf 810742496564248620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 8486529212276024311894) (lf 118211661586583) (lf 118211661586583)) (node (lf 132506789224625) (lf 8191029985643268849676) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 319495) (lf 3227913) (lf 990879889018322966) (lf 319495)) (node (lf 88255274378863047984037892) (lf 14362386518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 9371927869829187059758) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 1022424877485293588) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1171471) (lf 3473717) (lf 8560172043696106668064) (lf 1171471)) (node (lf 1417261) (lf 1035945571099918422) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 123158993305676) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266394310) (lf 124809335013408) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 118208171532435) (lf 3473761) (lf 990910677626060856) (lf 118208171532435)) (node (lf 11215841098488869093392) (lf 17046945918) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085556937) (lf 1144016568390189114) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584194605) (lf 120958896332860) (lf 7584194605) (lf 7584194605))) (node (node (lf 12684796045) (lf 1294471) (lf 12684796045) (lf 12684796045)) (node (lf 11584834534455804051482) (lf 11543707692) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526426865737) (lf 1035947769116541018) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023651) (lf 7674701295563557027852) (lf 2023651) (lf 2023651)))) (node (node (node (lf 598041) (lf 3178773) (lf 8191246163922941165590) (lf 598041)) (node (lf 88859811084653856798556166) (lf 16107044871) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 918844288368394372) (lf 7896044232040197341236) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890961569) (lf 1022425977131155478) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 3288473613) (lf 3162431) (lf 8560118002699601379364) (lf 3288473613)) (node (lf 97318390243469) (lf 1035953267681312868) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 125358687682646) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528037642313) (lf 124809335046180) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5973155865) (lf 3309929) (lf 8560289152679581302844) (lf 5973155865)) (node (lf 3959857203) (lf 123155906297940) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 1035940072535146572) (lf 14430134419) (lf 14430134419)) (node (lf 8523735143) (lf 1022435875822960708) (lf 8523735143) (lf 8523735143))) (node (node (lf 87421577519247) (lf 11543085061) (lf 87421577519247) (lf 87421577519247)) (node (lf 1423171021246464044) (lf 94566053740588) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 52232909905947) (lf 138001326563388) (lf 52232909905947) (lf 52232909905947)) (node (lf 8523800679) (lf 990879888481452046) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 548883) (lf 25502253116) (lf 8560181040999756775438) (lf 548883)) (node (lf 1297089471455625232) (lf 963865983540641797) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 105015911243935) (lf 9371756733043346669614) (lf 105015911243935) (lf 105015911243935)) (node (lf 123160135155916) (lf 124809334849548) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 1812045835) (lf 3326241) (lf 6125057710773940551712) (lf 1812045835)) (node (lf 7046897705) (lf 112159246712908) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 9371909858729212428340) (lf 4899528773) (lf 4899528773)) (node (lf 57731139018789) (lf 1022431474957811738) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5570207763) (lf 3211601) (lf 990906278371524646) (lf 5570207763)) (node (lf 61027123585063) (lf 837764099294576684) (lf 61027123585063) (lf 61027123585063)) (node (lf 16040730767) (lf 131956831289446) (lf 16040730767) (lf 16040730767)) (node (lf 893003) (lf 1022425978875985968) (lf 893003) (lf 893003))) (node (node (lf 10671579275) (lf 3424633) (lf 999920076843630662) (lf 10671579275)) (node (lf 101716973740181) (lf 1080989265498603620) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 125352379449428) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312604388730732592) (lf 1022439175700070488) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 1089541) (lf 17047617760) (lf 7674692292762348781588) (lf 1089541)) (node (lf 87650737709102135901454371) (lf 1144013269854748679) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1548449) (lf 963865983540953134) (lf 1548449) (lf 1548449)) (node (lf 17114587355) (lf 124809334865934) (lf 17114587355) (lf 17114587355))) (node (node (lf 42334217707533) (lf 3457325) (lf 7010609512704666730528) (lf 42334217707533)) (node (lf 3959775267) (lf 131948912214023) (lf 3959775267) (lf 3959775267)) (node (lf 15638012101) (lf 12482936890) (lf 15638012101) (lf 15638012101)) (node (lf 65428391796839) (lf 1022420480244023328) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 83418980840614172431630340) (lf 3342681) (lf 8560226095687728234544) (lf 83418980840614172431630340)) (node (lf 7010555477762724118670) (lf 1080962877219536948) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418129) (lf 8265105217603160948794) (lf 62127843418129) (lf 62127843418129)) (node (lf 1958091) (lf 1044959920468590648) (lf 1958091) (lf 1958091))) (node (node (lf 14832378011) (lf 3473791) (lf 14832378011) (lf 14832378011)) (node (lf 1405154423310975000) (lf 8486313016404165951532) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9076798002144061571270) (lf 8855473100950141190230) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974931) (lf 8191075021639542636556) (lf 974931) (lf 974931)))) (node (node (node (lf 1368199) (lf 3178765) (lf 8191147084731138834454) (lf 1368199)) (node (lf 125906229436579) (lf 14630821978) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042021443) (lf 102266661453876) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401054597152) (lf 1022435872601735188) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 10671497359) (lf 3227961) (lf 990910676015448096) (lf 10671497359)) (node (lf 33538393350157) (lf 1144031962157006934) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504387) (lf 13691191372) (lf 14698504387) (lf 14698504387)) (node (lf 1908841) (lf 1044959918857977888) (lf 1908841) (lf 1908841))) (node (node (lf 963857191877664902) (lf 3391845) (lf 7231979464182001549372) (lf 963857191877664902)) (node (lf 97318524526761) (lf 1035930179480633402) (lf 97318524526761) (lf 97318524526761)) (node (lf 132505178579089) (lf 1035940071327039564) (lf 132505178579089) (lf 132505178579089)) (node (lf 893005) (lf 1130525564877914172) (lf 893005) (lf 893005))) (node (node (lf 846764701211852940) (lf 117658348478550) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105015911276715) (lf 8043618180232095678508) (lf 105015911276715) (lf 105015911276715)) (node (lf 103971162662587912732344344) (lf 8855464099248444571744) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056403) (lf 990906276626694156) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1253511) (lf 3293461) (lf 999920073622405142) (lf 1253511)) (node (lf 127005338427555) (lf 17046741118) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026932878649892996) (lf 9371783757939645825076) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15101272273) (lf 124809334931478) (lf 15101272273) (lf 15101272273))) (node (node (lf 5436219409) (lf 3359043) (lf 8191201135623248773156) (lf 5436219409)) (node (lf 130304007577741) (lf 125353252028516) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 139652339056726) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807751488355205353373736) (lf 1022418281623388198) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14563877015) (lf 3457387) (lf 8191291221909447508030) (lf 14563877015)) (node (lf 12148170899) (lf 981902377114878038) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369477) (lf 981902372551442516) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114734831) (lf 1022431477910601798) (lf 17114734831) (lf 17114734831))) (node (node (lf 122606218076303) (lf 837764092583575559) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685107381) (lf 8855401020266358947884) (lf 12685107381) (lf 12685107381)) (node (lf 1558297154224209946) (lf 1022401787203895308) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 17114783959) (lf 990882087504740366) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 1204357) (lf 69826438225983) (lf 1044956069359321102) (lf 1204357)) (node (lf 1319071) (lf 1080959577141149742) (lf 1319071) (lf 1319071)) (node (lf 1144019321196232862) (lf 117659421818926) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825498701911) (lf 1022398488803180558) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 5033385995) (lf 3195173) (lf 7969741125347505913888) (lf 5033385995)) (node (lf 15637749927) (lf 1144026464598868044) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 9371954894725486215220) (lf 5436416069) (lf 5436416069)) (node (lf 130307766132933) (lf 1022439171539320858) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10403094675) (lf 3375445) (lf 1044956070969933862) (lf 10403094675)) (node (lf 91277957943849737030778894) (lf 1144008873956327468) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14966907023) (lf 139654083887216) (lf 14966907023) (lf 14966907023)) (node (lf 909355) (lf 1022439173015715888) (lf 909355) (lf 909355))) (node (node (lf 14698111123) (lf 3219847) (lf 1044956073788506192) (lf 14698111123)) (node (lf 101716973625493) (lf 126454441377894) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 1144040757645852756) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175177961) (lf 138003609256030) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 565253) (lf 3260675) (lf 8191210134026410508308) (lf 565253)) (node (lf 11476983971) (lf 13690830853) (lf 11476983971) (lf 11476983971)) (node (lf 1450145) (lf 1080959575597416494) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 1022405086275698708) (lf 14967038111) (lf 14967038111))) (node (node (lf 9887797121270128132100) (lf 3178801) (lf 8191201133424225517600) (lf 9887797121270128132100)) (node (lf 12550774955) (lf 139646903238740) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443769540) (lf 125356808634426) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 57731273252903) (lf 1130511269347491872) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12147957909) (lf 3473755) (lf 1044956071641022512) (lf 12147957909)) (node (lf 8781505959783715618958) (lf 1294420) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553901350691461164236816) (lf 9371909862027747311674) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056395) (lf 891816086956720188) (lf 2056395) (lf 2056395))) (node (node (lf 14832328845) (lf 112159246352389) (lf 14832328845) (lf 14832328845)) (node (lf 12416622745) (lf 112161729380396) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 9372026971011221946454) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 679987) (lf 990888684440387596) (lf 679987) (lf 679987)))) (node (node (node (lf 204807) (lf 3293453) (lf 8191183113528157863958) (lf 204807)) (node (lf 6641602578041397330052) (lf 15033491552) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042086981) (lf 119858847760436) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 1022401787874983958) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11745353871) (lf 3359035) (lf 7969741127546529169444) (lf 11745353871)) (node (lf 90673421238059478307651596) (lf 1080983766396960858) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 15033172052) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454243881) (lf 1022418281489170468) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 2214797335) (lf 3359079) (lf 7674728343549600366652) (lf 2214797335)) (node (lf 16174686383) (lf 981896879556739148) (lf 16174686383) (lf 16174686383)) (node (lf 6107603027) (lf 963882478497087564) (lf 6107603027) (lf 6107603027)) (node (lf 16175177901) (lf 1022431477373730878) (lf 16175177901) (lf 16175177901))) (node (node (lf 990895282450497676) (lf 126454441500774) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 9224227824150619963546) (lf 7896125292435443646508) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709622509721) (lf 9372026976508780085344) (lf 123709622509721) (lf 123709622509721)) (node (lf 1728691) (lf 5903633721598635327502) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1253509) (lf 3227927) (lf 990879889286758426) (lf 1253509)) (node (lf 1035923583082487942) (lf 981886982408585274) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217821732469624815622) (lf 9371864822732938641460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8302034753247350751392) (lf 1022405086678351898) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 14026940559) (lf 3293509) (lf 8191327236412815376420) (lf 14026940559)) (node (lf 8707709976289488486564) (lf 1080990363332509798) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 131956025983066) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789404873) (lf 1022424878693253158) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12416458905) (lf 3441009) (lf 8560262132181328658494) (lf 12416458905)) (node (lf 33538930286643) (lf 1080981568917209174) (lf 33538930286643) (lf 33538930286643)) (node (lf 1531270608053633044) (lf 1080981565829988436) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1958119) (lf 1022439174492110918) (lf 1958119) (lf 1958119))) (node (node (lf 122608365592727) (lf 1035922479140667399) (lf 122608365592727) (lf 122608365592727)) (node (lf 1548461) (lf 8855419034664868462636) (lf 1548461) (lf 1548461)) (node (lf 121510733373595) (lf 1022408384273760268) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528440295481) (lf 990888684574605326) (lf 66528440295481) (lf 66528440295481)))))))
set_option maxRecDepth 524288 in
private def p37808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xafc180530b919e22de4c188b6a37b0ad48de530984d20d0c18c522b8ac618842fa49af902648ac4d748df8c422082424c84911bd16762ce87e0a60f010c022837307ee0eb2982c041008a0d6c15d8300a6070ff41d248e391c61f0245dc9b111754c061258ee2a5ff0a1478652e5a5ca01ca97ec07325ca030297dc7750da1256e4c1895a90c7012c4ce886301a14be63b786c0a5ef225c29e52f5923625e4449484f9322213c0394897923a08444798896a5e714f4962d2c500e54bc640992ef92b226644d352ed82ea0242975c92d10f7267443d4987934a261c3e0485190a201ca969c21124074b4c43f4871933e21c242cc85924060d525ecc3e917b14ba65dd83e917b94b9e03980b925cb4b3442652e391220862970c111028d4b7e0bb8150a5bb235c46152db841e48869108858931326644c487c09263264449852d9911a4b5e4ce8862a5ab084449892d393222242968c7ef0ede14ac294861908f220a492886c0a59f245c966c99f10b14b2e0c0810701214b2602980590a5127ae1f583e913d54b1e08480909b4f18746d3485190a204d44bc88748d9301cc3648932a58b213c4c88918914326444504afd95f62bf404852c381fe0242960c18301214afe1b4836701210f4615983eb07a14af61ad92bb8ef60cf295cd27b23614ade94e860b0e8a15cc2b882c1256b0af401a51d78332475a959c37b06f24952494c99912514ac6085809091d323d44744965930625924d7c9af11be4abe41192ad8f720f32955c94b0ca54aa68ef89a0a54f158c30d85f2a54b0fd40d29286a54706948ec52a187ea4a1a94fc7ef0ede208294ec73b0fb6182a4a8c4d30e8924ee49d8950a5371e1c3a252998a8614a294bc4c909f546ae25b8090a353203c8d483e123560de41bd9258910f2674443529591264a4e3648072a353203c3a182c9059646a2948c89111af264446b48db928e236a2cbc5630b2d4a3e366870c92ef1dac410472792ee1c9a946c75f09a649b292bc77b0671268e40787df06f20dec92b860c908b21144d1528b8eae48da424c849251326844095287901e0b1420583dea50b0b143a2528381be14aa940c93b1272254293fc5410cfd48d63b29234a4fb0afc1fc923581960c0a49cd2351271493e4d8893892a317dc2fa871d249d24ee4d789b3109221144d0893b24f9211e4238950a44f01cc91383baa4fb17dc93dc717102149e60908158a4ef17142cb527587620d0c22052738eb2179693188208bc3178404685e4a4e3203c20d882ea4df1d6440b524b901e06ac92545bf8eae49a22dcc5bf0fa216e2936c7790e8949ae26a84d1006949a6408923b24cf1fbc3b788228d8f1a1436352658d1a1dfc24887f90da9498e91d8816a4c30a7c14c86aca4bf1a34348827a92e721244b98726a4bb1c9c4d089b112e525064238940a4b7269449d525989b2495e26b8034a4ab133c2658034a3bb477449d52538db21b0a928c9631369493e3db8820a49b1a3c3488034a49715ac31a860ca49326a4488c9831221491e3c89245934626944be5243a35e25ea909c765242549063b58822a47f1d843a2523d8d161d8c909523ba45626ba91cc823246f26bc91ac8492467268440849639332258a4bac9750e4d48c61b282fea45f032c182522d927248ae4d889a0917b260c45e5229823a05021dcc3b900e6489e46c86c992f22142193c0570d920c9c13d43af808a0a6411c8262874b0e943e583aea44b059408981330426488e4389221933e223a0c9c56b0c0d06460c9800f0321487e076820ea43b0dcc1ed521b8fa61f7c2db5219808605ec04850d38d9a12c490050cf84720982865c29b05320bfa1ecc3d921a6125c86743d9893a128c865432d865a0f6490bc23f0599146628c92150926143422484faa42b12ac25684faa427203c15f8744a423060c25e920ca41f1dfc2648744a12f0a1c1469096a403015c900520d80ae0a74048520b85260eda904c6030e89481e15d8765240b13343a25203933e2302900c27d0066124a8ffc059096202428fec1c303920eb28fdc4bb0f561c3a44fc99f113d47d602b91f4a3ef0a648fb51f980220004126875504a147de02b823904f947d613e8021012147ce02b829b04fd47c60098007000201cc23d884b1207267448151ef8a9e02428f6c8df11ce212442389a1128217dc38b8818a3d712ec04851e9a3d220644d0884911be26141e687230f8147a638a87190f820f34471c9891332238a8f3c1ab23cb10348ec51e38aba17142ca51e18f0e14ba8efc9b111bd47268e48650a3bb21144d947098e1218328edc48b0069455e8ab8fc909be45628ecc80f23af0afc1f983dea3ab037c19e51bb8d061d548dd51d1901a184c8e851d38b8a19428e8c19b0c72134c30446ab8d161aaa8e7c0df0411473641091cb8e3a17ca8e4d1af1291471e2358034a38b20342b5863109a618128dcc80d0ad618c4269860c91c31d641f68812879f0f3c42489a12372238442289b32387209c3898812a38326cc8dfc9a511c10f3e46f89af079e1ee441251bd86de0f328ddc24b0d3946e61e88719102546de25b870ea36b24e449d8849108a26844d991b390221c4c410491590c6267448a4975934a25d28d8c55f0be546be4d889aea35b1d6440851ab8c161f7c1f051a98c161c262b8857300691c1e383808f0e11) (ReplayFast.packedGroup 6 0x4f4e1b983a8a7a3134c302536f87f24dba9e7c42b105d4f360b98150a797104c41753c990e2212a9e3c25d0ec61aca9e2c0850bd54f0e9a0922d131d4f06266939ea77f06949dc53bd85660dbc1e953bb857e0f6a9dcc4cd0c26182a9dbc3730fc10e064918959131215f41c08806a58b129c14b92c50a754ed63f4939ca767211440853b18ea220429d7c2bf24394eb612982fea757157c9cc5333899a4cca9d4c4910a494e9e3f885c5274b4e6c329521d87e248729d1c44d08dd4e862059366a73f1d940658500a73b46d42f987170e3a204491d8820a7334d5c8da85f313664e629cdc94b129221148d791b2a39b46bc8e653998e3a20829cbc95b0d314e5636b84790d9d4e4e4a085f4a7231b5c2e18802a71f1e04367538d834a0fd48d4538b924e26aa99dd33b13554e2614f8278a70f496c2f9538588c24e0e4798072a70302b4294446d8ec211b4355537f9282226a9bec45f26254dee05480e0a6f321144ca5377824205d40a85375830617aa9b9c2ab0e154dc636d8804a6df0afc1f052aba6ae4aaa9b6c84d116209b29b5c33d067e0b0c13e53698516213a9b3c2c507b54d969ad85f6a6c71ca43555361909a231c1a9535f8db626c63a989b0a6274c4c4c7535d84ba0e9a9add22d10314d6630984faa6af496c42292b8a6ab117c9a9c5c526a315742bd534f907621929a6c14710f6210a9a5c541099214929a4c4c3254d4d1e34c93458af64d0e493895ca6831d5c408533f89a64c8a99cc75712724ce299ec5cb0ca14cee4238650a673158c99bc4c30be54cd623c86c0a667183c30253238c2218121b1c2a90e150d861b1836101214c4e2bd892312794c360908150a5fb172c40152f9898617da970c84d118e0d5295bc5b90b6e15bc0a8522f8ad618124d8c45f0d3126962e48802933f1a2c35586af0f8a1f8c150874505ca097a4cec2a90e1d149e39b85269333112424949979072210a4c8c5c71005263e26191b0931b00e497e498b901a4ada056c05301591c264068708930b1d2c91b451980b214624c1c6852645260602692e092f31a1497c49718ebe4c4a4b6c75f261925ae3b2922e8d8b1a1436246998d061a62099c03b02651b0634286c0849f00f41274251807a0942126c03d0499118e01f846288c300fc2304465807e119205ec039017902fe01c80be817300e405c40bb807202ea060c0390181051e0268146829301340a44145809a051209bc03b026d034e02580d281a3012c06840d580960352137c04f04dd09c6027827084db013c1364139807604e2233c03f08cd09ce0278272826b00ec09a447d80a211f223fc05108fd11ee028847a89070144241448180a21202361c6850d8524864d2892092af26944ab485593622152223c9b1088d214e4d8885292bf26c44af483f92f220fa457c979115d228e4bc88a290bb25e442e495392f225b2462c979118921a64bc8868923725e448d490992f2242241ec9911079241e4c8896a91fb264447e48ad932222b243fc99110fd21ce4c8887291eb264448348d191ea234245cc8f5117124ae4a9892a924f254c493491392a6244a393c9830e4d08de4c1823692df260c4c049599332265a466c9991199248e4cc8922920326644ac48f391e624024a3c8f312e124de4798936923b23cc48e490d91e624324a1c94712dd23c64a388f091db251c47648c7928e231a458c947116122964a388a49077267c41d48fb933e23ea475c99f11d520e64ce883891ef26744a148ef933a23ba454c99d11511f064c787c0913726343e0489993161f0242ac9850f81111e47b8446846f226c11b4853913208da039c85500e521364298072909721340394843909601ca00dc843003520fe41f801a9083210400d483d907a006a41dc83b00354cc622f875309ca02d418282430d39494e3b4868524a51a6e341869a8d3b1a0c34e531b8d1e4c6a96fc05525bd4bee34692faa633150c98c527d8eca49f28ebc80f23ad4af615d92bc864f0a6c19352618d164982914c043245149e602a9278832720340c9521d901e4872867c299219d0cb6057832ca1a70a7c86951fb855647ea13cc05704f109ee02b827a84fb015c13e428180ae0a02249c059092520be405882e84ff015c13f4261808a0982304c80d0c11181e406860687c7203c1f1460d901a1832302c80d0c09182e406860a88a31a3c22846d58d1a1b520a9c05502a5055602a815482b301540ac415780aa055a070c05301c1033602080cc8283010c0a0415180aa0542356c68b0d591ac634586b08da71a3436946d18d1a1b42367c68d0d9d097e022825e84cf01141334263808a098a132c04504c911c6023847088df011c2374475808e11d2239c04708e511de023847687b7203c1ed43dd901e0f721efc80f07bd0f8640783e08d5f1a2c35746b38d161aca013c045004d4c163af9304a53b203494e525f80ae497a41cc839003502b607080ab015a1d12997c073026621c4426532d89261a3c22787e0a6571f840959326a65315b42b78034a64f1cf439d80b324994c960f081db01460332991c76f0d854c863aa824b05b94c7e02c85b8a63b135406e80b2a63712bc25a8450a6331de4264852a804f01e40138262a62f101453b5315856a4c462029310a6270d9418353118ee626ba1dcc16707714a263a89288a61f1d44409530d86ca)) (q (ReplayFast.packedGroup 6 0x552914c171245155fe11c825ea8eb158ca3a557d86f20b241ed53898daa4e24367557b8d660a9435555798ec211ac35955778eca0c12896cfcd21ee0b5489655758eba154423484feaae71ec422051a9834a184c8d4479d8f521e743a25571aade0f824d1c7df134555be3a182c905961c22a95c45f2a5555b6264854327515446a888992aad71334302488b90d2222aab4c5cb2555559e4c98806aacb1fc4ab1c5632739558691685f8a4e31e0c3219270a66b4cd4292555f8fda1724aaec8112ab74de44015559892250acaa485c10daa4b7c14f802f04f1555e319882eaaab11e42988524aaa705d40ab555192be2682aa7c9a912de1e3aaa6c08502a1268e30684d91345552e2b585b6aa9312443fc85b6aa8f1b743c748df8fe2237aaa2c8451025550e42792e2aa831d8c181553f8a621b5c3c7524ba49606ac3a183e2aa7b1b94401553b83560f72907c68d241d54e64da953792b2200a1a8c0b906a24b34460553590461c7c1e655338ff21b3aa98c8010af554be4ad893eaa5b54a4272552b8d321384a94c91312b9549e1528266aa4b12dc23b5523a45a17d24a6c94d0ca1548615983ccaa3f1b5c1a18790aa3b150494b551b8fa60e9aa89d513136d546612e876305fd255e4ab897ca8f751ec4da53978dca1a624cdd3971335545e1bb813d07515456183830304a60b0401a551392de1e42a88d1af1041543e1f48812aa1b490c410550b8ad64ee29fbc76327ed52dea5b846eaa13039c107550787160932a82d20f092504960aa812502461f82a81c47b10db24344365501805e079c9e64505a9e2210a27ec5050e5e13f227cc4f909d61d1244bc0f5112e14e2a7fc37905920f82a7ec133076e236c43b54fb892e111409a94d308c153e635f826ea9ef1d8c35654f581ea246429c54f382ea0a741e048b38d7e09bc240890d116553c643d8144a9df00e40788842a9db1a7c2778470a9d71cc43a18500a9d30e7c0a054e7897a1c34359870f0eb61c32a72c7e30d6514b648688848a4f149c296506f80a2013483754e38efa20ba463c84d118e0d42a60d4c11139538604585e8a9bf042c2ac54dd810a17a2a6dc4f30ab153660a2801504d9535ea698134a783184c9e054d58e521cdc2804bf997f2172c2e48be697f32fbc2e28bf8a8331d94a0c54d391e621e2a68c6d91b714abe08992aea48f1d2c92354cf893a213aa66c72f0e860bfaa65c3bd088153260b48111298f16340a354c589921402a61c6770ab15306454826ea90303e4a4054bf8d4a11ca093c1270fc152f60888134a97708f413154b98cd6178a351c6a304c552de2a085e2a96b0a6413c54b380de01ac038824d114a21dc42f94b18266003c05c54a780de01ac0088015294d52be33b85eaa95b229442f54ab914252a642d80b8a94f02e4a1d8134a94b13b423754a3822604d2a50c44908dd527e4c0887d293b21c409a549b84e222a444e5499914a21daa4bc22f04e1524604a9490a92b4b3443254438266510c0a35493812a034aa48c0d129222192444c119031e051c43f8888a9234b3405d52af812e02e40c7888710ad2396a47872711ca26dc957548f8f6a1ef4a46c82323820f32a2ac4d30c7218328edd32928aa16dc0a791daa9170a841315247a48e2042a44c2a304c1521e0af94670232219c43f8146a357011c8d54017a52601cc440890d028e005c23d5485894a193c07a92f2a9071a9423b548181420332a3fc4c928fb18549cf547b92b22012a3cc621276951de30e8c44a8eb1fb42e4861b0b2945868b591610c9a42ea6e1c61f0c42370aa39c713104551c642a8992a8df4bbc34c546d9eae19247a3546b82320512a34c0e901ce429aa33c09b01a1519607a80eb1fd1518e01d803f007a40b24d7c773056a26baa30c4a51f1d517e7bc8f050d7e3e6aa2ec84d12861bdaa2dc5630aba3622a2cd0ab28af44e43279134a8ab4ca42dd54538fde499c9288978a8a3185427d431d856a0c724ccc4ab1331513e4ac89b4a89b08bc1264db585de09826d6ce5d071a3bca6d3cdb51b4e36b2a25c6ab08da26625fac7510eb22fd2a24c55d0af9511e0b98156a88b04cca21c87110f951063bf8744872323341c8543f85224a4aa1ec753282150ee42e8874a873130c2725435a52650d2a1bc7e9104950d649985d89aff50d46bf85cb1b7950d62e485c51b414b3e078853f259e02f2a19c12102a5472e3db91caa86326e44d5942f904e1c4c408542d8fd2502aa15c77f0ff212443675429897a1c42a13c24b0d3550963418988a733157c3f49398a8470fa48de54218ee6209aa0fc3f3277550763f58988a8370aec19e541985761d12a0bc0ed018150563a88759180d504e2af85f4a823117c34e540f87ee4fd22fbd1dd0bed50369358744a6bb1f8c9ae540b902248ec41254098a82501e26493a98efe4ea2a02c76128071f8c35554018e4217ca9ffc0a100694f2e3c293caa7fb172440353fb88164fba8dad1b512754fe60b88150a7ef097435653f586e60f729f9c2cb07bd4fc636b86d0a7df0b1490e53ed92b2201a9f5c0cb0eca0aec1ac8302a7d31c5440853e790aa26829f2c7bb0e4d4a5694a820ea7c7023c04585eaa4ef157493b53e18e860c0a9efc5630abe35fa9eec17702ad4f6e14e827ea7b31c6c41053d78f0620ba96ec3b725ba0d529eac0850ab1) (q (ReplayFast.packedGroup 6 0x231444956c7820a5b1ab75c4f12d2947ae15491ea816302c40578744add3042c15487af06d526763d7899cadcf0dd401a486390c60842a5ac2392969529622494a4adcb1de4264875d0e895b8e0d68034adc31d5c26184e0a58f05cc96353b7901e4edab6fc1a1033a4932b6ec3232db703f405656d98b96201c3db857aadaf49143c956d581ce4b8aa6ed2d710f603440078144867f0224a6e4337867e1ce419b56d38d0a1da44b949bb9376209ab68c74b2a1d48be31a922ea97b0574a5e56cf9266176ab66c46f2d2a112c29256cba59a5a32b64c75b0d595b1e27880ccad8b1b6c1dd56c389e211ba459c0e1061222ca094d66b0925049e0948126ad83025407280baad7f1d8435642eb85d61d12b5ec4452d11574eae980baad7712bc04856b9807203d4b3bc15f2ced5ade26d968cad6b0144aa156b3921a01cab58c4db01755abe09081d6ad5b025cb4756ab812e03c4972968e860f19bc0c085ea85fb0bf4398830688b3025403592cd10e202ec22c8134ad53051cb53c52d08fd5a96440949d921211ea2ecc5d9293a24bab51c6a50e195a86366827cad3f111423d569d896e11cab4dc4b109255a6612f959104c55a5e0c184bd0bcd568ead1820ead075a0c0995695889212ac2375693896a178ab48c887031d5a3e07884df01755a3604b80baad171fdc31e93d6ad13126423d52d382be4b4c0a3568785560242a48c0e529215a1604a80e501a15a0e438888f041d5a064478218acff164c23d567d823a07ec0a9567b854a47fa431c863111959e625c86790bd1533e02894ce803b00740118090872b0e841ca87e0a9634b34a585677809a4a52b3ac44b08e159ce0288445270959c61ca8262acdf0aac38643a382820e5c1d187e0acdb2664b35c77f0da1528e2789482814f0594a5140a5814a029c3a256698d4a11c2a5fc4b7297d599e18a80d2aaff0a64abf56659122083a428c03b10a1598e22286bf08f959860fa937a817b025426f80bcacbf142c28b8744a98712e4a61451b892e111423d846111f62412195c51b0a421d12191c32306561d12a19c1f328655976089838b0265596e16a80bcacb300cc246827a85c70a241db42db85b61c641715657809e5956426965391b60edab28c8b104e1593e019802f08e602340a0564d82be04649698144ac97048496f5649850a08bc128400592124a4c002847aac8f03ccaa156458422488c09a51eb821647aab21c03f09424a4aa52c4b32949590604d80d2ac7f163473e563d9c1e193c70a4f639ec6193c7af563b9f36192c7d1563981524932a43c0e7290d58de74d864f1d2d58b639e962cac6b3cacb19c64f1e5d582eb058edf1e4a0e34724563181ce38cab17c4952c12580ab16c3052c1e0c0ab15c78d1d8558a671f81691d91589e481847cac4b1b746c9560589be03c40604da1837e072c73f4d738712059c0994d6f82ba04440a24ca38d1a328c6d0845f1ae6329636c8d6e99471b9436d8d6d08be366a650c68b0d1a328465286dd1945580eb018f75093e3e3a97fd60525fe3bcab11c38d289958863d68706ac3f05b40b28e56ac3b1cf434686912197432c13e561b90ea04d2b0cc0f901420382b0bc04500820c12b0ad293100223641dd561381da584604b80b8ac1f1a2c348948aa9a305f42f54dbd81ee03a47194db38d161a346de94d11b655766345868d10025762657ccaf195558361c68c84ac17582c72683871c85582e1c4838b1dc5582633894daac0f3d143278f4aac0b0a441458edaac07129c2518f6cac0303b407a8e0eabff213c425885b296321c4a5855fd89ea11d2afdcdb71b661b746d855f9ab8a3602afbc7330e761492afac39f1bb557ce7c7864f1f3557c6027804b1c4956be3c695aeabdf57bc79082871e1957be14a828b1de956c625795b0abdb57ac7648ed30c923b0aaf5d5eb1f06192c7c555eb8c9e19347cb55e99cae193c72955e78306579625785eaabc722040a353738f5e4dcaaf0d5ad111d36de345868d1b5e36e43728db69b431a2c3468da12bbf365c36c8d9cabbb35646ab86db1aa9576e0a392eb0bad57666558ca5195f1b646574ca98db632a2aebd2d701a5575607680970172574e9108210ab4753c44464ddb8d161a44ad14dd79e6220047c94dd59bae37543728dda9baf1b6c36e8dd6aba3477c46555cf9e563c9c26f8e02ab9b1a5c75e55cb82be051aae4c051009a39baae3c0f325c15716345868d1afa1b6c6bd55c38f9e1f6c2de850d0b75570625e870cab7f3b3cadecf870c9e3e4aaddc7250bf156e63458691054a098a9a3c75308be4d1aadbcebd0af23b22adac61b0beb158c2fa55b38d161a3c23955b18d1a1a3c2d08492ab5f0c3c46355ada59a02e2ad5c4ed096611c2acec0432b3956a67798e5d07163cda233c07311e6119aad3c4b3020a13c42ac55a584fa0ce2a6dc10529b5568e1518262ab433ac4752838b1c7d567e7bf8f970b1a39e2acec11f01464932acdc1a3033e00d29fbc76b0fd2208a6a0c7e327ed34de310861d1a6d34d669a861f1a814a3e258928e8d931b242eb5599909a236c90555978e521cc419e5595921224caac9c3af2afe56463b186aaab1f05dc2d48154ab1b05dc2d4958b895e179a947c29f251d2be6400869715f156262248472ab0f134c29555858b5e16d43f05583853a09f2ac0c11d02e2) (ReplayFast.packedGroup 6 0x15de4018577272d5f1e02b80590da95f1613688af11015dd63b49774af871b744c856efadde0942be0c9a710295efe8eb8b4aaf7b1d5c26184e2af77037c29357b98ed21b743f586c2af6f256cbcd554b8fee552a96cd2d90421574e04b80ed2ba55ed63b086aaa88b51140a257b3822604ca911d22304215ec601d803f0afd5ebe36e87eb1009590e3b086ae8a9f19942a7964308e5585e3429616af5b134c3128608af570b1c1618034af53134c9415343a6861a72bd3c57f28725e9609680b503ad1e2e22f868309861d344ad89110e4e26c43c584e089af136426b96e7006a094c1d357a38a824a0abd0c12d0af953ae06594eb246954a6a9494388c0f066c3138606af3f00cc235957aaf3b1c941e949518f0e2542bcdc45f272d5e663c3852493231fb44c8579781ea4b4abcac0f52c995e4e046808b0e215e46478888292af255c3c74945928a188abc7c0ed132d585e3f98988a7e322f44b783190f2209a49f854d58c2a032cb0b94d4ae8b1854ba24841914a2102bc6c77d0fea1b42bc5c5c70af95e2608f8140aeef12d42375617880208a409f9776a9ab1d9439c94d52aee585c12c8346af0718b49eb54198e5e1d0c182444b8576112c3b282bb0d164f1c12e941888971a2c3b193c708965e0a2bac57503615e1e022804105f95e1606480c501c15e0e9e38d41096e11babc0c03103615dfe17e81b9074948163ae9204aefb1fe497d577b82060332bbcc25306095dde30a80cb03c15dd636e8790aee70b141ef51c7aade268c1f044f78fc6471a274c4e909ee1d12bb5c45f2ed65dbe2af976eaee31a5c3c8576f898617e2bb6c85512a95daea97869caed31324941444b88961d12bb3c44b08e95d9625a8472aec707840819324a38f1d8435591c70d595d86225846eaebf1fb42e38806aebb05f40a0448f80b2123c01a427b853a09ea9c0c7390e7a1d0c9c053358dba4cd2badc55f0bf15d6602a805304155d5e90d92df0b815d560cc83dcaea713f4280804724a915d60168574aea3157c4c3574faade268c1f1574d8c5e473a8e3c257238d55ee359957b04bd4d8e9b186ce9b031fa43f88d80a5071e1c9414417858a105c1f1538791be158c310938713654c263ba87b326124beaa8dc7c32a354eb615e93acaa3f1e0419c951f0da15d2e36b8790ae93035c2935571835655c2ba3c11d02a55d16065822103b95d0e3f48ce6ae831d4434d52598fbe0ddc92c860cae7b590cacd86070c1215cc26c8034ac8715c426b8604aa27133406587650a0547be0cc855586e64dba1a3c55523dd0c7ea8993f7068e0d244db9643117a013c025831eac874fdc4db895b272e26d44ac95130dca1fa4b9e880302de590c46c920aae7f1d7c15f82feae7b1b94b9dd47b27ed544e3b5874927ee1b94a89573985624c82b9bc77b05760d6c3af8339075e0bfab8dc9a10e3e5c6ab9ac2bb0ebe1d12a3fc54128fd522e3b2957729160c0a9b2c4c326c95cce3b687731b455cc60cd860ca89f513c9fb572f87da0ac41a288e12e5b4c8445cc8b91359498e9318822ae571d2c3f493f70dca26dc4da89b312b62564422869b100a0e1c4095729aa1e4aa4a11552186de0f9ca9056258dca589200bc04d002d476e31f91daa5a31a1496854a38972528a22cc16508b117660b485d8ace7125cb3943a382f60e8a002c05100095876395961cac8b0594b2254b7895a52daa7ec16729f952160b69484a65b0164996571788025c5ab7cc4a92df14b4e08c92d29a6f1fa42f24d359a6e34d2a84c16b2a11539e15594e6a8971d84a25548f8e36523a989c55f2625489601d9224ae0b126cb8252c780aa4b1ab2ec1672cb95c9e0759466acb703bcb2d572581d60342b31c4a32cc5531e0b194c6817b03ac05e5623850a588ab91c165026953e614594f8aa0f0a3ca8353718fd64dc2223c687088d08de344823690a71a2442946418fea1902b84c1772e115a8e15296a2adf70a94b7d54ed897653b24cec4bb13391a8e15286a2acf30604b3c5671854659c2b3ec1712cf959a625b9668ad430a7cb50544d850a5132abac4cb2ae94e5e3a49396ac5b1cacb1654e982f653a2b90c0e5292536d61508db4a8d303aca34546581ee5192a0ac74b28294fae1ff93ea93071fbc4c1498182ba26024bcc7ef12f1575e07483532bae22faac4c4ab2b115c7e25a95b2a9c71fd4a7153c78fc64f1a867c045219d5c763c380df06815b9e1bb96e6a5674954959819d07c15066a0c84e906014ad6065868b099a262c2818745033e068c23592b4843b23a44d688148437087410d8090ae37477c1e657198e0611b2b8bc7e304ba25acabc82c1057a00d41bb813d07595c5626686130c1120a68ee8828ae272594361548d8e261c64a46571183324a1a320c64129c55c3e25e85eaa5830a9c960570d8f021b4ab85c2a104bd5c262d58154ad7f11bcb5f8472ae0f129407b8842ad4712dcb5155958b0e1924b8295950bad5c162c3847aabc7023c04482ef1b6a00ac0664017802e001400195e2ae0701340b1884ea807097ca018260ae0308bc12756ff8c7e16e2b7ec7870a51520e25b9482adf71a9413156f9852e05bc42756f78ebe1ecab7ac03f11fa213c0068460ade703f49bd56f181ca025432680d1122b245429c54b38e721d0c2975221a442487aa53d4a729655bbe4528894addb)))) (q (q (ReplayFast.packedGroup 6 0x37cc21580d82ee5c3aaa3c56b0c62627c8dc43d187a232f4aa388311a121d2c40889a712b2603468386dd13225a2c67642158d0e1a24763883f042962861fe83a8a803269c4d08989249e5002aa3d8a119f234342af8405276a308c5a286190c42207cc528ced01be26a44d389a1308625bc9278d07283a0f2cbad976f0e2e130466792830a8614c4aa38d08842b224c109c21300ce0852c50d8a3314e33b43f698a0a8ab066ca2a58a98e962042c53d8a319da34342ae85c70fda10146118b45314a269c49484d30c72037c8f084790b32050c10f820ab14b61649a08bc727d6333ac0bc491302d628e5a29881833646e2c21c787285612448f094b30a4e132419e84bb06be537abebc2c32fad605e3fc86350ad617042db86cf302b0534b8753b393224ecc4ca43d187a232f2ba8c21f31010f461e89750ab7715ac31891b90336627a1e8c3d1101a61545e3954b1a1a20dc3f4875f2b76341c3468775302e20444d091af10461dccc218c22ab771fa4c52926918c20fa4a46554b906234243a588111352269c4b289592b76341c3f5954a87a30dbc63083fd0f722034c518d0d106e6294683868d0eea605c40889a1235e477c41187731846134cb9a8bc707d60f440c391b90bc260546765817901a1d1c3ab87510eb2605c66758a5a4d262943ab8cceb14b0ff452f8a5d24ce26dc4d9895b108a61645e380cb2e2e25c468282430db65d02c51c7b9314320c4684874b102226a44d3896512b2552c68395bba9c61df43fa863330c633b2aa5c6dd0ed22644360880319da11e42e186332a950f56add83d48aef1b942bb585585660facc2c92a907995d4667c8cbd30aa343441b87e9275618643108b4519da5eec4d9884524f6205440883c90e2a5d42bddd2671046341c3b9942b0922308c3d597bab0ab157c4188d090e9620444d3892312b26034683941d2f5e0dbcc2a580da9c61df43fa8619272a6032c2ac55f06e25a2c67685c7132261542be51c1a3820f52c4fc7f909225524b2585c0a49706ac31a89a3249562764c389891366269ca39589b8dba1b02c4cc7e912ed477691591dd11bd625e3b588deb05720844da982b13655fa62ae97e8b12b0dbc1c95893880a4fdaae8c36f0566092c1e995d10725461e22f9186b123246c46c588f876e236448d8538b11b262449e85f2b1171b9434187e9136e26d44ad89590aee2622c44c0df0f0e4a0c3a1833cb10f18fc1035885a3be2552c41c77b101a1d74bd55881833661fe31c91ceb0fb0d7c19b520387ea4e820a4d203029161ee30991c4b0f3086441f8892b0ef1ce4181556b8c2655aac3ac61930e71dcc69b58718eb61aaac37c9a7124615f2a39d473102161b62358450876b17441da880689b3068c26c860ca72350ac9c89548b0d71d7c1815839b0720f4ac34c73924695d561fa9754b0cf1dbc363531ba63617aa988c3eb05661d649884b798c422de2c32c4053041618e30c9394b0c30dbc15a83d2a72b1fb42e3855d125225642ca93951321617e91481d6b0bb1b74923585b8dba5ebc93a8790aa27184ca89585987d649ba10ec3e90439615ebaf83891e91615637894fcb0a70dbc9f3950eb0a348b4a09584f8eb25ca2c26c1b103ad612e14d836ab093505440858478f8e1a2c86783a6b08b06949b7584385762542bf7c9a7124626a44ad8ced2fde34142ae95308327066c0c95525aa4a11dc25987b2a8231d4ca08460989a618e430441938c6a064abf7cced2fde4d02c20c60503821832c1fc56b0c661832c1ec04500860eb2c1dc63727ad555e3fb9556b073061c8dc54118762117c4808923282226c41218801074a04b42c0574782e25d1ac1bc4910ff21dfc9c4583589224e22c19c7d3105d60c692781872edd60be37c942ab05b037c19b57c193125f02c15c98924b65002c14c7790a861ecac13c6212755609696b80d4b047037c98c58218ee6208a2b8d29d0ae2182ac0fd1af27ed54d63b5874b24c5523e06f820a8f83523c3e0898911d226d4a9a548f8e46523a10ec21d23794a163bd9284ae6b1decb9a581d896a17aac0dc75d008e0104c055819834a503ac0bc613178e297c52e92b51a0960562e3915ab0275e1498c58078802601ab8ac19b2e295eae266861327724a742b8c5710ae65eac3a258118eba150ca62580f83760e92c06c6430c7a2de21fbc37307ee1062c05c5433013132427f580786b60aec91a5805896611da93dc55f24b6211493d85f8a88b04440ae9444883b1074c01c64327ad60062479388973b1b6c5ce57ff980e1b6c60557fda832140abfdc34304860bf220cc41926cd5fe632194e2afef011c02286b28837106cbf057f5841a075abf9c6d728554df62af937caf171574bc550c190024302bf8c4cd0a015fbe4d389592ebd51f6266947caa6326c422f9530afdb082491497eba902075aa0ec68528395fa62e389912fa35f442bd57e7816a07724d6c9230d0626c422f89890ffa15ea468c8d113595f963eb87db2dc95f8e02c93292b0a04aabf0c199281d5f7e39d87e0a4b30dd492c57dd83365eb630897acaed318bcbb457db8efe1b3ab0bc55d2c2d5f66298867eafaf09dca8f57d5894e550abe9c4a7109d5f4636b97cf88a61aaabe6c4a70a715da62a09768af97059c2be57a788be5e9abd2d7a50afd5f2633f81db0b865e82457c8af1125) (ReplayFast.packedGroup 6 0x6262ca5d2431045577eb1295deb29330fc1fb8d2ea9ab0b44272547d931e54bca1e53a58b961fa49d2460f8f0614922a7c60f28fa544cb8b854ea40f53549035947895e124aca2c74b0dca5d04bfd8796b2870ffc1b29234b2830fb4990593fa6c20a4c14a880492731d5c3db8939266d50c69459431104a25043db98c2b27b0484c9dc0a903615a1e25d9686b273187cc9bc7f112ed64d63a5923712ed64ce3139332b26318749d5592f8c3a209c9ab89b2a41f1dfc3e187c50da2483cc96c29b047e0c8413c592ba85632e29d9c74b2765536643f88ad29b164a626d9694b24f12d4023805301fa4b024cdd3710db6266a09bc169022604dac92c9b108be54a2c91c55f0af54dfe264854309f54d269a4856326fd648624687faab2b126caca531b91c20fb4125931b134d4a6e162929ab23f1b5cc8ed74125de4ec2972d2e52c25646e0888850aa330aec1ad84012a3164662618726a9830a14a604469899611a2c23c7dd308d4a164079284a40f2034903579f8ec25e7a902c80d2409559630e95648c0f184430358678fde619abaac40d2ea9602e3ae980aaf5318e4bd454278eaa509ab38c23d2ce1645e8ff809100a6149a282c04f0a0922ce14588b2acaf00f4b2b590d877a6432c8ac6d70db61b3c6f55913843e1102c88c16510a1112e3bd835b0895643e2a18524b21b0a941d253d18c6e4f42c85c23f050164262469388ac4f589c44659078c324f2ac82c051009a1662c81d90327614ad6bc3880d0c264ad2c0bc77f302d640e36d98faa78b02249e2590181be4782c7fc7690f1d63f604d8888b1f74de497e4641882a1902c7cc0cb05f963de209968ab1eb20cc1b958f3882a5a2a47bc8f310f204ca311c8f70c4549fe314927eafa35f4497e54718d0651c4a9e58f183360812a21c111288563be15a83ccaf93061cbe458c18ff26302c76d2ef102163ae6c285c91aed63a62248470b1cf0d6c3d958e58ef214a2c71c5310f65638606f82028f771eec99b51cf843e104431f91ceb1bf14cc3a68792b1bb1dac3c75875843e61d2c6dd39b0ca151ce4ca8993108a46bca3958d9adda083ac6bc751281550363bc940cb1ab1874a054951901a2542aedc1632bb5210601e88412c91634e40684d312a2182c0cf924caf4b5e9427247378e6e140ac68c773056a1c9a49bc63f2a91229e49b88a6b19f0acc3a78726b19b5204bbd84d50a55506e06f841106b21e1ca0d58cb8b921942917c225245d632615d877b06b60ce2c63c47912f163163a1833a826f4f2409b58c38c3a4cdaa60c22f29820942c21c4113085630624885c0b17f1de43ae8543086a1ecac5ec2bb067562ee3fc87810da162e6043808507815eb60c397acb16f0b941788744b16b48640f058ab8f221e3cb838802b14b047cbae589d8eea1b4ac3ac14d027e0efc0c244898dfe1fe43ba84890d9d064e3088192b0b750ac59454098c525022c27c1872e992d5ea158b56a4eb1d2c40889a712b2201493a9246afdf065c06d8208afb306540a78206af9f061c91657c9af92077429898a4af7703140cb81dc84af1d843f186ab08d61ab412b84f726525b9c09e8195029e04aaaa0c8030f1e170cbec44cf818a133c28043d18ec249541e88034a45f1044ba64d07857e550267cc1a52f5933b63b4985a98c31b744bc47c18c2247121e8c46b09f50dce1b98d070f8233e41e8837308061fa4ab797bb2f9e32f23e0c3730f82103c65e841318460f4420183ff07fa2f1cc278c608f830dcc1e883e5080634343f497bb197a48bc676855d0f825f3e1b783fd18c15eee1f2840308160fcc6118bc70ee61d649314d079a0e34321e8c37307a2341e20a8b4487a30dcc2018d0d106e1fa41e88cf90abe4ed4ab786190c422d14676840d2f7632f452fc9b314bb211493d83c910290f4668687e906e6297c52e840307a2102c6118773104626cc42293412352333a1e8cd0d0fd220dc1b98403197a48bc676855d0b8e0f44667875726825fbc91c9269134e1d6c1b78d071246318437c857b0fc65f3a1e8ca5f23a20f42917cd0d06e6100c9178ccf0eae49a4add8d06a45f1334309922f168915de4ac86830aed61a6a469262b0af04b41d245778aee2622a99c7812a6560d691d93b0af871dfca7f87f930695efe3ac9236909321241e657ab8282022c131556f8abe48e6c4e87150e3648e295ad8692569552e15e96faa63723341c743d18c26606c20f875d0ef62034bd581a3033e1d74266877b101a493490283310586566c2a184fb08925bf21b9c37318c2552c67c855f26360f441fa968b0bc233b42e387ed2ade269c49189590702615cbc5556fa35a4d044088bc7199e1d2cc5597be86e7552c67c931b07a24ebc1f88373178e0f748d68187134e26844ac924f2826186441894e32d16342468397c319d9552eaa5931b94be29741e88d0d0fd255bc67c93ab0c3218845a28ced07ea0664baa821f2afa0f7c3e987df06f6081c93582cb23b600d40a6931aaadf0f44c0c8c6114be29741fa81a52352476494383df199e2f1c611956f0eae0fb4c3a58b38dae491ac58c2a7243162be3729246b15b02141b558ab86ca49f2234c55108d213ea9f3c68327ce4ec2916d341245a5dbac53c48b08a10e461c889a6b14b02d427151c1a3822092c51d88b27ed605ec0b9546b13f240cb4458438c7e)) (q (ReplayFast.packedGroup 6 0x18f49e54005800a1f8c6704417882a600a18cc77b240900163f1800511ee1fa420b837332620c643a58811134246bcc9c8cfb302e33ba18cc3190fc6309447b841706e6181c40887130e8e00143f18d110eea1fa4cad87e90b9620849cd8651136a14c44ac92fd0dae6572303c8f70fd2105c1b999310fc6181c67d4657852e172c32884a7240d181e47b87e9082e0dcc2e589a712b2201c97e8297124665a44d58847000a1f8c68887750d6a1f0ccad93a50ca24e540b580f5094e1bcc4a38073302e2b2218cc8f7082e0dcc3b987e90c0e208c4d9884510221d2c3a38719235a26e442389b7117a172ca39880725fa0a5c36b9931000a1f8c1be87c90f860c645cb94551b8d0c6698492fb0a6209a432b831902d603cc96e460791ee1dcc20b83730b961fa400286b506fa101430393a510424e6c4da89b30ca2256442292fd100e204414b84a702d61d2c37983b7128e2372303c8f7082e0dcc00287e30f96186430f8be3132a21149a088110e96181c58d4be3882e0dcc47b861f0c321fa400287e30f962f8a303d755197d105e47b87e9000a1f8c20b89a7134225648d786070ee62084411840517ea2d1c3e587c92eaa65925fac6190fd21f2c3108be397c65d542a78d3897c7153c5bd46078c0e65822a7c7c92721105e3e49335082e23dc3f480050fc6153c5f18d4330b22ff22a7d3410fc651fc6684417a6821f8c20b82cf0aaa06642a744178fc623dc9a087e9000a2f8c8d6841717f92f8e9a093ab0c4220448d698490c322fd4ab68be28c0f1f8c3038411168d181e3f1860714bf20d46884607800a23dc3f187c90e961dac40889a1235e2d1c112860719f6237c67794092e9a5f3c66846078c0e2d1a47bca5f11ee63d2388c4b1054a1c4247bca5f0fc623dc602863719f53016cb3800515de297a49bd42b126e6054c604b1b96f62d84ab68b9691ef1f8c5a38a5f000a23dc577c41529c523de2e5837d0c3255a457789a1249e23da577c7e314be190c408874b1a4d23de2af93572572504c4c785f31296269c2628651124615ec2be849f0226059447b846294cb1dfcaac4a5f8fc634522a7cb6128fe2c6a20bc7cb0f924efa002d323082e1f8c3e4995314be00146f38aef15d6352c3f48773080a208c4d989b9108a211c9a098591ace3014ab593c10a9e1864298933d06e51b8637194fc800b105c991995314be001441a83730dc21f8c3e4945517352986028804f30cd1b862e587710fd61f8c1be87c9197e29945308405104616fca3989b919a24bf440388470dc61b82578c6192ad50016991883714be654c20b87e315e234543f18005080a32fa578d323082e1dc43f599530fc626544c98845235e3454411840510221d2c6a640058ee21fac3f1837d104626cc4229341000a353457a8d6915e261642a78c06800b1dc43f58823136e25bc4b2874b0dba5ee4bd7880328a61e444c8826b0b9e17441a4920b000a236252fc7e319f61f8c20b932332a6297cc4f933f106a55bc1b9589f8ee21fac342855f0e961b74ca899551022491c9d9804f04d617444d489a7061625944b7872712462564360878f098a5ec4c4f98aaa67f37a499f8d4cb2a71f8cca98cfb0f960fc4a9d9966b2d300ec01f8580b2cf1f8c5a3553b881a54eaca9d3230fc6654c5cd99598f965d52ca9c4170fc61f2c3f4993106e620d4baa8773172a2e5c3a599510dba49a4c22c30d248d4efec2293bf17c54cfe202933e94bf157c6f38d4b0fd21dcc202923914be208aab7c7eb32623452370c6e12ad6186490353ef8f924cd29bcc75712e94cfe3f5956f14be499a991d95331e9481e329865102d603d4b2a4d2790622e5a533c3f107b92256476889494bb4de49a04417882e1f8c68a995931e9105ecac837332c2105c9fd84030fc6343c93389b3108a4d0452e8d272ed22d5252ec84530b24d043f18cd127d62f2220bd96132b20dcc9918a5d082e1f8c3e493ef1a86181c5aa4a5d8fc6105c52e89b3108a61649a087e314ce35849f58bfc94cf26cc422985926821f8c3e38cd114ce2f24200920694bb1fa43e49267104a371430c933e882f1fa43f1956f082e29744d992671a1d105e3f18417172a2d5493493af0eb22c6a20bc7e30f96659c933926913661d5c93d8187082e5da46935967a7de3302991c7e32646343acb2c6071a854cd6312933ea64765641b99961266a1f8c3e4996526464cccbb48b86b2cb18943178b86a6471f8ccb0995906e64cd4cb287c9264635845c39341250664044d4854908f225946308dc6b2cb1e1c3a184d3170e037cb8e833d04d20d7cca88dc6a66b4fec3f1933516aa5da46689831a6822684c18922ea66b1fa49d586190abe1dbc34287e332ca26a44d389a1106a2594a0e924f07965dbcbad84c119a21e1cbb48541266a2e5acb2c55f1022205438b83c5078e226c4a0975ab2b36564cb0c7e318496566ca9996132b1658e3d9872f0a4965862e599550fd61f8c68a876f32b620849cd8651136a26cc2988959108a4bf440886d70e8e3444cafc77b32bb0d7c3d9595b8fc664c430f8b4719f6620467759598fc6343aca9c7e332a6343acabc5a50bc1654e2e599550fc6654acaac7eb0e961b74aae595390623442ca8c74b2f725546aa88810a457565c3d948298c4220a4915594fab1214a2ca6c7c90c4a4ccaa3dc7e928f6) (q (ReplayFast.packedGroup 6 0xfec93a48d58ee662ba2eac7e9320633f21f8c01907e2187466e88dd167d0fc61be800505a2235446c85d507e22cfa2eac405187e20d466f43f18baa006430c87cb19ba337c5258a49196e188420683f119b6299c90e957d034e06a401a848b261207bca5948d991aa30722eac8d5167e307416887e9000a1f2c3b99835104610142ea48d599be235400288d919ba2cfc41a941b2ed233945e08cc90ed6130c69c48d9a7f632da46ad3ef19bd195e5b6862116d50d363bc85248033195c00c8da905a2001449b87cb2eaa20d41a68d2e8caf00646d482d1000a1d4432b88d5106a307467293eb0ed630e469b48d585a200646d480050ea2195c1be8773262a101415a83eb063e20d4a3f8bec80330b44002834d000a4ec416887e9134246bc41087730e3e20944d58847134e25644d488b712b636a432b84db126e00141be87c911aa160c00c945515b5006600c93fc91ab4a7c6d489370f92338c6c08cda8bab481465b406585c203bc16e401988c20064037805f00ca175490344618dda0a3cba040198ea20edc46988d511b2236c477889f11f6246c203918710065d0434c85d3007a11840068019109a09341f591cda39a195407980ed05bd473607b80f105bd461e37588010ca2194c07a853a9b530b4400287510cae136c3f4837d28a662646d48373308a20449d289a7273619444ac80f5100e200c0b586eb0dda0edcc48853a9b5324dc32b82d10fd2514c410877331324eac3e499330fc65da4317951d1899220eb2988829af303d410792f50a75356e92791cc8caf36a441a865698730fac5e04657926e00143e4865718724ec44d091af253e36046714c398cae36a449b82d10fd200143a898272762502c4d389a1080625648d788210ece1dcc56d8cdb0fd24e6cab285c918721944401835f01be14c436b922a95b73614ab18d788caf24dc16887e9000a1f8c1be87c90f8661149d89815134e4e6c491895932d2201cc2885e128aa1fa41b993b1134246bc4108767134e256497e86d73262611430b8657272a1b3c6ad9589230d195e3f492fd32622b6c32b585185a21fa41b98005302a64c449b985111ba33f2c28c7c91b01609e46e89369b536144c1389370f9251546d45851b04e3392c22c5cb06e5609e168834d000936a616880050ea21fa43e19815275637346b293b108be26a44d389a112b646bc34c88210dae1d9c9ca942b1b514bde0b680f525ed24de0028937302b60d494f4d3b988e4fec69d4937800a24dc9e8c9a7276124de0029835126d2c9e65d93fb184124de4ac8b3f05a21fa49e8893706e61f0c41087670ee660549ca82d1300e2d4c9fd8b26b02b33049fd8b28b01f122c29258078c52153a9e8c2d1167e4f4400287511a6e1dac49b83732b3320d45a5529182d6086494883b6aa5b18a42db53d185a224dc59f83730fd200149d593d1078a56649f7883517154f4616887e931ae00123e2c5cf0ba24f421adc45f0ea61d7c3e387c52e6a0d6c15d84c1299a0c0c12180b52a5a50f2accd88b313130fe61f8c1d19ca0ad418f434db06a62621a5c34d069659529e8c29301ee566261fc76b0ee630fa9dfd42b198124dea2982d10fd224da998d85b164d2fd63b98820926f2084389881105a20df44d58847134e25643f48b3f139227342e592fd0cae201a168cb4d000a4f445fa82d1261e26848d793312aca187494f8cf527a2191c3e4863f126e3462998c7c909c5360631f893689c7515468042d1969a603c1688cc527a200143a88bf5102226848d787c90c8e30ac3b98405104e499c30c861f1a3224dc67a42d1b01e33141f584e307ca0b445e743a18286081a168c2d106be00143a88811135224444ad87c70f8a1d7cc03973505761304a66933107422d9c5f7c4113225138ec0783e527a22fd4002875105a21f243e387c51a620fac5f7875f06ca229c4d489a112b624448d78d8118821decc0397350576356426094cd0606090c05a9741277e138a6c0c6470ee610144139267104618646ce8d81126e2dcac07c7cb2f4f5d545a654498b8a5122ab7c1bf09f555660969302aa771f249dc53d1a7a2342aa94c405104d547626487790aa61d7429286152b125472a6ac72529a9514e4d98845114d4f4641a82d0a55b209c412871f25594efe36b98e2a7234ec44d38923135224442af845f27865b84324857aa67f150c264877926321494bc2958930154c8e2af845f0afd4c263e487c30c56170297dc62f0a4d4bc63e387c52dc94b7622f952928794ae6c1a8822973f1b645cf520587e254ea168cbf5103620dc9f782d09bcf21149d842d19a022fd41688d4d903620da46fc7f1304d0b4667380050ea20df45fa8d4d0c8e331468e93fb0ed630ac9d889a9134225948d788df05a233d466b94091a321b643f79269308a494a6a6cb4d1a3a339c3b587510c8e1a0c2af93b11352268492791af23be237c1ea82d119ae5da461543d5880a634441188270f7217c41ea4d398d060facc6789a9261d2fd65fa8b4c9a4f1f243e1983b27a218dc2148423301e1832453d3b100090b464d38923135224444ad855f0ea2117c3c5943d136250e42bf857b04621ba437382d102d2093445385da980f61444084c05a5e226c25fac7c3082e34825f1c11316370594b414ac98abe5e9a47bc21f03ad23763e49454800b00143f18d128c0f) (ReplayFast.packedGroup 6 0x269c4ac88090762248c40187b72ab215f246cc8d9136126b64d39340926f20d400c8d1f135a24dc00282d111ba00643e48cd93266340ca0497691a36627c61649ad926e006416887c9308a65546c08d1a926f24dc00c8cf692bf63ec4084937800a0b442b089911bce2652376c5c726a1158616880050dca006437685611aea1b6c6f58da30dae0d6c4d746ed800a15841688019126e26b447793b11342493c1be86ed09861b5ca158d83254e20d46c846ed8dda1bac36b855f26820d6c4d389232f62257ca158ad4935b1bb436d86eb06fa35c45838b051b3e257e22f855f0ea24d0491689a9134e256c4888923135a5b84a1c93230af6046c0788169265d24de2b080050ea20b4436d80190f9224dc6b88dd11b3e117c4af8ddd308a204446a89a71b76248c4ac96d92822134c318984092bf001416886db003224dc9f78dd0926f24dc4af93ef0ac223bc36b801905a20014a15835b1b55257e49b801927de362249bc019126e362400c87c928aa2dd249bc56111de0b44002875106e620444d3895908be248cb6c83fd282115862b0800505a21b6c37286d700321f0c49b895f1a2e374c6ef93b1134e24a43bf9915285611e4a3a8dbe92bf001416886db0032346c49b85610032340c3e186d70eea1b3c23c80050ea20064168895f06e620444d3892928ea50ac67b495f9b224ec44d3892928ea50ac6c14937906a257c00c82d1000a1b9436b8da3126e26bea158dbe92bf001416886db00321b9441a8dea8ac30b4400286db0dca00644af8deb106a1f24ab580050ea20b4436d801912be367c6ee88111356211c4d38959124661144d786e51bd61d745828b07099a1bb4375837d0c32194429880f52a7617f427d84532db215ec2c0816b0ac24cba4d7c2d1000a006436d895f1b3e1d443e4994d1bba611440889ab108e2bc4329495f8f861b5cbed82d1000a1b9400c87c912be4ee40cd8ba292bf1f8cac484d30eba150c9ac49378aba0b443f6800506fa4ec49f389a712462564bc589912ebe045437694fc91df006466c88d3967a190c577454f8b964ec44d3892332d226ac42389591352256c3a892fd0d325d0440487b708ba0a3c2be9207001253f21f8c6e50eda0d14923431f8f921f0c31e8a6480330c7c00c439d844a081a18fc7c928aa0c7a00cc0190a9e0c7c1f8861905a200143e495471682187c1ad839c8bab20d45b2454f863e0fc400c861905a21fa400287c916924ec436d89a9134e256c4ac935f25fa0e7659e933306e50d6e2e388d4863f0c7c1f8801905a200141be835b0c3a0dcc9d889a9134e256c4b78959126e56621adcb43063f0fc4168800506fa153c18f839d0baa30841ad930f1352269c4ad896f12b2234c3238835126e33fa469c7e906e6640cc218cfc86b70b4400283e507d62f149f58ccd11ba0d6c67f45d585a200142a787e907ab1dcc20292b8873b0014341854f0ea20b441f8855f276226a44d0924f235e477c1ce89a712b225bc4ad87e9003218741b9831f06fa24dcc0383d5106a30a21ead769106a33542ea8d16873b1dcc1ea431f85a20fc400c8619000a0c7c06f88d326320e742e38621199a235622f934127164d421cec0190c320c7c06f88d326321e2416880050ea20fc43f188d50a924a0c260976711de33ac5288a4d08be4d042af922d1352269c0c3895b1222248c11089b12dc25e942bd95310dda52141ce90b091ab006416883f106e6187467548d385a20fc400c88d306e6187430f8cea91a70c7c168854f07e200141be86472ed2234c46a930f1352269c4ad896f12b224dc67948d587d6235446e941b17ed2356a0d8bde91a75da432382d10a9e0fc400c87e9000a0df42e3862111a623541f5895f289e54f24afd41b17fd235616880050ea21fa4931876b19fd234e3f488d30aba0f1498789a9134e256c4b7892312b224dcbaf95311ac9234e2ae93e6863f0b442a783f100321fa4002837d11aa171c310861f0aba0dcc469831f189a1daca9e9471132a264c42291af261e0f14411431f8ea21fa43b982b5080a26bc41183eb063e26cc5ff884528fe4d046b248d385a20fc400c861f06e615742e380050ea2153c30c87e90d060df43bc854912be1dcc2028823136e26d445e98d1125225644c484c12ebe0dc4292852b08f2033c2cc831d02c253c4469920a92bf00643108c2091ab0b442a783f1003200143f1837d11aa1014622861d06e64ec44d489a712b625bc4ac8937106a311a46acceb0ea2186430e855f11aa0dcc9d8871d0ed61dcc4d489a7188e285c50c895b1222248ca8e8c3308be26c4b7084e50af61bac37680f10ba24bca2eac00505a21b6c1f880190c321f243e1935f268e25542e1895f318e16da2a7c5d507e20064168800506fa6564525861d0c420dcc9d889a9134e256c4b78959126e299c2a78cc094cf0b4400293b1134e25644d4896512b60fc400c86190fd21f243e186db26be25e440184790b8616dc4778c188a9f20d400c861905a21fa42a78d3a9497175459349378ea21fa43b586e511ba4e5c3c8878f2a7a5d04402845d051a03dc2e8988e91df5da466548ddaf36236697793408bab1dcc16880050baa100c46ac7e9257117562ea822532b220d446a45d5b2b20fc400c82d1000a1f241b98d350c3a36042ea48d58ee60b443f4800519861b9446a8345177a))))) (q (q (q (ReplayFast.packedGroup 6 0x32b636c8caca6e30fec130529181e64a429acc36f07d20e3a9a8ce470af23c529a7c1cb09f54cf6acd929ca667186c6e542ed8d161a44176932f85420982984ced72c563ab2978c24b181d4b9677786971ee14b0e39d868b0e561a3c95cc4b32533140423a52759d7a382c74980ed02ca4b92931d5170186493292ecee91f021a5c7b55253824258e2928c389071643d26c8cd911a1548ae25d8ba0a40f32cc65386db19594816076918782ca083a6c8c3731b21430e25c92c2a1634a7c92898669bd70dcc6854aa786e62a9a6f3c4b72d9937863f4861d308a356cab34dddb08a201a6e9c56328f137463ab86dd2a9e4d026ddc783099214ba6d5c77900b2014c26492989b531df43fa97c69b1301dc03d85e69b0312bc25c85249aeb1de4269880d0a4a1ecc29486392db5234646883929ae30114b3d4d65835618443044d6380aa01642e04d578fa65d5a69dd34f01a134e632490c29a6f0c8c0564863812a218a697c11d27f134b602c96ba9a4f132427884490a513136c5c8440988f0fd48d44c4583e2592a61fc175286530f691d881498770fd4b884c3981c24dec9f94983a4ce49444c14c33895a124a424c36f109130c640697df0c192ffe2af898897ef135406e852e97db03142814bdf8d061d4492e930e97431a34345870c9713101410e4b71a6824bbca1e48138e96204a5b6c2ab07812c9e1528260963353fc1ee83df0f961f4c1bd87310e720b2cabd9389089200d2582c37905920f8a577c4db0c2d2b6e2b186210fe24e72528c40d23ad285e0518034914f1d4493447e3a91a61a4b8d8812863f0c7c40c4595b08a37842e28dc088c3001402280430755105ea158b4087ef1b5438886d0863f4aa41e942d18c9a45ca00cc61b19fd0016002801905a20c7c1fb87ed0aba171c20b875127624f9c4d489a712b6248c49489590a9e15ec2be88071006115c08a81670db6106c30d98f4883716542cb847d0a5a051220bc41b082e0fdc1688019000a1f0cc1d883115b62d2a20dc41b0d6a001416883f7063e171c46a846100321df43f684170fc61f0c45389a712b24e54a9e86192796234e99f8b4a8837105c5c4841b05a20fdc1b98a67000919065e283eb1975146e439883d00be04ca20bc0190f86105a230c01911a6358a18fc641000a0b441fb841b06e6299c28d84610612006418f8b488c83001416883f70836146c230801910620dcc53386411a2e1b941f88a1707f62f2a319c4c9321d146e5778cf308c20fdc16880050dca106c50b83fb07e22f0a230c0191066118400c851b106233ca28dc0190f86146c31993cb000a0fdc168837314ce605c613451b88c2146c00283f705a20dcc53387c9184e3604590451b800a0fdc16883732762269c00c837d0f862944c83851a94a300644188cfe88c3006441982d1000a1b943a483f700320df43e18373308a4ec44d489a713561e0c4ad892312b2211c2a79969101211845288adb8dca2b6a528c82f0c32481cb458a5095b720cc2118a168dd70a341a788c31142213c303c00b04991586117949b2899153e22e86eb0d31146e2e5855f124615ec22e857d26fa4ec4ab49357134205944a5924f267a504c07a8113026621d448d853b0dca153a20ec40131f10fde1fb8aef19c90fde28d83f705a20014372875100321f0caaf841d0c0e2daa28dc41b07ee00643e1841d16dd0fde168841b000a1d441fb8683160a146c6c28d2d18760ad43b685611aa64ec4261925c8ac31db437293b107e2491c4d48be90686256cba083fb048663e228dc00505a2106c372875100321f2456d93b11352269c4ad896512de25649cb855316da1e3c2998c3111a6355c28d856095b72b6c0028b2705a12b6e00293b1000a0b4437280190f86269c4ac855316322b6c3c1882f082a2c9258cc3f117ce63cc58c4b6d8ed21db461e8c371b022c92593c6e50eca100406593b11352256c4b793972e82651422982430a62506427f4b078eca5ff2582c2d1000a1b9400c84d315aa349a20dc83300310fde00c8833000a1d44577801907ee106c1e182d10f86103c90e93af0e7220bc582994918761b94aaf8ada960b2dc458c82d107e20012578c50d08a12bbe418801895b718f461b4ad5848664724d2c9a9276124de69983eb17e1154e3f689a4803300642a98ce891df0fac5e847758eea4e222b0c7eb0ee21b022a9c00527620b4456a88ef0ac2269c4ac89910aa620dc49b801915b650245d04adb80322e0a2e8c5d12f96202256ac553126e006456a876917452b5600282d1134e25642b089a912b61d443f58699100617442e18a6706e611744c8896f12ca154c49b80190f921f0c360847915aa1e3ca968dbe95ab0b443f585611352259436189a712b200144ad937108c25d0400c837d2cae03dc9238ba291df00143a885611352256c34c845d2e82269c4ac896f12ca23642a9801905a20df46ba88ef1ae21fac3b4925326e2200c3c8878f050a174407b965694cf1facc8145538aa624dc2b08019000a4ec44d4895b13622da2525c23b0599154e2b080050ea2154c50cd8ed0d31154e97887430eba1584168800508a60ff450b855328a126be4d784fa942f61141b98751102226a44d3895b12462564ba092fd1012090c3db83b130ae15f24d7c1d509fd24de00285610ea20b4449b88111352256cba08243308a) (ReplayFast.packedGroup 6 0x566621786910d1636d477396bb1dfe109c44f88711e7a0e34b1182cf2b32028c749811302660594c5755998e761cacbbd84fb037e072c7498ebd022656629a7c427113e5aec77f988f10e2014cc6b8ee7269e3af40b298c700820284926810f05e63cf4c7cc38d02650bce39d872b05e6075427d9480b18f5aec77f8427113e623cc6b8ee71c16631cc76c42f1e79638e0e08f70b1af014c1538427259a1a2c34880451bb609846da837d059e382ca58961102ba3a4c9298e6ca69f109c44f96bb1dfe3b9c9a78e0b30d361a479e98c785b2588ac34c1cd1ee14d3e0e4934f30d23cf2c47cf6d0d161a4407b80eb01e203d478a8e2f1c163af40e48db5269e3cf47739869859e588aa64c495311d109eb5d887d00763bfc02784271cda0574c3498ab10965324c638f6ca9933bfc2138e6d10fa62aca648905097212b425d8f6f1ed63dd42c686bf0901631e07b80f51e2a62be21c8ebca993109c736887d0f9e1f743ea868d0f8e62bc7b795c3265a53247b558af884e39b443e81831302160cc338f730cbe178ac55ce6d0d1a1a3c24a988f31223dd424e8f6b092662862c18980b1230aac915588f8d161a34c484427b11e3d7421384251e29109ec478f5d314203cc21358a19dfe0a1cc478f5d1dfe013c01d868b0d1a628442584952db259bc7ba58a182ca109e2138ebcb12359bcb01588f9dfe623c77f88c108763c5414398911eda03dc1a9989f8d161a343c4878d0e0e3dd2c48ceff08763c54143804f00761a348fd8f752db2627c42580f33121627e0b29891887a3af2c47c30d08763c52c45c1ef26f562162588524b0d30a1c1458f15306a3dd2c33c5830d1a1a3c2c585931ede651c7b5585b809e0a2c425585783d6055ab6cc4952db21274c28d4131ed5610e3ee87c705da0ea4b0758358d161a34b105827892a55a4b01575783923cf29a7c73b0e564d3ca40559982ca04caaacd32f059e02e2a29c19724990a06346869106120c541408efea7f303ccc6c834ea72f3cdc77983871eb54c0607380f31c4d491636d86d91a392b56732811d1c8d25fe079820e92c307bc1f143418e661cf4029805706811b163c8924510251b0e36184352ece331c4b08d1f06ca2f4499783eb0d8925863619767086a1a3468d8961185a1dc43458d150ea20d0cacc87dd0f8e1b643c8897f12fa24044229741261e090c1d395cc92c31b0cacc87dd0f8e0d645e8932f086a5d9c1d395cd0d8b1a2c68a95990fba1f1c1d393008d874e5c3468d1b14ea29e43458d152b321a443618d210db61fac79b8f2112c209a414091f706124fe41f28437261e3b5c4d489a702d603cc4b28959327e1b1424d88028d871a3468d868b1a2a1b644b086c30fd634824b0d3971e422b5420187330e7a0ce4bab8f0c8d871a3468d87690d16345436c826923ee1b0c9fc896107ca55629cbd453272d54de345868d106a1c1aa29c68b1a2a1ccc56a84030e7a5f7c19c8c2d0d1a346c3b886d707ca10dc98789a9134e25944ac9453106a1eac6868d210fd6200c361830d1e32193c75654538d1a1a2c3834f639ec63aea9cbd39727f12b563458d150d1a346c69086db0fd62b54b108707106a1eac686939727f20f942118437261e3aec7af89a70c9e54da9fcc68b1a2a566439e87dd0e561f1c9fc5301a60231aa9cbca7b2b324e5cadc4ad58d1a346c3458d150db63da42118ad528a54fe617f83a717a24fe463558178d1a1a4414d827cb00f010c348868f0152047c01a57fd83f604aabefc68d0d220a7c13e57db81ce5f2e06997a5a5ae22341075453ab323da42159452a4c7647c3d944618fba11843e39262aecf1cf43ee842b086a0f6aaccd5990d161a3468a8d1b0db63482accc73d08521ccc21d96bb067256647868f211ed25d5e1868c2cae3718ac6975711ae223ddab6fd6df1d815186a3084a9094e3e0aa30d4611f3556ae345868f2b555c467c786bf1e055b7e75486bf1dad5b6625184a91edd5b3677396491dfd5aee34686912b0559ee7b586971dd1595e16b82d91db9594e34b8eed0af2390ab1cce0b1c2a15e46f955b7ab6e38fab15c6971dd94d469d78ed6a5e34d4478d4de99bd24bc465853b98e7a1f749dc55cd98d60fa466352c98e661cec96453738d161a3425d9372ab331a3415586d70e7a1f7434587070e1a48ac25e8431106a10f421483db2b3236449d288ef2462090cc8e8d1491df23bc5ee55999b224e941f58cc6aad7509cc429520aad30aa45d0532f8d161a4499755679dd637f426f8ee6aac73ab41698eb6aab3211498752e9aab24ba2918c73d0e5648c2aacc3ed07d631daaa7ce071e7a137c7a255478d161a3cad984750c2a4b0a602c751180954ee6fc8ead05aa3a92a98c26107360c0aa96c30f1d5154764d388e0a93712f45d0548d8536497aa29c72b0e7a0bfca298f20a8f3582c1f681c31dc63c4c16a8e06a8eb3c3c76f82d51c0551c614782931db9514e3e387dd074e3cdc7798f5b070e0b4c5dd5451852603cc1aa544f9dee1afc79454138d1a1a3c2d48492a8233b6c34b8efea7fb1d5c40b53f987da4c029f7c8e12a1e2f729dcd6df07c14ebeae68ea4a74b581c75b53978fba118439e868b0e561a443e383fd074e545c593924d01860c0a9cac7dd0f8e62829c4c03d051e550a5f6c73b0e562fb299ec6910d1e4cf29bec38b1dd9)) (q (ReplayFast.packedGroup 6 0x1a2c395869101e20eec099837d07160e247739843075e56e41328f151dfe3dd4b0187b3059e1e344c68d11118e1374188830b17bd0eee088804d1eda109c793816700761a34347886f10ea21ec949849509323dac2498583028d0ede0138f6d084e3c9c0b3803b00aa0edc1dd8875145e47ec717804b1096227c9058ee7071659740998e93021e00541268a171c160b64c718f3c942f1a443478041142d482e0138f6d145e0edc2138f2702ce47ec71783bb10ea04b43ee87c724160df41d481330226638c749520b884e04b4c218f1500963c9c0b3803b0d161a441d795b904ca3bfc7ba82cf2b5d47ee0138f6d145e0eec43a83b700aa109c793816700761a2c34891fb1e2a482c773804524a63a4c089813306fa0e241d795b904ca3cf477f8f75059e0be4c2d8e0b259a49d2905c3bb10ea47ec78a80271eda28bc1db8055084e3c9c0b3803b071659740998e9300120054929884b0082227c70582d5049947ee02a84271e4e059c09698431dce0e2cb2e81331d26043c92981ef00fe0542517c0f701ea3c5421f8ebc8777009c7b688a3077625fe07b80eb311e3c547178eff11af0a6c42ec32524bd0eee0138f6d076e109c793816700761ccc395929300a2013c0258f6b1dfe38bc1dd808f095e12c492f8f6f1eea0c944008f150f661e3468e43bb8076009c7b683b7084e3c9c0b39293009638bc0288f6b2826147c7b78f730c92013c77f84271e4e059c34583bb075e3b9c1c591fb145e08641168ebc877704b43ee868d0f8e47dc1d543b7892a129424c98511edd009e1db8e930226109c7938167004e0df4099887711b604b43ee87c707561a348fb82e31dfd009e1db8e930226109c7938167004e04cc438888f10ba3af41dd897f1e290eee213812d30860edc74981131e4e059c013813310ee236c43a88a311ae1a341dd9835302e3dd4b6687b119531b94654485d887e482c77383b71d26044c2138f2702ce009c099887510ba3c549b98e0b05aa49d29b9cf1524163b9c1db8e930226109c7938167004e04cc43b88db10ea228c46b948526e60b4cbab53738d161a345da8bb7289a4dcc77f97df1ee95216905873d0e56072417f5373884e3c9c0b396c4a4170edc7498113084e3c9c0b38027026621dc46d812d3086482c78a5275812e03bc05c4027876e3a4c2138f2711ae059c096803b0f9e1f6c3ee87d50d161a443e3838b07123b9c79e8045308656e40138265075e0be478a8f75059e3bfc70580ef009e584442d884f299e5b647b5851126550ede1db95591d790ede2138f2702ce04b41db80f301da039c78a8e0b1c5e610c02081bd00a61454929960b1ee639b4c339442876f109c7938167076e083a46bc68b0d1a0a0c14b82931eea3c543d784bb0e150ede2138f271122224c46291fb1dce235c1be83b691af109c793812d30863c54149816700761a2c34895b904ca0ebc7ba82cf1dfe533c1a78f6b061e144471743b7884e3c9c09691fb1dce610c78a82931122235c0b383b6a3f7224446b8167051e0e2c1db48698d161a4459383fb2b71109e3469275084e3c544348ebd02ca25fc448937323f63dd29b9c4271e2a0a544348ebd01e60594a64803b10fe213cb6c98aa90d35564434442790d2109c438868b0d224dcc7058041014636d40de8ee71e7a0e340da8ebd02ca04cc0878111249a01547365373884e4b34a4293731c5e025405c82cf265e52247735373a90a4dcc21398d71dce10e475e81652962522616c98eca90b03b4c57537386fa376c773838d31d921a69b98ebd084e4b3474988691c16521421c8f14a90b03bca449610a6e73a4c4348e0b084e4b340b2961330d25224acc8f3c90d33a4c08994c924ea109c43896611d7a0594099837d1bb63b9c4349485051a0a4478a93731ee921a693a806b31223dd4b6c849d31563dac44088690a22519c71754c9809e5322b30d6611e2a5ff4bab98698226109c438813306fa0e346ed8ee6affb05fc93a81050082109c44f816902ba3dbc73684b9241a4b1c77f82a31dce072479e82d32c45598693a80410226109c43882a72cc204cc0b4815d1ede39b425c92c6acc31a443458db51dce0e34bab54859d26044c21388711d7a0594099837d1bb63b9c1c68f3d290a56662178f14a90b3af40b28e93007603cc4278867290a38bcb20830f29935aec77f548580763af40b280f3109e22440209275025a1f6c3ee86910d1e014c0508035025605d428a8f730422191c3258f6f269f12e42f55275884e227c096803b0fb61f74348868f1eda5324b5d8eff009e623c9a78f15050e566475e816530d23d74c638309061e38bc029948524ea010407c80a1006a5ff40705275a90a5664b5d8eff269e3c54143804f299200ec705948924e952169a78f152d763bfc01d804f084e227cc4782872b323af40b28f6d299261a47ae98c7061e38bc184989f109e2464b308089010a521429e8f6f0c8e17aac63cf6d313e53249b05869850e013c186989f26c156669a78f15084e227cb5d8eff311e4b34acc8e0b03963dc2accd4892c223a4caacc1b71ee152263458691059e0b54a448ee6a69f109c44f96bb1dfe623c966934f1c5e566470580952ab23af405c82cf265e61a47735559a69e38bcacc8e0b012a109c44f96bb1dfe623c02794c9259a00ec0b295591dce0a14427886701a1) (q (ReplayFast.packedGroup 6 0x1a2c34695df19c93286399873b01c20804292439b8e56133c39d95bd0e660e6c07085250c5e30266f58cde873756f41cd84719d463e3c73e885d2f2d0e6e399873d067256f41cd868b0d1a3464689835f24890e6e3e787db0b7a1a346508471073633c4400944e94331a34348827c90bb3e6cb1f8f8088e332841cd88011e521634733439b9f065e5473a4263804e0e6c42e8a1904c610f402980fb2e3e32a40bc81c503863a2c39587330d161a447148265087e10b423893972b6612cc3d9868b0d1a51e46eb8d1d181a1b646044e8b808e1cec39e868b0e561a3c181830505424ae40484e298fba1a2c34887c71c520e9a238cca90386071439e868b0e561a4421f830308e238a61308db1811e56ca238c43f045a1f3c3e38ca9038a070c39987dd0d161a3c1d38db109661454238882f1b6f604441b4db18e661cac3d98caf976a3e82654c0470e661cf434686911e7a56cc04792c303ca5e1421f842d2b49328674d8ea310023a2a282cdb31b6e1b7436d8db084c70e6c01395ab10ba1ccc345872b0d22072c0e381cd2b66023c21f843d272a1ecc131960b176a3c8470e8f371eb63bcc16b85051cb92ed63468ca1195232ba50cc85d07364dcc0138a191c6e5c7cad58e351c3e38ec39987dd0e561f1c21b843f087a38b41d487b31c520e24aec4a198f5e3af242ecf6f004d0e6e9b980270d161a3c710969d0735141639e87dd0d161cac3e3824307160eac1808a1917690e6e3d78ed707363a94148803d00a6011c34686911d86129ca44971f1d921414756885d01ee525445097031cc2047492680a12a76560c754944d06fa48a2a4aceff1cfe216c767868b0d1e57f423a8df909b6025cb2d45059d861a2c347850501e252546fc450587363a9446b8ea929125c7c7648eff1dae3b0c2538291007a014c02386910d1e53246fc80a1006a043c08e8e6102c61412a64cea9009e39fc76b8ec3094e3a94148803d0d161a3c04b94c910964b34accd6b108e95326b8f8ec902de10ec75854899dae3b0c2538e3f299237e407894892b32059c0b48eb1324e3b22accc39b1d4a235c754804f1dae0a4401e80470d161a3c42592cd2b3239fca29968cab33235c75480530d221a3c0549253006a39840878504a9133b0ca648df901e238fc76b84a707363a94148803d00a6011c399873d0e564c243d9953b0602280ca4492531cc20574345868f28a62632a44ca031bf238fc73f961110b6213c0b49488aab33a940878e3f0fb61f74730812b037a53c475b886f31f15326347868b292b11d427a8ecea9135c7c764485d9d623b5c400885c87373b5c1cd8eb1052e1ebc76184a70d161a44347971f1d9205bc400885d1b6a4cbc6fc82cf08ea562407884db1d8201444c6485d8e661cac98487b31a390e6e76b87af1d861a2c348868f0546376cafa826106fa0e6c71f971f1d9205a4a4495fd00760b3c253873d0e5637e418180f12962616c42e8ea8a9131cec9cf8f3ca90b0aac90c41e58d221a3c02980a1006a1f6c3ee81e703ca04aa657c68d195e3282a29c4db08e950ce0ae9442a6e7009c3d79372a7ff0654a295373804e033c39992998e7639bc2944ebd8386071c75e520b8d161a3c23a8f8709b613d4b608e0e9ee70574c8d486b916221aa7b8c7330e7614a21b1c68b0d1a0d8a3d7c4b32b650d8e3d783629edf1a2c347969c9ebb3e4c2c68e769e7b1a2c34784749d7b1cec345872b0d1e4a62749c2d3289939be34595889c9f3e747be85931ced38be20286c294331d4450c4e0bab3e382c2c3858b1cdd382e7bc85931ce9285e02a8121142d2846a4a80b8876f1cec399852a85f312bca094027804e3dc2140c58d25a5009e14080271c9e071c75e82f902da19b47b742f9804e393c0e38ebd03a2382c0dd8e9303a60edc79e4281804e393c02182f9050238bc7368a1102e204747b881bb03a24c9c0fe81509cdb1f3c3ed805500b216f2717c28105f216945084dd59baa342a140c0271c9e0a04ba38a119cda3dc40138e4f0376071c7498f731d790a0617c80271c9e010c39d873d050201540b8811d286607f492680b303a23dc2140ce6d0502482c749428185f2009c7278043023e3bfc0cb81f9249a38bc7ae834105022842905c0271c9e482c0e38f70a4173af47b98f70a3f7014c9ff4f7582be0464ad14f7382be009c72781d303a23cf470583b781da0edc96d96129edb1ec4a6f4f6b8626575a793c17d1e2b12e42f44dd58d161a346ea4ee7823a4932213c1fd0b790eee3d5870685f33dc417c80271c9e28bc1dd8f73004e393c7b7864b084d0eee0138e4f1dce3dbc0dd81d3038e07447498f3d1d7a382c0b683ba9dff014cc034c338d1a1a3c6194ee785f2009c7278a2f82fa4d3a17cc2f91eda3dcc0138e4f0c9a109a17cc0271c9e0be4213c1c71d790be67b680271c9e03d417c8e93084e05ac79395f51dce074c0e882131e7a382c44782d912ff4b34b08442785f23a4c0138e4f03a6074479e8e0b077757541dbc2cf05b20b5c773932f1e290c462eb98450bb50be601381bb1c9d009e01384271e4e04b4149828f1e2a610c7734027804e3db42138f2702ce0edc73681110622382c17c813310ea0eec451897e85f3109c793868b0d220df41c583891dce3cf417c826486230edc7368111009a009c7b684271e4e059c096803b0e66) (ReplayFast.packedGroup 6 0x3e6c14596bb1e0901b601381cf0d161a3cafe806c84c71a2c34895ef1b6a4bfa036c2470a7e0a2c23a8a19004e073cad5826313363c0c327806c93375aec50c45398e7a1a2c39586911dba54c46ed406d80da01a4141868b0d2239146ff92ff1bb609841be82cf0a7114fe23a824700da01a41418a19004e073cad582630d161a44af98e5d1336376c130837d059e2fac70e8539a9625a0223ac247143257d44cd42479432009c0e795ab28c2098c345868f0a723e0c7cd80f5048e2ff4afe84751c2a06ec26d8e9b2d1a218448e853f0f1a10ec78d4bfd8a72366c7bc824704c6009c0e795ab1f0603d47cd961f1cae00eca678d96848f009c345958914320ec45f58bfd0a7238541318027039e56acaf58f8301ea518466f824709b656cc6d88e9b2d725a3473a885b10ae213c96b961f2e4e38d46dcc1fd1a5d36c601381cf2b56518429c8beb1c2a28641d88bfd19be091c26d82631f0603d43458691011e06ecb0f884b259a030416782611dda0b640e096068a73286401381cf2b56098c29c864f1b6203cc21d8f189b63098c29c8a19004e073cad594611b36337c0b6868b0d1e36c401d884b00e64b34438890d08ea009c0e795ab1b36098c3278f7709b613d470780bb001e004cb9185c508f536c613185390c9e286401381cf2b5651846cd8cdf02da0ec4345868f2bfa11d46d88bfd1c1e136c6d9d6cb109514e6013868b0d1e514c0e780272b56518450c8d9b0a71365e448821904c514e666f826302da0ec401395ab008e1a2c34795b308ea01ec27a960117fa212c03992cd123a14e47bb8e0f2d1a3a5c05d96c123e238cc2c692531ce12ff601d803d00722ff46f94cdfad760e6a5f5c027039e1a2c34795fc9433009c0e7868b0d1e2fac50c8cdf2bfa38726c6c11310a1337e01381cf17d6286413195ab0d161a3c23a84f51c2a383c70188010c9e18546854beb8e7a1a2c395868d0d220a0c5f58295052e0a441458f0f1dbe3bdc13082ed21952fae141868d0d223cdc144827d1e19286650c826319be009c0e795ab28c22fac13180ed0072009c34595892d6a3e025f5c027039e56ac5f58a1904c603b401c8cdf28c239bcb5a8f2897d7286413180ed0072337c01381cf0d161a3c5f58d971cae11d4ac484db1ef2533c42d8d8c9b63394c0dd8e969b2f200468580270d161a3c30a847497d7286413180b519be009c0e795ab28c239bc5f588012a8e342a5f5cd971ef128661318cdf004e073cad594610d1657cc5f595e914323cbc6cb95891ef1365e14b826301da00e40138051299e216c01c884b10e21a2c348868f2b6611d404784db0176263400782cf026609849be4a1984c6009c0e795ab2be62facaf480ed00721f3c66f9461008e1f6c346864f1e56200414b8d971b363ddc02894cf1096216c4388db10b8a482cad98e3300f6023c9298a190b7a5c446dc4db18e661ceca5e8e7100aa494c2944d9b9cde009a6cbc263004e073cad580ed2c6e365c7378f769b2f025c01c868b0d1e533c42d959897d7098c076803919be009c0e795ab0d161a3c23a958909b606ecb1b80970176216c5f594cf1ef2193c7bb4beb97d60a5cb194d95852a0a341498ef32bea3cda6c9c2ab2355363605d96c1012e38d477f8e9a97fb37f4afa8e0297d70a5c1488f2b2bea3baa558c0551dcd073e013868b0d1e5a740e74aaf850a3bd23d7c2192dda0d3a0e7c0270f5e073a556c0f301da3802555c16d02be39d20e7c733004e073c94c439b80a2013c78041cf839e098cade839b1a151a667ae8f7c8737098c10687cf0cfe0e6c55686c287370e6c131820d0cfe073c013804700a64cf43468dcf1b3a237c3148db88737098c106867f0c32073c0138053008e4cf4345929f136e26cc4ad839b1b924d5c6cb439b8ea21a6441a9244848f3cf401341cf84c6073c0138053008e4cf46d88d8d2b7a08343e7873b0d161a3c23a939f181219fc123839b155a1b0c3b787eb0c324cf455598150d162ff434587590bca0f941f593b91a852ab6416978295571fac30c93ab15550e6e106867f0d161a341cd8dc50abe18649da862d0d850e6e106867f0c320ec4556883507352ab630c86e528f62aae41986c287371a346e6883327321b0a123cc090d1e009c345847509b6098c346839b15622abc5f58d93048e589441a8d9a848f51847cd8f8f1de605b407a94f5048e213a1cdc68f004e1a2c23a84db07625184131868d07362ab455588351b2a58947cd8f8f02da03d4a7a884f13375aec97f439b8ea2266a0e7c1cf0735363639d868b0d221a3c130939f08e9337e0b68ca182d63cba641c28324be4bfa280c0f52c610e6e345873b004e1cccca741cf84c6009cad9808d039e0e6c7d0820d2b7a1a2c3468c8319421404657cd8d0db6362a650cd0b0cfe07f45b94c83ab7a08346f585018cfe07f4314815688e3342c1b98c828737014c01380470e563cf4267924d0fba1f1c348868b2b66023c39d939f04c20eac96187db02564ffc0de97852c1632bc399872b32b9073e01380532b66023c0448e6f008e4cf413195bd041a1ccc39d868b0e561a3c77f84750a024e7c26781cf1c5248a450c84710736328419487b319be19fc6ea4cdfab7a3bfc91484710f9e1ccc39583290f661f6c2de882d0d8632a466f8db31d17237c6804cdfab7a48a46eb84709953)))) (q (q (ReplayFast.packedGroup 6 0x44404e8df900d210e421998431c06582ca7e41799c3205e428a8df085c757142ec417981b637d40bc8e17013a37e40748e011be6019c0e68e0728860df41c6960f1bf905e60758e0f1c3202746fc86670b06163470a81811e29036e6fa809d1bf205e406d85830b26163470c8e150cc60b8c6f880eb1e2a383a171c09d1bf20bb470780f7087e380206dc0db1c1e03dc700809d087e37e206dc09d1bf2009c2228df500ce01ac06d8df101d238041b18e1d036637dc08c81471102242423f86bf302e37fa06dc027088a37d477f8df70232064204ec06b004e03b40738a19013a58046f8836311ae38746ff85111c1a111435f80db1bea0b8c6fb811905da11fc29695ca85db144470685930a2a3862171c0270a2238342228eff0a2a37cc70c8593049f5a9c4c040db81da027450c960106c638740738df111ae37fc2888e0d0d7e093c029925301b5093e013868b0d1a01141718aea81b702740768a1901ce37c446b8dff2c020d8c70e85111c1a1afc02980270f9e1f6c39e87dd0d161a346fb824f008605c406d8e0707c233041e38e0903f659f428a85b721860a845ca82e38d2e37f206dc24f00862ac404e80ed1432039c6f888d71bfe58041b18e1d0a22383435f802705da37f434b84210f9e1ccc39e87dd0d161a3470483e319822e540fe80db105e38bc628424f81da027450c80e71be2235c6ff960106c638742888e0d0d7e009c345868d2fea0bb46fe86971a1d027650c80f500ce038c01384530e7a1f74345868d0d221f1c0208db5013a14041798eeb00a6028446b8f45249a3c0c087824f0d2e3e3c23d881d1d2e0f842c78ab106520d5c1d68e531ebe21dc1c683c711b6489459782e303fa3caca7395ea903b1a443458db51dd6009c229873b0e5656747299623059e55bc066458f81ea02747388a19004e1a443458db51dd6093c34b8f8f0552140402980410142493407187db0fba04ac2c7887b111a084c09d81d1012212f4ade458f813a14040298041014249340878067028911ee07a809d004e1a4450c868b1b6a3bac280805300820284926810f08a60bcc033889d114621d41ab94f11ce10d5e7a2804108f5093e07a869114321a2c6da809d1dd6140446b8f0300a60104050924d021e009c22982f31e8a019c127889d114621d41ab8e7108f72ac4c7c8e5286af019ca78424f845e01a4b2483ed049d052e11780692ca1027604e869114321a2c6da80e71c46052c0738e3101ce28641b18e3b01ce009c50c8069302e3894b3186bf121622c4a4b419180ce01ac5fe414b9432039c04e87cf0fb630cc256850d1c6e052c2dd866b0f62536a0a5c0e71432027401383631c761a443458db51c461a5c256850d1c6e38e4a098e350c9638d4013814b0af2074470f414b8d1619c46c5409d813a06fc0298a1700820284926810f155a39da04fc38d288502766cb805300820284926810f1432235c1b186910d1636d402e806700d601a40718027007e1f3c39986810a2a14446a5814b1f0239f47868ea31de611145588329045e39744178f690d86207440f8357026621bc43a8903110e20e4451847b013e02748fc858f0c421c9c0c883cb11310d5e72e86910d1636d4779838d2b5210bc7ad414b8d2228643458db50142365c28a851101c6052c46b80270f9e1ccc39e87dd0d1a3a147418e5f1d2a598c11783290d7e242c41783e31d22330445886c3080a53e20a5c69114321a2c6da83630142014c020924d021e365c28a85111a961f743e387cf0fb630c446b806901c6009c22987331b620ca44178d9b0d860384184814b282259ecb3186bf121622c4139414b8a2214540298041014249343e787db0d162e1c310861d16f62e442db814b0a82430c1ab9480865307ec19480e09b631f6c3ee812b03a239da6cdc0df0d2228643458db506c602840298041249a043c6cb85150a22352c3ee87c70f9e1f6c61888d7041a019c01384530e661cf4417820707c61b0c5588d9b1ca23c04774967b1b8a228c43a81332cba0e346d84dc5ac920e341c58db19e8210bc7944d9b80a60104050924d021e286446b86910d1636d402e806700d6009c22984451b363914a088db110de240c23d85871b8619dc7824db191ae1a443458db51db6014c02080a1249a043c099965d071a3bdc2178efc9b37009c222868d0d7e598c66089051b363b942028c269b37009c01f868b0d1a08bc34b883b031637126a5c7dd0f8e1f3c3ed8c311432235c02e8027007e1cf4345868d1e163bc474f8e791efe3e8c11784450d2e1afcb318b951b8a24140fd883b07c6062c6a5436389760d8a6cbc0a100a6010492687db0fba050c095810f03a22ab25fed6a5028d2faebe28144955b050c033806b004e14542888e4f1efa051c22296a4943303cc07a87db0fba4c045568f1900a60284020924d1432050c78e81bf15ab07440954a1980a60104050924d15aa399450b8e8914322fac0538871111e084a5f5ce65142e1f743e387cf0fb614546188053008202849268ad5025a009c22992f11e3a13cc33586169433399428a8a170fba1f1c3e787db1862191c78e899b89e6185a29cc283052a0a5c14885391e1d0eee345868d077514fe079821888eb03b4053943b2d19091e0899644839f12649494139893a4a4a036d2230271009e013971f004e3dbc50c824700da) (q (ReplayFast.packedGroup 6 0x12c7f2804f20aa41bc288907300be1d9417d875f0ec6414c030907b05ca0bcc5794061853e12c4366870a80bf012c7f2800d0e621ca473d8e79290213e483b405d895a12ac83984df20d5016e0258fe5009e41541999069064a415c184805b0012001c02e805f00c6018417691f720a60bd4167835120ce0bf41a786eb117e0e344439025037241241e3818c86a30ffc17ac04f20aa0bb48fb905300963f94192905705ea0b541698faf20ce075483b42f585ea0bb40258fe5009e4154199800d0e5241bc4ff8a0306a2282c41787f7140a434c36e907a86a3013c02890b085eb013c82a82ed23ee414c0258fe5064a415c184800d0e5e001c02e80611cf639e43c497350eba52047d782d506a10bb6027905500963f941929057001a1cbc8378e7b1cf21b3483d82ed2e6a1d743ad90cf2902414c7d782d513fa0bce34b82f1a0d612acc7442eda0de013c82a86cd20f6012c7f2832520ae29bc3c682e78a2241ca006c04b1fca013c82a906f1cf639e4173832b047e0bb413c400b80b600340058009000e01741c6851b29510b96172878d20ad0bb6837804f20aa0bb4366907b00963f94290851120e60a6c82b87b30f1a29ba176d06f009e41541738e7b00963f9473c990b06550b9e0258fe5009e41548378e7b1cf20cbc19542e5809e41540258fe51cf239ec83782e5325a0caa172c789009e41540258fe5064a0a6c07e836b05ca10ec82f42e585ee3ebc0258fe5059e001c02e8061295641bc0058e7b1cf20b3c178832b05ce0b9417642f1859e0bd417882eda0ce414c1c3824c85c75264b2e41bd8f1a129c9b0417985264a4204fc7532a55005604e8015013e39840e58e7681b73c740748e36813f005404e809f0386074476740b7975e0fa45ea409f802a027404f81b5037e3b3a04fc015013a019c01384530fb61f7434586910256036c04f8e3f1c42044407580e91d863ab46da8363302e3a949a88ea9016e075475b838d02665264b2440b7813a3b3a04fc7db0fba04ac05b801500ce1a2c3488181039607240bc80eb01d23e1c33c84b90bc6160c78e8db51cb23d4404f8eee82f3072c06d8e36816f00540bc82e305da072c71b87dd002a05e417181bd05da07243ed873b0396182c3e386910d1636d48fe80eb1f0e3e4c34880150d1636d405a95c318660d8c72c802708a61a2c2bc80b71f023d04774967b2c1902de08880b685db027403380271d9238fc7108579022203ac09a8ec310de570c619887b298e3b020dec6910d1636d401384530f8e02743ee81b5037a3b2471f8ea51c423adc1d68579071a03ac6428ec306c64d42171c691002a1a2c6da809d00ce1f6c3ee80db025606d4aac41798fb6005405a809d0fba05e47568ec91c7e03a407b81111c423b0c28880db2b863b04095819f016f163405b4179802a1cec3ed87dd039606d4305812b01b605e41768e350b1a0b8a176c58301d603a478c8f1b1866163478b417982f20b8c0748f1c85c7389c71882e31b7905e63ed8015016a1f3c23c85bd1e3a03a470f81111c6a03dc05b40db80821a4434791fa816f019c013868b0af253ec6bd8d770ea6204492497bc802b0274033802708a61cf439580db01de05e417695c31866005478b8ead1cca3c6c2c68f1d038e073472392f106060444a7d80b717cd005617980db01ca027400a88d70872388200ac2f305da0d8c0bc95c318660274033806b00d2009c1ab84391d923aa4b6f8ec1088a163423f96a912160054b28435785e6027421c8e6085e70bb41b181792b8630cc04e9817087e3ac43468ec91dae5b7c4008d1885db0bb406d417981b605e4176c0f1013a3b0c077843f1e3105e61ab80db01de0394713851105da060425c817905e50d5e21f82ec85e71f3c3ed85150b82178a176c0db01de039404e8e211d5a1454288809d06c6235cb6f8ed71d82014c73084b901c6009c22987cf0fb61a2c3468ed30b82164c6d78acd275e4b04150984302fa430a0bcc0db013a05e417686790cd63b3a176c0f1013a19ec76141798f9e1f6c0bc86290b7505e606d809d02f20bb41ab83e305e639843398e7687c73b243398f9286af009c229873b0e5619c428142f38c8e03bc072809d00ce01ac013868b0d1a19f47108ead1d820d8c46b84450b1a5b7c23f8d5d1b5e240c22f892d0bad0bb60bc80db01e20274399873b1d863e1c32e852482f3191c06d80e501e20274035802708a61cec395868d0d1e30ccb4d84ff1d8639c47198f831f1e147c7c5858b04420bcc74b8eff1ca615e4afc40db813a37e406d8e0d02f20d5c70780eb1be2088417643578cf20b8a176c0db1c1a05e41768647013a37e4035867b004e114c39d872b0a2213fc70c8df50f9e1f6c346868f1c2a16ec2c5969b1c3a0bcc6fb8eff2c7257e2179c58b004e1a2c08c95db16f6117c5ae42ed813a37e433382ec85c7570c6194179813a37e40bc81c71c2d05e606d8e0d02f238641718c3305d90b8e013845301b638340bc8e192b6258e46f982e31be90bb628f8e0f01d637c2171c5830222019ca4f417981b638346fa809d1bf201ac3e787db0c3205e42dd81812bc9064643d814682f337cc088802708a61f3c3ee87d50d1a1a3c3e3969b265a387425796391c2a162c17140db9bea036c6f9811102f2164c0138445032105e606d8df502f2383c07b8e011be6) (ReplayFast.packedGroup 6 0x14c5986b0804301040238021278e298a010c041008a011c01094e514c500864f882e507d619ec00f8021010209e4aa2897d00fa0d44531407d8082001401b807f00fa020404187890eda0d143c8869f0dae2bf457b978d08650b960208045008e1d1ca7282e48a37146c02046679fe60c3c851454f8e8613fa290c3452e71010651486eb006e1a845858041150e5b4401b801f0d42288c0208a87145226848ef93172845010601b86eb0d422c2c3a58a29003e288c3b6852100822ba42a78a090cce2a6c9a085332dad153e01b874b003e288c3b688e12e5e26a457d896f0f261e4429986d70cfa2a6a290c037003e288c1a183450a422822020c0370d42007c5118a2900fe01f402080470102020c2a78a9b0a82132433384ff14121d841f682b111c25cb457e454f8d4200dc021804107ea08b42a781d7157e5f3c57146a18d4229ca385c7d32ea91a864e586eb008a011c0408083082a20ccc0197f90f861c3c35886a114c629ac5338a488dd720c401b8a768d432a9c573443388661b9436d8afe8d3f011402397f70d621d1cba5467d808a011cb21467387d24c5226ec3ff2f0d00de33980370cf64c4451d4037803e283433984dd006e1d2c0228047147629244f88405262a5ca43b283e514525394002983d14c60db4c518a728ce7007c1fa8673138a010c020819911ed19ce01b84dd0cce146c4f883450ed6011402386730ec262cc3574673806e28a4b978a628ccf010402282bf07e655da26ec0370ed619cc33d86670806292452089cb09ba27c48f391d92f9e295a26ed341135225bc45b851b14521d2c02382b1068a0fb43c982df09ba137c1fa8f3b0e4d19ee00f8a0c8ce7007c5068a3b080a199e5208037268226848d793f714e517661ff82fc8aef1fc42bb4037806e29222c7c7f10c3e17922bbc61f104100de536801f008201145068a730ee61fa401b8823080a272c51d896d0a3627c4514981b14820d2c531875b32b25fda01bc041008e26cc4229341006d153e0218041045a18440f0452187f25e1a28dc005260d0d2e22f82c485e716a42f142ed8ed61e42162c8e125de46ea02ec04d1ee500dec058a40803f292400f805d0eb20bb453987e9061200dc4de82c514760facc2c89a9134e256c45b89590a9e0bcc28d8a41303629b43b586e52a7a2014923816f0695146e4ad835b11b24d7c52786d7285629aa179c54f12b20acc3f4836f04964c841da857700ca64fa162c01f00ba29cc020804727f628a4470824b13522dc44ad8a41284e1b94c058a6c803f298c290851b1342477c4d3895900ba0b3c1768a730fd20b144f582b3149228a41b783d3030e272c00f86d7100648bcc22401f80ba0b141598521059e27ac28d89a123be29cc1768a2906de0f4c0c3801f14d646bc02280470d621abc3e4872f0eb629b4c4c86190c1a295c6e982f2858b011402382c50d621f2c9018a3a858b146c4d3895905da29cc3f486d710060b142e38a48858b146c4d3895914e60bb43f486d71006170c4d091af135225bc00f805d0eb201fc0108a3b14d6293c162840b0f021be43fc8a6d0ed61e44c4c951f06861864b50833d243616e44b092b68a43146c4d38959135225bc02e875905da29cc3f48045008e0df40028a6329ca1ac43ad86d7100a200c0b78037149226f453685cf0ed60d2c3c8451ba35a017200fc05d0eb248dc02e8759102229cc00f8a63008a011c36b86dd0d5e0d463ad8a6c803f269c4ac89a912ca0bb4539926708064a7c30c807d010201fc04186b523ea1fa400f880312f2170c23c8587149e16e4178815080bb292402e835113e1017628d83e500ba27c228dca730082011428d89f505764c141ac8a830602204c3b28763135229f4bdb8a808a370bb453987e9008201144f882bb260a01741ac8a6d07f60c044098a290ec626a44d3836f14c6256c2bb45018ed61d2c2f244f989864e1a277c04d269911ee125991c88671b7457544218eb61aca1f1c2d721c90d5e2e487ed100d0d461f9805c869f1d5c9b24333a1320e3485742ed85da29da17ac7f527950bc606f94b32e390bb6539883114da2924c7a82ed134e62a2176ca4912b20bc43c2841331ee29ac1768a4e85e750ac52742f18fd61b7497e42eda9c61fd4c3142e58ea21d644fd4063812a0394508949280c329744c8405fb08a655202ec3592f0d016e3a59268801b013c025906f20aa3f94006805b00be3ebc031805d0eba1d84867806120a641ec173905705aa280c4fe82e50d2e41cc277906a85cf03f4c25405d801a41bc02e875b05e20b9c839804f20aa018c006805d0eb6433c829805f1f5e137c4fc8a8f05aa1a5c82b87a320f50b9e027905500c6003402e875b219e414c02f8faf20de12b43d487a131d2415c83d906b05aa1a5c4fe405d80963f9483782e700be3ebc83782ed20f60b94549805d05e50bb6176806300be3ebc02d800d00963f940279055053e1a7c350906b20a6137c4fc82d520ae03f41b542f380be3ebc8378a9309be528483542ed80c6017c7d7804f20aa41bc867806120a641ec1728af315261a5c02e98e920d5018e02f8faf001a013c82a906f0eca1d7c3b1806120f6018c256805d20e60b945494063801a1d8c3b2804b1fca41bcc74906b05ce41bc0279055001a1d7c3b1806120f61d9402f8faf05ca137c549405f801a))) (q (ReplayFast.packedGroup 6 0x1de4ac34f3d86ea0982797c2932a85258e3c391d48b0b1fb44b18959283a1b042c28802834f0dec0d383dc9e571034bf04f29a07a0e2c87b4f1b8eda25ca78cc55f0986117ca1e947d1e322574324891309c1313662680cc9e33117c9a2943c9e2f16842f04f0b87fe075a781c08d27a93c063a6853331fd2ec65d883eb18e111ce1b79424889b12dc22684729dff0e9c1ba8278917f22fcb324efd82c6176c975807e9dcf03c4b464ee58fd218744104ebd87c253fc3ee837b1b8927561f489d49d3f03d4403880312da4b1238ec71d0e3662320a9d68b3006054a0c7c119031d37860d28de096fb5d545be4e9b9d0618749c94e918c3a3a0c41288271282472a5f5c03b02ca03cc42141bd852a06f2008c28729b2219c069800f00222faa744c1190b16051a741c9b913561874a1743838d060e341c1976d0d3939e60b796549cdf4c64b0c98109ccb130cab093409cbf15f4403812d07620ea272bc5cb2fa1394e05280cc9ca30b0406181972639393e36591f69c77032ca0c939e9c73132c2284e358ec2203c3a2921305965e7c01a4e33807200f401f803b20623eac27a902c9c4b00f401d8e249c3f1d4470f930e85b70b6c4d44e2f86f62baa464d8c52df91bde37b8947119126b649189ac9c5300f401d83e931290b6e45b82da9c4f0e4c98582e09c4b248c46697b10f7e0e4a70fd2ef1c3d24962af97b1124a2444711c039007e1d5ca1c4e1f807a00fc34e4e0f8abe5ec49c598a89c1b22dc4d4926e949f0c4c5274e0381e63dd200fc01f27fd2ac600f8ab09beb007c8614df3803e4ee26f8c01f2679079600f81e49633007c58c421b803e086a696c01f1a59311e00f8c469bc3007cba74dcf803e645a6e6c01f31a5371600f940c9b7b007cc004257803e095a1e8c01f07a136ce00f91c69b63007c9254571803e15c26d7c01f3105366e00f97e289af007c26b448f803e123a27bc01f09ed366600f97629b2f007cb9e4d8d803e49626bbc01f2ae1357600f92c69aaf007c9594d4b803e5c5a651c01f2dcd321600f92c098a3007c9c64bfd803e46a25fbc01f2b352ebe00f91ea9723007ca8a49a3803e268a5b8c01f23b52dbe00f93289617007c9924aff803e4caa57ec01f264d0d8600f836095f7007c965498b803e262a57bc01f257d2bae00f926a95d3007c92a4ae7803e4932384c01f0e112b8e00f920c959b007c9084abf803e47fa01ac01f0069024600f809090531dcc414456185a61582556c2d705a63ee2553cc2b080a331254dc01f0fb20dec1bc82bf28192a4e00f84b925612a1e3238de09507129497b41cf80a2073a540d653004d1186200846090930fa44244a7d8fbe355a53bc71929a920a63f8882894471874a18422f809e08ba46dc741144502be05788da8b8318fc2e04a73901e4a6a2b0c2850ac129be3a9992494db1d4c96e4a6b87ce5742532c7532ed5298e30f93a6804305740104a5d822635ca52bc4972d3d010e2578042865303f419442e7864a0b9a005c2d90015293e07396408adb15b4c5344698eba11a2524c00527a5290600293b694770014a8b43a7800a0e9a1d6c00507590ea600283a88fcb00143f2400d809a0032351c0050d4522ce1f9973e90831274459422f845e2102514c7612569288e398938094331fe45324a13800a47f2508d84531d52836200977e94131fa4b9d49fd807e59ca4fdcca3004d27e622494b693eb18749ce49f1803e12f415492ca93d75c9432692d880430444099401389be5bd442d80bb000e004c01049db803e0bbc6da80a32ef606fc1e841cf81ea073a4ecc4df0cf9275642291bf06de543c38c83cc93970d645f749c580a6016429389e9138a19144ed89d700b2014c26985290ef223dc4f049c593d2014c02c85270c3247144e289d313b224e4945929f1042277c3b387f92f8d271602c8053099214a43bf91c513d2276c4ec89df13aa1fbcc9849bd89be43321e7c3e9079d25b60b6816b100d25864c7952f136123dec54923b3271236e00f82c92dc52366090954d26f522fe186828729b10eae00283aa913b05ac04d80e72a120f1c4469295110e000c0c648998b4a4f7240fd2d50621207640e98451a1617145c0481d96de2dac2e48b728f470b5c93a47a1803e5a1a191c0fd26f613241914785807236ca123c0e7048d1e0634b857919091bae222849708c9101e01c80f1109905160a29791080d1b5604480870e1d170600f87870ff2124436a990117ee09dc9359329029e1702350c7e90fde373a34fc4b91ed919f6076968c8cf71fb42e4953c8a370c4c187911489bb3ffc7fc830d201d10ce3af830305fa1ce4121926286a31d3c158834505b90d1e6cc8755059e0f0c1a394271202269c9f743479b321d5416783c315824fbc1f382b306de092c3aa89a9134e26844ad88b7119a477c8dd82dd00ca4d641c983d309460a4c0b38d8c85cb058c0b0914e83c700f4a1f40d5800a0ddc1d64083b08a37ac2e28d3c810305cc09081e302a101fe0b1814680fb007c1a3939e808f007c02a92ec808b03ac06a40438b52563c018849280834d6cbad4037807203b4b3b4021807e137c24f9384803f008401b801f14e629dc506804113e20fc44188a6c8083010421d84dc8083010402180452605008628d801f0042284c023804115024f1c4fa804529ca1d6c54183450eda) (q (ReplayFast.packedGroup 6 0xa0cac991009ecf0a3c14b90e69ec30b4c5e44467807a1a5c25184669e8f068401a4ee7809a3b9a79ac05705360242199c33307120e2c84d4f2d8852104ca5a83a49dcf012c7ef4ed985220a2c86f4de5815207d40d846e9812a5c9236fc6f10dd21b7c6f24ed580a6403a00ec01d01993b2e12c83bd07493b1676280ed01ea3ef2762cfb101e2429a75fcaeb23c11e5e3cb8fe901ca3ec275cceb91d7e03c40758fa49d7f3ecc0728fea9d7303b407a80e71f5104e689b813922653ace89e864d22693a9e02980f901213a86a3494651ff51e5e07680e71f4d1e563cb87130f291b163a586c49d331dacc6e904932953a06a37930e9cf703a47f544f189e259a2739c4992329398e02c84ab0121396e8cf864f2345030616a80c09cab057c45f4e4180963f8270dc2d51f71384607480ef1f4937eec12888c9ae720dc2f484292d15323631e85e880bb12a402e4b85af4a0342577c15f02da408a444c16502225a0a09cc051027101b60b2806c90ff04840aa47418952585239ac415106d19f6966800701710bce2d8815883231d749bf4147901a191c8858191028e0bcc325864d1ec23e1472a81d1037612bc0be86170bc6384474c84db0b0616a433e8e7310b6046443f95ca85e7051c0c8910b0c8e3e3472d864f1f3212bca6841478322442c323814705e63e3432795e71f310bce323864b0c9a579c7c241478322051c79a864d1e59051e0c88647028e0bcc3268f610e8207540e087348e8304b4406880b0fb23d1c1d483890e591cd63268e1101da20343238f611d321cd4577968c8e6b059496d42f3828e06443238f8d0c9e17847cc414783220594885858305e63e3407a864f1f323e7c2d48e7b0222051c7ab83892d05051e088816503aa070470d8ea1012e051c444887d259a21c44ec8ee7262604d2179c583101a191c325864d1ec23e142d48e7320d650cc43e8389259a3d1c0ea81c11c223a6430b80ed2d6d06468858741101a202c3ec86471d8a3b547658ed105e6064407880f71bf63abc0df81d103aa10ec7408e411d720ea47598a5d071221bc43d872d0b0616a44c08e628e5b32345c242f3895e056c39682f31cc51cb60ae94d11c810646257819123e2398a0c8cd73095e3b143968191094e5c3c76c4191809a1cd472081d10376178c6fd8e810b0653bc08c81908e6b013401d884310f662842f1472d9ae6060c0be8eb31c820134762880b0e6a1cb441b8f670f66511401d837d07160e247538eb903aa07041ff8dfb1d023fe48ed8ebe9ecf10d47b38eb89ae712bc40585eb03063acc14982971d5e35cc76c51f18b5247ae0bb85e89ec319347c44d738f5a20da3a0c741101a202c3238d73043e2de26b9c7411ec2191c8fa91f123d63e6426d8f9f036e071c0e581cd1d42396c70d946d022603c404b80bb10b621cc6b9843d1e6947d67cf880d0e7e1cb430b81cb09fd47c60c09692a3d7203432386171f3e19247ca4f678712220a3a0c21f085a1d044058b4e8e831cfc39a852508f24ea48f58f6723e210143a0826921622d223a0c7410e6a2c8421f8338a3e3203c59d51eb8c3a20345a151e7880a30827b0c21f1ec23a640db8f889ec3203c21684371ec23d1c1e38b3aa3b7127cb5551d58e561cec27f4ecb9daa192476551cb81e2210c96b9684a38f0c3c16b8062a2171cd439f8524873300141cc87e08d531aa423b510785de5dea871d0e3224a0a3487650e3851e0a4c8715101a20e440414a82872215440688391010516449a883c289052e0a4c88351bfa1420a2485a46eba9a61baa8ddc16b271135be14b97d298df1634a63852d0901305643d94c6864b0c9414d827891db31bc64b8405182921debd983c710ee23b41f7488382ba220c6b751a9a7e600d2543c55f150d29f61bd8a7c9dcb0e24a2245f78c3a17dc7724b1987ba0f7c58c87d30e725f1a58cd28723b22c62717c40b274229ccabe8e2e80230c3c008401782c6005a009c49f00253c6e15a8f1a8e3b1c74c15512d8ea2557a88ac4b30ab14026073900892fb2ba4909417f82fe04243d0497585761a2c3b187448f7714cc261879312fa496c3dd89749beb014c6fa50f7893259fa872c23b04bd432e39a873f0a51430eb93886d08f9428e01d95fea1331a94b38844d0fc141ce253853aa0df125c22280bd08fa2434430432784720c9c02b84b70d4a433cc5b8ae92ce941ae08895caa0bf06042f15057811662b264ec78719393d7e7af8bbca0ab0dbc6355053811e15625f9d0530c3a187c5f950539802186c5fd50498fde1fc4678502d880a3362812cd3f0c36351a6e7d7491b9d088e1118184a01f03f40484b7996ee2de45c94ff98d4a549a7f9c4c90efe14a27f2c40518393dfe02b829f0121327606f936a847b08f413241f983f2191264ccaad1efd2f9e2b1855f17cd15162a585450121323e397872900a601642974c8d991e187430f8c8c991f32643108c8e970b327c64e861b192d2de65bc8b849f7744b41f1c3e305a60b647e043e387c63eea7e5c2d91f731a5c5e44fab8112023c1b54f7fa1e20b547e54b8f81be565a1a3cc8b17e20d1c6994b7796ee2e3c30d8b8296ef187c30e8b769eef07bc0eb4f73871a1e027afcf5f17a134366868cbd080a308a7b6cf6d16753dbe6098ba707ce30627b6c405169d3da634b84a328b93d7e2028ba69ebb) (ReplayFast.packedGroup 6 0x5cd420f4b1796262cbc1f68b1696270fa41f58b12a5d745ec8ba864f218d2f6e3a3942d17b631a2968c7790a524b4423c86d721621ecc134873106750ab6220832d05594b763f4951110094b6e82790d10b1a435a8eec76b23b9360eba380b103b516562ca8d830b9217146d252d597f20fac041431985860c628cec84530b10cd63bc84d3101a150c3ae84fb2fe20cd469342e5a0ba0b9482750bda2d242f4325916ca2c745a485e864f22c5155e2ab919d0c9619348cc4557a1ae436c32490d48aa3155c2a88090a29b1e648a652cb84760a84a014f6985223da27ebc64f1fad4b1e406819f074607828ced19d0c9e4682946c80d25194b1630c8b77033207740ed9581040a52043af8a9b26dd4b0e0738fe8a11b1e9c7295035a11a423c80d903520e942360b6864f211a3fa480c514d8f4a041472950fba07e45341c590fa94731e6451c526d8ebe49b2774c64d2301119e013846713fa3ba2960c55702194afe822913d22a6436c8c396ed28a11dd63fc8774a5730e2c16a8baca56f103410352b5804e114c065915e8e3b18742af871c94731e943a240b19472403c09080b09d673acc85552b3b1b2514294dc75925354ac625e84b90f654a6e159831ea53318cca408fc18ef214ba7dfc0f301da3f023bdc77b215603bc7da477b81e603b47df4275866e1dec13b827526d54a460be981c89fb12d427e5287804e128c24b8f8088eb137c23a47018e0250aa93ac259012126ee19d841e91d323a44dd437780a60164293437586ea0ddc1668dc4a4d71de4cb15263a5164a7a92fc54d012149663ae9828a4ab122c3194d439ab62522692c36f18bd31c66928bd71a860d2c63852538ea22f22691cd230b7e330273ec02708a6580c76b8f8f1c3a5ae473e524d935e185a925c499049d430e24c90c29aa7342c1b98d5293d7026c4f55249888a125c23f52438c9a084291dcaeb2f31489e8dc8616a44b240c23f5205911e4812911c1192b95486e264860e93bb279c53089dc95371f7454d521781ce0842009c0f1002527ae07a89ea90c705944314a838c9e2a0a060c0ef01813a063a88e80a0ab41546634e8982da3a224e5c3ff13950a1614294969b8707bcc9e40ab8156370a7b8cf71076d3d9e1498f669cf703cc73d4ecb87f63b2a577c16515dd484e25996c2a4230a14b8048d9899661b2319c7790c651a7e0f788d88adb19dc34f44d189a215b220dc7bf08352b263a98ac8a41b1db49f84d9b805e366a09bc03b026d1e160768784837b03dc0de486381da218a6e8c7691ba136f63fc8dbc8ae320342b844d7800a135a6abc7431aad44d607980f5226941b6028906c9fff108c4174fa5b0de205a28dc7971f7e3ffc28d90aa9f0b3e147d240038006572a905c88d230d04a6a82823f0251063e04d818ea0673fbca488fb49bb31e1c819495781ce03cc7ff469b92ae1a6a6e1c32f242d369e5538d209acf4e3cb8690cf2a3532966d38dc326663762274cd6719490cd62298027066a0cc427442eda482490c17647298e521cc419c500181e6039c800505d82d6057c82e4fa78f2e407489e8fdd22a6436c0b58fa6a07706640d28644a06b057c7f44e1185423842818d03b206a0e1c81849bd937a3ed21dcc03b0771480e08494c2a3ff54343c94e119e7a099a6b5c0ff26f532966528d6a97b70fb45ed47979c221e5a8fec4c3008113f625c84fca3f7328c1d646a78c2a1782300d0e50d4e1d122bac6010ae947e61ff81e0a3ef08fc13c4b298ed21db459451f58f8e1f743ed8afea3e354b47104e1181e638427d8c76506051cde39487369d433a847d8511185124442897c07b00ee17a269bc51d1a6d441614992948a3702545c244dd8a361374882912ea3b7134c2648616a353058400840a3814603322a7c7310a9d467e2fe8616a32b459c0e891d4a0db013483651678e561cec27d515f8e561cec2814f3d9e7a0ea289bd57d034e46a279ecf3d0749441618a91049fc31f743ed8fe0a2670af4384512799460ea2760c68d1da63b0473096df0b2633c2720c04d1c8143861ba83aa9f5305dc43f4fa59f4a3ea48708291224d442e0c183c0a1e3023ca7050ef85523b5228dc51b09b93dc6ad88f70860b05ac91342f78e561cf418242e985d20bdc3a250eb8e561cf418150e78e5e4f8286fc72930ed359e37286dd1acd41be01396df1c423b0c760906f1bf1429e11d8264a1372bac29442fb87d62eda175c2fb05d541ae87891670d2e457a819c33d0e8614a2817c3e9162d2f6e1f48bdaa05300ec813c16525290cce199902720520e1c8154feba05e3fac81b838b21e140be7f58389070e40ba7f5d0eb20660e348a14a3980563faa513ca391c52289a7d9c3ff08813e36b4c94bb1f19323625c8c8c9d8b3b147d94e4180a23902606c6e518193e967d48fa4a0471e24346870726113b160798ec49f673b1407b80ef1f65403e0169780a0131b643728d189c034d44a9d8bc8973f009c17e8e011e263c847e58edc972b2e7c5cc86dd17293fee3219618973f1b945cf4feb805e06c27f4c09b17093f860958ae69fbf149c26884929f7b03d4bea4ea181e63a827dcc0f520113ec673d8ea08f5f03cc3d7414982be05241074e7b81ee39ea7d4c295051a0a4c7c290ee9f4f025490f97cb111e0d14ad64fa59f0a3d9a058c0b100693e3634887e09f0b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19140fb81f3032a065c0dc977b0146516475080870f32017441b487389ba3dba02ecea128b24bac3bc8bf905a621cc02e8b8f305a434c3d9405d80ba0cd4b2c8313006a08e47fb48739d4251649758dd90a52017419a8aeb04720c4c7fb4799a1ae406c577820f062637ea37bc2c30f0e0cf212dc645032a07e412d843b03f255cc41b425b8882096c41b450982da057c83a43d185ca3ae4107888d25ae0f44327907129ba40621e8cfdb2d0a406a0cfd221282d003641b806106ca00342ab94590c8a07e40ca81f303ee1de4a0d92eb1d425bdc02e819f21a614a20cfd4cd04722baa02ec4dd066a435c83a8e55223100362a183650ebe0184006819f217a10a41e8805d101e067415f957d1b8901760dc842909f61eac3cc83650ebe1424259952524265a54bb08d41201e64047e088891b4e370c8d3913d21b6468482285cb20ee0a54079805c87a3078408f83d08a131eac1b28789059e06e406385091112151c1de83bf012114268d3913d21b646848c69045052a05b407984a9007e15e41aa92e1118600244398134833f0d943af82cf00c2191428a81f90a12144c61f819528360f443d5819f05fe31ec26e833521ae468c89c907502be3b649fc419fa96a0bac26e83351f290036030957303f200340cc92c5033d0036030957303f242f43d583650f120b3c00686931a8222244dc9153234e44f486d91a128a20a4c25486f69113262c39683e920490036030957303f242f43cc87ab06ca1d7c3c482cf300a00340ca81f503e22a140dc8a0d13761654812856121ae410483a83e911112a161b2875f03c225c418182bd2f5604fc12c854724bd28361b28789059e06e406382231376262c2a39275141926ee89e90db01e64afa006cb7722a63e7c8d3913d21b646848c6816b0526360c07984a9007e003497049b9a2a6469c40091a0931734d41f4872c89f713ec8c0479f8966140a305c78712e91826ac082028c0741244104581963e0fac5ad4573a8b215cc16b8fd71f6915d624e918e8ae73f6c16b9457215115c672d90dc8ac3158407980e71ff9158685480e91fd914668e4882089f745ec32590c687a30784a7482fc879f33a42e28cf686eb0414051433b82c2413219ac3350b96171462443359882172461b406180c220da198cf033172414c1e0432d9f56537a18cd13f223e407c008907880c33144030423b94960b3412083a6833f20748d041298fd2172cc6d40ab896612b4228406180c21d7411d97f1099e4f042ab80c901560cb43ae97f101924f0426784cd09f620340cf819b03721de4094835f063249645fb83d1096e64346938f3d077e3a9a055c23b0aae01843ae97f101924f0426780ab065b36bc3ae97f1099a203430481288157018411d93c122c61d74bf880c90aae133c26684fb101a067c0cd81b90ef25b94094835f063249645fb83d11ff212dc19a8d27088202acb3786b516260dd4041911921fa44e4820838d0ac104a6b7287790eba13ecb0c80a5059a236c6938519242a562437c81290f865afa11dc54300c106f61f583ed18d9018603081dd03b608ec0de42ad8eb2494a052c745014a292a0ded163101a134c3bc8609037a5204198832d08524bac15695970ae10cb64068779037a0cc426994810a525a5430585730fbe18242ab861922c611041968403074e0504974808517b6394a198c36921190cb630587c908820cb43cf8571083d0cb6c3887b3219e1cc44dd423b80c20774406914d037b1de4269875f131501860cd819f00c208ec2ab91630aea180c3bc89b9037a10ec21483bd25d60ab4198833b0e8e1e7cacb832d2902147c0f084bf025a114c1ba8811134e248c96a858086eb2f041f58b5086771de44a887b305862fdc37f848d079e14a2198d36b0ff6520496342ad9ebe0fac7b68b22837b018411d819b0aae26e400287790c06067c2ba861922c6068c40682ad06120d7c220840324f20cc46e687470eb61e7c19d83750b2a23bc8cc90752272468c17283eb009a2a140de4375a092502a198c19b0806155c3bc8603033e15d430c8187101a0abc19882c30a522fdc24687fb0fc20db45a792d12092470466042ad8ef20ab43d3874506ea292c1d3433b9ace147c246833b04ee2fda4dcc19b0476458c0308b168e530fb481743cfa9020364c5a432dab2e1ca4a4080d9053a62d2156c41f088108ee030819f0476096e2a3854d161605ec90c83bd028108ee030832d0a9a2c2c2a3877909a61eac0cd819f101a04fc57b80910f4a28e4156823b04b6365c5fb952515e10cb626987ab2ae6100c2988061030e203459789b914720cb41618d970c321434b8683ce965f165497491689373066c20f40618336067c406875f06ca2cbc1d88c790aae458c30c85750c0649b4b9a8779057a1ecc5fb86d713725a5424684b12cde4f1c0308b4f0ede4b745a6410d818e043263ccb2f0a62066c0c3880d09a64a343bc854725da5cd415e84772d2a365c30c87ab1a8231ec3698c79169d31ee14e91f698f341241e78f6d183e30742e298da93730d943af87790f6614a42289619290625c2030ccc107d2321c63e8cab00c232421e7c9b9079e348c66080830fde636a4dcc9b9286e4a7c65549b9936626e44228847268231ec8e98c78a5db066c0cf84d3251a0af46cb8bf715e315d45784b2f86ca11040cd880d09a6) (ReplayFast.packedGroup 6 0x268c6bb42df8e9e0d1415882de95e30acc15a8ba891cb0ad420288e495df082c43f8208950b05d40924a83880a30a252ec7e919e928362e38598937b1fac178c7690dba5ee4360826908f20bc24ddc9310bb526e63f498208acb1a1c2b28988922b03ac48a946693171b7436249798e961dac40985e51352269c4b289590dba25e42c3880292eb556c40a49578ac6548a461c411291d22fe206940e91173ca48a441978412065c105488981d246a2439c03b279229723bdc02708a6475212fc2a304bd147628e877a90b31ec488a47a59a621724695477b9aa2172c6af47358e6a172c2e28c948e6b32042e48c888e0b03bc14986028e071c1438180908dff12ccbb046d381363daa301c2d710b21e8a2cad17921f245647e78fcb22e115ce25b8f7e864308fc19082cc8ac30d7cb79452d85ae5812291d0df2ded0bbe88382ef00565c2a28ec5c90b8a35620c7c0e5031e222ca33451b8a4603f43d38d3685d32034269913324d90a0608182e91ca5003e07680f51fa9003628d800d004e114c6f9800f0a3a007c0ed81dd0a5a15848b38bed18662b9c558813d002a0dd47a58eb71e8239ac1408e8e8a5b009c01f868d0d22031c0618ecf1f262b9c558809d02da128409d8e77103e59dc2c682831efa09f455f8262801f00346f9851b004e114c7a8851d003e076c0ee852d0ac22fb45738ab1027a22247ce851d004e114c8b385150322080c215800e8ac352047678f931d3a38dc04e816d1fd114b60618ecf1f262b9c558809d2b7a05b4107810f1cee30cc4468c151ef914765bc86451f39146e6f8800c8817203c20583592742110417e90e721be25d4b384517ab020812284cd8d075113ee6928cba801b0034604400fab4e143400744438f4e11021e8d0b722b62a0c8ac437586ea0fb45ec437598e60fac5d942e586de0c7a13ad189234a1a5c87f41f9b16e38420a2c163028901865088d86801f003c030414582de412a07cc56121523fb4859904d2352427a031c16b02be416a008c38917c50036008800d2b02076a02ec05d2035003e284800e80c341fc86b904f25b64344866811914ae14b403f4011801a01840ee8011217a018c215843b09f6081c5bb82e52126436c83b83c7023205147ba830901ce586480e4063801a07740088557020a076c03180a10a2e03e41038441015603840bd948105760ce45718547106d03e6008800d03ba018c050855700c2144428b850b01f21dec0fc9299106d07e6008842905ca003495b90bd03ba018416781f91da241fc86d90d7209e4b6c86882eb1112046424d83a7298e328c4408443293907e621480f3041e2234449887b118a07e4325914f28a21e2439a41f9a126468483b81f9232d03e65bb909321b61dec701907680c700340088061040a2ddc84990db2342407404d900100c5005e01f9294802300340ee80610c321914008820331c2145406e851f0a46147400b80f92ef620dc21d81db03221d741b387ad04ea1b4c1ba8bf90b2a0cd43b997bf0c050dd68cc90d720ea423c173c0f51ee909d619294b523e63bfc019964f241e11b4b5f40f985d203367c48ed10c9e3e5200bc01100c20034322820301ba077407c81db088205ec00b80cd05ce20da00bc061001a0044322820331c2145428f852308824bac0ee80f903b620dc0bd96f704ea521437f839f092a4f6ca2c837521aa435c82792db21a2425c07b801686eb44d41ba864f02da41c445f911686eb41d4701908e85cf06446c9925884eb2db4b7b401180c21914006820108220b9c214842b28b23a84172903520fe435486b904f216a3fbc25282930022519c8508867296a5c0c01e909c801f255c107888d25ae21ec13a8b8528ce003c847908b298e411a173c00d00c21434322820108061864214842b106e0b9429887ab05ce41fc86b8655209e42d47f792db21ba211cc7e88011d063702173ce4112ae083c446889125ae21ec13a8b8528ce0004840908f2df2425213acfe720363f8c80a81f98232531a02ed0190c9e3fba006c05d001a07e212dcd35204907e60558556832f05d443f400d80ba00340308db70c8a07dc0f98195032e07e481d81b9019202ac41b84c90ef206442948d27133200d412d84c90ef214a40c89163088249646c986cd04ea0efc439425b88760614264877903220d9c73185288157150c41b405d801a018402e90bd0aae0dd40f0811f0ae6096c0cc81a116ee0b9c07f850b01c2102c9b38e2f2afa1f7c3d2803501561562173d0db234205b40768557203a146c04a82d72f961dec18487b10659096e02e800d0aae0dd42b981e1023e42f4030825b327637946e1851107a20b5c3bd87b105ce0bc4196477ba27a44e432590aa87a32fcc86d91a120ee465c076858d0291096e02e800d0aae0dd40f0811f217a018412d958107a1146e5f990db23424074076816d012a578410743d18ae6082c214842b05ca0f4416b851a8ae73f747ed864b1f690f463bd8bf321b6454c89e8fa72565096e5bb81b121b646847ee901d012603b4031c16d1709017600680610c8a40ec0fc819503e607dc12d805d1d72018c21d82e507a23b4485a90d51f6a40cc86b8fef1dce12944de80392d0a219c8e58d6f051e46fc2b883272139018e97591630ae62fe47af8fdb20360c24031479982be083a02ec06103f2003412d92eb22c6)) (q (ReplayFast.packedGroup 6 0xede0138ca91f1e397470e84751d4501b632380270fba1a2c346869103aa07441db96211b6a0eb441a843b2c162ed47cd8ed71cba02742bc806c876f185432d86472a6e20d43d79481076d1ebe72a81d11bca06fc0ea8dfb004e00fc39e872b059e030c17f8ae71fc2587408782631732368422081fb2c320c2446395430f5e013c77a4da183a207542148ddb06fa39347228da11c7e3a3e43b8eba9c8b009c01f95431636013c7224e4d9d6e2c6c7264b999caa37946fd8027007e2e64af895429c5b0a8c1d44247804e3adc7a58e4d1d1e38b42bc82469e8b009c01f809d2a85381e01384531d6e3d14703954f1c5a5bc47aa4f258ef6009c229868b0d1a553c7a08f5b09d235a25cccc9b118f37946fd868b204637644638eac96e7009c3458b6716e6117c5cc4e419c163902789ce191ea93bc610f8b169dc71f741d4962d0ef6009c2298f131c9a3b8c703954f25723c92509c0270fba1a2c3488db50386284c7778f731cb13866013868b1f4638647e58ef09ec31f3c3ea81ed03d647d275cceb920dd21369438f0f1b0621347524f41804e3b8c34b8f5a94571f74c2183ab2c1628aa794d2951e1f3c3c14b828b1ded3c3e79b82891e191e160138f5b1c0e3a3c251878493b3009c7a28e0713b23a3a776c0c51dd706fc7f04b358cd6489a519c4b90cd6537a518c6c30f9e1f6c30c872d0c3a358c00f8b348183387472e8ef31e1a030416b94ad2c45229e345868d1462229c5194ee78e7a1cac17f802708a61a2c7a88f1d1f423bbc9728f60860b009c01f8ecf060a3cc2723c027007e02745e9991125c2391a556c7dd0d160e9c5558b9f2452386c556878d1cf93926013803f1c913b7e16982d71bf93b66348868f0c2e2fdc0eb4ed1a9023dc271ec16502be38f275cc09d1b06005a757c02708a61f3c3ed87d50d161a443e393711f19392694a8bd382ca05ac7244017802e009a01bc02708a61cec39584ff2c6e3a5c01b83c705b20a3cae78bd29ce3380c46b839a806f37ec01b92291ce139d614482871e1d39c6738864f1ce9181e04e8eae826737ec013803f013a57a4b1b8e97022604cc43a88711146181c14796348c0f181c42541379d9238fc73f8dd9026d3abeaf48be32c6d04de516813691030274af492af2c6d078e69a8163002a3e4c7778fa11cee3df40f18881298d3aa675293512ac62f22213c11d0f9e1f6c02a95811a5e2bf428884269d2737f47498dfe9b870bdc013868b1b853a5e776864f1dd5386e013868b1c0e3b8c70d8f5a96471cec348868f0c2e467c5918bf69d071f3c3ed87dd0f8e185c31b8c309d03027475680ef1bf139ce8cf81bf0ef539ae01384530e761cac9264e678b62055a730c0272c22581474b4e5bac7a37e2151c02708a61cac34882a3280518ee31d95529cab027476180f71d593906013868b15122a8422f8aca9a6b34d40134e3184062c5a717c027007e212caa192cd1d8639fcb568df89c23009c2298eb72a9e381cae98e8e9b6f5c6cac04daf9d6e05b47a54aab9b5e51c41468ede82c72aac0b14ca19b6e32847644e0380a2012c7184dfb804e127c2508f829bcb587cb144dd9804e114cadb4dcd9f3a3e1c3268ece9b873a9475b8df91f963b5a6e0c7330e56639a6dbc16f02da3ac26d7d4711e1d058e76481631cc1232614682871db515663c388c885d701ec03a8558814b0bac0524caf9a160dcc6574d978bc2003240ec2031039363e35f8ace83ef07dc2b04b978e661cac5cb4d8d80f601e45d0484d9d520054013803f2b92213445896df0509360e6c18eb102c239826c1c15f02d6399a13cd4b521c209e26bfc5b32b0135de52590e1059935660b58d58972f16945cb4d67901a48226afc51f0b79308e6158c1f0b92308a6acc16102de41325cecb4d0fd22d3a5cbd2b123d52cde87e838b20810b0668e8b97173a2cdc5cb847b163900ae015802300520b046e24d519a16339c2e28cf4811f023404783c0954b34746bf8aa49a6f20b42204d35892e12847bc4d319d023092624d76518910cee25384a51ce505160a28063067642ca695c68d101a134ca204d27a1e2442a692c2fd2a960c0a691d0e5247e099a655cf6d164106a689b81a900690d4eb768352993747c47564c99852e444264ac297052243a2649d0771112447263ec7e918f9324632790b699131fac68d4c1582f62db25ecd161182a2f621ecc78907b24b847578ead147104ae1bd812a98fb1fbc68c4427884e16da552c3731b1d169e6858373154a2aa4364459d8b4e1672001c04d111a224443d8003109d31e663e8c792336128c8c14c3f80a2012c61f90131fea404457c901698fb129463e414582da0512643c2cd065531f624f84a7231531ee1458295220531e625084a9230931ce63991288b2b165464c8f5e98e74514831900b11124432636d07d0c9e421a624d5890b7931065ed9144965f40345979064987f014402590028d9312943644c37894a176a60ac64b0c9242e25edd039071643ca55bcc9b0c36324a55ac24b0eaa0b82463cab7156a231a5ecd1650c9e42fa3cac3430f292ece32888030a621b5ccaf48e9880a23a4c774ba98ac6186ca004b858b9265525bbc7e932692d6e36d8cc08d371d2434d4b2fa25622248874b2380a601647e041ab8c7206aa589c0b505bd29763f98d1a93471fc452e41ab8356) (q (ReplayFast.packedGroup 6 0x1a340278a0313fe654450240b38d161a3438387ab0e7a1cac0e883030d221a2c593868d0e0e1b5c0dd87dd016632841d38aab0426013c220883108061b0c4c188a7198227fcab58aec81671a34345872b0e7a07441818691164e06ec39d966f0962337c151821302c62ac46dc80b285471a443458b272fbe0eda109cdfb1d02009c01f884b1c5e4b349d28e5b2cae39820e0cab10a2a02ca099c73d0e560bfc01384530d163aa2060c1d30013002403687330e5603040998df303824ac418341c18e7a1cac0e58303030208342e186190fba1a2c346870704f60eb45cf8e1b06ea3b7c3298837087a253c646960b12de1dec5da8bb9175a3c045db40c1801201b409980c103822e5c109827b21d6030c775427b8fba1a2c3488e2d04c9084e004806d03822e5c395873301824ac40998df3004e114c109980b1db1084ead895c9002a4a1c0df82131b062aac7248eb71c7e39fc4398eb084271cf439582ff0fba0eb4ad895c9002a4a1c0c185e92d7618fcaf78b171d6e38f400b41c180120304099806d026e084c0368009106e04cc09b8183191a0704123ce7303ad0706004806d03821cf4395813305fe002403699571dda3b42109c2a321d6030c0df99571fc1070625c94da82670304036800903aa07043e787330fb61f743ea872b0f8e04cc3d98b970a2a2bfa099c423106e04ccb4586a682671ccc2f095570c2d03060368009011f12f49f18ba08013186403680091be6023c0db81cb1ec21cf43958303041a1f74345868d0d2210f41d482652c1611c40608b9f1c3610b409985310caa252c4a48845235e084c41886c3253e0bec66042138d166122099c471004e114c399873b0e561ecc27f8837176a185caab87351f350306348873d0e560c0c34587dd075209941dd8474811f0024036802708a6030409b808f037e602c591408f8e561ccc047806d0012030409b87b30a1a34d401384530f8e1f741d48f850d161a440eb84f3026652041328c3f2c16084c7648e3f1dae1e047524213813a3922099c06d0012030409b81d70e561ccc04787b309e6185c604850d1a6a1e2401384530f8e1f741d48f851bca1a2c167923101860ebc573839b021e1454c5e86310266009c01f84532b8e4bc472341379a6e20da060c08f1bca0024036802708a61ccc39e87dd0d161cac3468691026e06fc8cf8e7306063a0426d850d0a2a0a8c66f83ad173e386c214980b067a09ec64180c108ce2ed454083ed179104de0478de5001201b40eb8429026e14342798d3519be1c1412382a31bb60b3c1be961d2bde084c75b8e3f1d1e39fa123c7890e7a1cac17f94812576320c1098ead1cfe3aec3698e2084273794013803f013a4a5209bc06d0012023c0eb84290e661cf43ee872b0f6620dc09b83ad054648d406186171fc2555c31d413780da1cac399808f0f6620dc72a8dfb001237cc0eb84291bca009c01f873d1bb60bfc09b8eed018a53cc57395ef0672043c7fd82472be20dd41098851252a376209bc7cf3076185a099cec919360cd2047cde5001201b401384530fba0eec6fd8e551ce6023c1d495b92c162aac09b84710266581c74b82132c6e0b4c08992f1145a2142047c68b00da002421483bb1bca1f74348808f06fa0eb45938c09059e4e9410982c11ec5023e346868b011e59ba123ceb72c0e091a160c8770c0e39fa004c06d004e114c345869105aa07540e081cd1d020eac28683ff07fa10c41328e01001262fc01384530f8e3e142ca82c12b9207f470142c1804e114c3e38f850d161a341608595172a01447c04009804e114c21887c71f0a379430b85ed0b2a083c028800700122234b488e948e0b3a0c41b45959a6a39221d5c7cf0e661cac3d98e6b106e20b4c1d42d580da0eec6fd8e6b0bda17f40ea81cd10d23b146f28431155604dc16a8e5b04263a5c4408607071651d216acdeb155238ba109d5e91c7d01b6338866d045a18546fd8647004e1a2c346806d05aa074c0dd8df3042660d421d83ab1d8637e46e18e7f1dae137c997809709d20b3c96743ab994260d46fd86470fba027410c888f08564b344758e110b2a4cbc1d392291c62235c78783ab1c5d1656167962d1cc20df46fb8e09078e0fba296cdc3004e114c345954f1b5e3d04547878484270b540e98df3037601b430a86470d1654dc109852d1bf23adc73f90231d5a1c14758452d99421cf439583031caa37ec10c888f259a27642969847220238bc0278dff1dea1e8c742452d99421cac39987b30e7a0c0c72a8dfb004e114c34586910f8e48a41328f851cfa1ebc7178bb5155a0fa44fb42138e561ccca9b87b30e7a0c0c323802708a61a2cafa8b9f1c023c946ca865b106610a446396bb24520ce41be85950426223c966889f0a5a3a4a463c72b0e661ecc72a868b0d1a081c73e8b950f5f37ec34581631cfa38bc4fd8af2876f23245578edc85ab01b43ee82d51be6075c00f83b7306a10ec1d498432c5a20d458b8f24876f1cf43ee868b0e561a4418183b70752099423acb171dc50ede39587332a6e1ecc39e83030fba0a8c79283ad162d0b5621a82d48757009c345804f1e1a3bdc76d8af91e090b560e08de500da37ec323802708a61a2c3488e5507fa0ffc13284312a6e20d45558e011e8a0edc10c800725e258e444792cd017602e416a9566826f1f741d595a1026d) (ReplayFast.packedGroup 6 0x1f7400e882d10620f6c012802300f60bacb0486130c86613200ec017006e002400f800b00aa058c41b801d1b56467a00ec00900ae3634af78059250e015400a807700ea012403c807b004e00fc229873b0e7a075c2799295003a0b3c1ec40378012363403c81d51d5e10d402b8d8d25fe01540b18059250e00540248027007e114c39e868b0e560c0494a8e008017002400b8d8d00f2009c22987330e7a1f74345872b0d2201b400587b3012607440dd919507c20d9421d842b04c200da049c72b0e6600246c6800b0f6601b421d8a2a801701b40048017003e363402c928700ea015c024805300aa01e439e87dd106e002c416834107b6024c21d836b1e1e054c16781d11d71024e02a81631b1a0164943801500ae0124013803f0d1657bc94a902280db002400b801f1b1a10d41d5401f9b1a016402b80550f9e1f6c345868d1ac644bc7058ad3158e2b2c56786db2c765b7a00bc00900b201543e787db0c2a196c6b18d891c81002e7368d8d00b20154345868d15a22bd4580924510b9002600487cf003e01b43998017001607440e040178f62005a00fc00b038e007c005800900da009c01f84530f9e1f6c39e87dd0d161cac348868f0f8e3a040e981bb060630c40e08a2f04260304afa940304ca433c2208ca105060df409e8617006a2bf426d80930a224a1c2db839b109659f40bd884f259a224405d8ec10432192c70a40c18e7a1cac181868b02662e7c7898e1b1dbe2f240608d0b06e62fa2109c01f077607063ee87c70fb600243e7800b037630c4036877b0c2d05ee013803f1f463ccc3a08f968183009cb1d864b2c55007e0e8800b803e10fc005401f803e002c39e87dd0d161cac0608303038209ec5cf83ad02f6386a0e0c01f0e7a1cac060830300161f743458691164e0eb41dd843d1dc605ee6f98ef08183072c005401f839a002e060821300da0024005817b0f9e1ccc3ee86910d1e075c5fb801f0382610c1d4960b1b862f4c9e78dc305ee009c22988370ac20d7c3d8948d1906609caf88f451c0e28c470c4213886a002a0bdc7330e760d8cc4295688183002c0ea81bf02f61ec4036800900161a2c3488db503aa06fc060817b0382582c3ee87c70fb61f3c61883ad0e76185c2388eed2bda0be494c41c18876002a0bdc68b0d2236d4c1a87dd075a10ecb058bb51dae3974751809d17c5030603687dd0f8e1f6c00487cf037e30c40ea873d00161a2c3488db512d6185a00bd3cf106d002e013803f0e7a1a2c395801702f607041818e8104f604cc5cf8e1b1dbe2f2400584a30a72030434b87891bfa390c1aa8165118219f4ae3400b9dbe009c7798e5d1c3a36b4146800b02ca428c22e94a6838305ec00b800900da1f3c3ed873d0fba1f1c0e0827b037e48d461886168383005c3e381c10fba05ec004806d0f9e1ccc3ed872b037e30c4109960b0e7a1cac17f87dd0752009c229962f176a3c847ad8ef305460b4c4f641c18fba1f1c3ed80090f9e06fc618801700da1ccc39581c10427266c3d941c180121f3c0368733085220bc41b417b8e7600243ed9841002e01b40bd92590c2d05ee3e787331ffe20da00bc00900da1a4434783bb002e37cc0e081d717ee1f74348868b0e7a1cac1818b27075a075c34687070f12009c01f817b1dc6582c55583751062110451886c308063b4c78f8f8b07c6229c5e9849f2b8d070600b800900da1f3c3ed873d0fba1a2c34887c7037e30c40e08b27246a185a0e0c0170fba0eb400483bb02f6582c3ee87c70fb600243e781bf186201b430b84711dda6034af6417b8d161a34b3784b12bed005e1dd800900da1cec3ed98411cd50026004843f001205ec1b1850d250e39c40368213048e28bc0e881bb19421ec4160932f059e0d64382948d0382136c7878015131a005c6fc42c1801201b40bd8213048e07441b181d31b8602745178ca10a1a4a1c7388027007e605c7944247842600240bd83630a1a4a1c7389395308610d43d8960b176a3b5c79b8ef3013a0a3c72441c18e761cf40e0417b801210fc0bd8df3001201b40138453042660d40a981d103764654123960f265e04fc51d83610c2e2bf401384530c62147c2f084be848f009c229806d001205ec6f9821302a646540dd81d1306a10ac01b92270bc100de17b8dc30fba0e9c01b8f5b192a14b201bc3751cb600dc7b14153b06a091cc2193952c1610ac0138453304e06fc0a995b11ce20a8c5da835f291a320ccab80151c922132151cf5b1dae3cdc7798e5d1d4602745e9828f10e5054ec21960b004e114c34582a302a64e947b183c70c0e4d4463a42a38fba610c1d4960b08e1084e21d800882f710d40044153ac6e39fa09bc10b09723212059c1831be9002600481c701650306345868d179249146068c0a81670024036802708a61ccc39d872b037602cc51785e129a246549588617307e20da059c00903a23a04060873d0e560c0c0dd8df300da1a2c34880b302a6143469a817b194204dc3c4821304ca04f428a8afc84271cf43958303004e00fc229868b173e2aac70d8edf17924b84028925c82f701b400480c103a237cc0dd80b302a63a0434595f502662e7c6ca850d19be34d40dd81d1002e109c0b141538e661cac3d981370e561ccc3d9873d06061f3c34595f502f62e7c7928d951dbe20dc41682a30426058c08e81528547)))) (q (q (ReplayFast.packedGroup 6 0x62a44d38959135225bc3a5995532a23744bba97af009e0a1c29b81c0838b130c3a598a91cca4f944d441c182de1b220d8c769313505ee6558b9d2481058e3f4880482a70fa417241338ee6239206dc77311d103061bb923a813b042c42c409387e6102a047c75f153501f63358a2e80db1fa464440638fe22972030c16d00c500de27386fe804f4a2c49c897680471ee420d401f830635ca00ec74d0f75005e0b6881e802b108c7964013901e3af2005c61500f9002624d8c6e8007000c03d8077002a17ac0118003802a002c0048df10026000c0c087330e5617ac21f92b0802700240478fa10006009c229873b0e56004c0e185031c2e480c00f84df1f0d004e0048fa11baa000c0c0802708a61ccc39d868b1cb24f149f185eb0bc232a469684b90b063df48b38f87003e27ec299853500c2371c68e8167150e360431e86c28017000c004802708a6002c8af81c3006d002e0048f93002a000c0098fa1001607140d981c31d3a005c3c4843f0012385c7a88f1d0a72024a00bc0031952087cc228b728017005434680090d1637c40098fa1195e009c7c984a1007e1a0472c800b0af205a400e80171c2e137c7c387b11e3a14e4077806d1bae2ae46ce8d87286a21443f98115269101b621e8002802f00247c98e5902d2009c2bc800b1f421284001803f0d1606d40e48101002e3a74773811304f604d406188712c3a3c24c2d80db03ca10f40708461085a5cda009c0091f26000c013868b0d1a1c1c3c48013038a06cc0e18e9d1c2e025c04e8f8709be03c4b478861123a01b204ec0091ea21a3434587070f120d8c9158f1d0506024e077860280271b5c0048f93004e1a2c3468e590af205a40498e17077658847c38f1d09be004c6aa828d3239024e0048f93004e39642bc80030fba07247a8821f087a3cc41d48389166501b601384a10a7500de004802708a606440054017800600240e48a131ea10056116800380123b3c00b8003004600542c1912e802b363402c928700aa005402b80490012009c01f8e771e123df47d0815f0516111435f8025a44a210a00bc0091d9e027400b8003004e114c345868d0bc24f149f1858329363e846578025012234b425c8f7d1f0e3734028844532ae39dc0af806122ce00da030c051004e00247d084a3007e1a3434884df14ae385c481884304fa098a01bc02700123e842518ecf013a114c399868b0e561a4400f87b300c2500caf18037059e370470b95f5291a3c3c4c64061804e128c004803f08a64b94777846305224e0a01bc0090d163abcaf181e0804b009c004949b1f42128c01f815b02fa060c0bb8e591e6239dc088829709dd005e0138453001200dc26d80030d1a1a2c0128caf2b7e005c3488ecf1f2602740b6864b1f3a14347be805100c215e472c92b517da2b9c558810f027a09940f140618012009c65489fd0f620a5478e4037804a00dc00480030d1a1a2c0128caf1d9e3e4c325802700c2611422f93c31be23722030c0270012000c346868b004a32bcadf8ecf1f26192c7ce850d1efa1114028816d013a128c01f8ca90f623c7414a8073121a23cc23280610b0650d436d847e80c3009400480030d1a1a2c6578ecf1f26192cafc93391be2018201bc00900061a343458caf2b7e3b3c7c9864b1f3a14347be805102da027401384a3007e1f3c3ed801f003a13a428e87b10af261142de8f1d1cb23da414a92291dde0df4afa8304804b005c0048fa0802f002401384530d161a3438381910776000c00495bf1aa637ec346868b0d1e3b3c7c98f87013a05b400b969b09624a3c2c195692cde3c2473a85a6802f002401380031a160dcc7678f9302da3df400b85d7125a240cb5e40178006342c1b98009004e1a2c6c584551d9e3e4c0b68f7d2b2a137c70b8699142e4a7499c8d848007005c00180230e66016439d80530cbe14ba011ce6d1b1a016402b805500121a347d08f091efa1a646c74017a592000e00b86770005007e346868b09d235a49228d6c8007002400b86470d1a1a3c7678f87013a007c7d086612bee651c17c85831cee057c108815f004e127c04e868b0d1a224c001891b0dbe14f200fc02700123e1c24f809d0c8e00fc345868d0e0e12f43c4966f17423cc4141829f02d63c2402792f2802f20d400b401d8d161a34aee4017801600243238027007e1f3c3ed8ecf1f260274250816d002e199400e8c330a2212b42dd854b1c6e05c4048804b0506550a00ec0091f3a1a3434587071f423e4c3e787db0b6e3df42c38504802f0024346868b0e0e3e8441986c31d9e3e4c0b680270942002c323845322ce19fc4fd86191b6e39dc00b804d08f23d1436f828b2162378a00bc0090d1a1a2c3838fa10f9e1f6c2de86992bf5002e346868b0e0e00240138f931f4239642bc8ca88013002403d800b060e0024736800b1b1a016402b80790e7a1f74345872b0d1a1a4400b81c7039607340db83e1087e0c0c13083ad173e386c76f837514022fe4a2f400b8012005c03b807b0bd6002400b801f1b1a01649438055002a015c02480250046014c013803f1cda058c005801d08761ec478782eb106e5d9c21586130c8606c440e92951d91007601b800900aa058c6c68059250e005402b804900f2009c01f873d0d161cac34895ef003a07441818261252a370a00ec009002e00dc00f800b0e7a) (q (ReplayFast.packedGroup 6 0x17cc04b949103121c8426290090636614c1174349b1e61054bfc8833069109aec7984152ff220cc135834887f70fec6a093c726ba0ef48db4349984e30ac611995484d763cc20a98030fce1f0cbfc826b1a322f2c678874b0b922044aae89a72012248c4ac8d0f0ec65fa4671426b89de63cc20a87832ff2600c2d382b50eda190c3f387c310161a141358bcf0e9662a44d489a70e4e0d2446684c10dae40246898d4129ee31a4121834126b2087c1d88fb2869325944b786c11e021e3c23c834919ad09ae27798f3082a5fe413585a6869314c490d426b8dba1db43a599513152491ccaa804f061a09ac4d383490b92174cb948959149a39e4bd745a7998232e45c28cc485d319b41e4402b8ebe203401582e885f30fac5d542bb85760be22cec1330cfd144e14982970f21140e3ab91fc889b1a94226839886eb04741ba815489771bac09a439f873e55fa235c04f26d1109ea819466802f161c00b43e382be51aa1bac5ab0b3e09f2191c4bb1efd09ee0b289ea833f1fa48da400b87f2002c93e842b2af9002e93e83f917fa032c3b28229057e203ca458d5706ea002c213819903420c8c01a846b09fe140c2d381bb036e507c1f1840f033e1f242ce419f88d61d9428184ff09b60afc167880f0d562ebc268851302b62de493c8185033e3f347d78fad1dca3f1a0cfc27b033e3fc22d3c7df0b3b143c46c4427a4fa10ac8ec422986f606749b7400b87f2355c91e82bf12d649f415080cb00161854114873703ba11ac213459785620d1490642139352269c4b782128b2b1dfc932826124c247da2b0c6590791152e4c7893d124651f41c6932280d701ac108453986265f6a13dc27b09b6524213dc27b146514de3a58b212e522cb2258c29b096114d65d883ed07d22f5a296c4b9295d14761e4867e85bb1d6493788b905b9146e4f489c713864c444e8450580aa4c7a277c70b24e113a64a08847125656d4329865105ce165a258d4b51dfd0e461b783e907225b42249c3e92da20dbc468447590d65c82230c461174511c6bfc968b0925119e1f588ee88c32dfc3108b8a884b2bacc078034818315bc13b80c0879320d409941bd8eae1d446b040b7837a02da11ad85f040d085617b850b257907063ac875717c105ee9348cfc826720cc0bd81330c2233fa0bdc13302f60704308823519ba08541e498a913522594208862b0c22170467e8d010d420bc21e4d8a9134246bc10c93f71a01085611a98a9134246bc4d389290ed6184410a841119d615743f899370c32523c06f867102864bec68084791419085610c8214846b1844681421599d61fc441141c18c2a196c217413382f6185432d842f0266347c67281c1306233520e0cd1d19ca157c3f48cc3150630a491c8773056a26e466a87bd1366130c9bc41338c2a05ec32d8671085e085409998a91352259446f81c1082260c466b8ccb0fd20bc42e08cd2838362a44d091af134e26a40e0823519ae624c60d423591be157c3a584c3245a061c11a84031b4e10141e582070412237460f941d029a309461380d72856499437d8f7e846b4fdc9208c2b0f6a63420e0d8a9134246bc70788df0abe306465c8cc5196a28f44dc88dd098648b42128403197e08d40c38cc1040e124437e86fb029a373a099c76b0c8e04cc6648a4719ce13e40e08cdb0b82338a099d7430ed61d2c6648cb7183a130c0138fe5056a04cc0e283c90bde48e210ac61502f6196c217864719b233a49168187245e33649e1922d315226a44888e2309861d2c616876d198e29e4690818903160ad439386870d12085441f85c71289111610382092b025faa217c199256e0fd420691e5117e5fb2212ca3d198a64ac11a8cc082f720cc0bd8424884f06747a344258c222d0a0bdc6150cb619c45a78427167a2cfc5a589250986237c2af876b268226848d789a912de1d5c0bd8b9d168249042018b4d085e1fe4aa493a92fae1092217d341135225944ee82351691109e5a786710cb618541fa8b3f11be109c5b28b6716ba1d2cc5489a9134e26844b78959235e4fdc201957d19da2d8caa484252751109e46f83f5245a4d040c389a1235e2e745a594ff2482100c1ef83dd05960dec01a8b41091629f2212c56f15d508d69a089a712b2248c4d4896f13421d5c36e995132aa5074bd78dd12da65dd42e882350512173c29b830b26d9106e36b86dd277d102ec0f897a87c7109421783da8007000c6b3402b800600aa1ecc0031a450eee001859c876f000c64343ad80062a12140c00305010ba600182e88757000c28d439980060e621d1c00314710e6e001926c814b000c05241f9800607e2058c00301610e560018600824b000c0924375800625f2193c003064d0dce001909886d7000c7294363800638d2191c00306450d660018a728683000cc5b432b80065b72183c0031ae90c160018dc48603000c94242ff8006366a17dc0032db50be6001895085ef000cb9a42e580065b9216ac0031481049e001812685a7000c19542c18006597a151c003072909f600183a284f7000c3ce426380065612056c003015909860018744848f000c3f0421392b21d2c3b4977532a26554bd786dd050e013c2e782130f1d08668f38cba842703dc73c41e5888a11fa0f1c9532d9d074e2699798835355f40d441c9974a2dd42e38b8280271d7c15f80128383) (ReplayFast.packedGroup 6 0x16402986370c7a14a42648061315226ac4238075151a2b6499c8ac680eb36a403a8a91170a332a03ac5331ba2632c5674061952a2b7c99c8ad0809305e41bb80491b56067c418861900b2015c029805500ea087c10181870336066403080f90f5a1d5c9a0989d1342493c97c8ae514fe479c0bd4075833e20c410780750272146a03ac07500b20fd419783f5138a01dc03a805900f206dc22088db243a0f02107c831138a067c1b284350a36467c03a8059065d067e02b805330f904e6418805900ae014cc64836500c22714198883100ae63241b280610c2e2712030c61900a6015410f8203030e066c03080f9953e067c545406180aa014c10f82030336061c30c8057268226849278061233e1372030ca2512762872024c37702f20d24214842b085a100c418835d1b5605e41bb8619009201843f4940b0eae2912030d845158501260298ea10f120ddc30c805700aa03e4030820f1122224c53d88c500b2015c02487e9281651cc1a887590eae201c36b8c7b06aa26fc6b7813886bb01dc03d863f0bd10d46401955d28e61d5c54f43499062016402989c523b66392198c5fb31c90cbe46d83de82f30ddc19783310c324a7c4da8959136e25bc4b287ef0d6a19a4330864700b2015c024805300aa01e403d83490f121d2c38786250c520d4463097af0dba5dd46ac8803068639ec2ac81790936286c4e08f2f0ccd05e64ac87ef0dba200cbd7876f12f216141bf858d02f241421a8d29f13662b849ab8aba86930ddc19783310c324a7c1a4862915a236ac9458a8886930ddc19783310ede0d2427c8625106a2b7a1a4c34913c236ac4e9434980b2014c97d433190660ddc198862915ad0cc61978b11106a2c3c56186dd27650cbe41a83770c320164029832f1b520cc431286291fe62b9456b9339153d0cc61bb861900b2014c312862f1fe62d2c52d802714890cbe30c8b030c5a18945848add0fd24eac559432d87fe53aa18dc05300aa0884c7841af835e2aec2e48aa0835f61142e28ad2835b4cec40b40afa37206bc0d684d30c6220343bc875b04c20d6405782c9091610946b58fc085e30774c5281e084d71fa4a9c93f683832e2c5c686e5170d03660e0883501b107060e098c102ee5c3ca1541c1a8565c3c2cf856f0fbe1f5c2ad87c928561b5c932829f0ff21dfcbe395bb010a056c0c1817d030209ac29294071bce1cbc5758277047209e435997930f5a20c43c4823928c6149439786b30a4e02b4260861721c641b4baa8c091d6607041ff94cc838352045858ec503b20f940c382f1038233641a385031a050bc661293611a62117422d8cc883831dcc0e08e9b0bee2a9a0e0c1c119ba4c54638426ba8561eac3eb87c9285649943bf97931e0613243b0852f04c20cbc2ca40d9a85612f4932829f0ff21dfcbe3934b0bbe50a42a28dcf012214942938de70e5e036450c94b50f921aca041c0830f49091e5248d76845f13a44d540b7800a328c123401f80a601641bb8dbb05d50076a9f942a803320cc60480b707fa007c20a97f90c8663cc00c82f110620074c0187e70fa61f0c2778d1d0f06330c6148cf31a2e2f3457887710b921a143ac83eb24de26a44d389650e4e25642608553100e14ac30786d7248a0ec423c89991a220e9c36397b504863354a4082dd061a455a00cc019016f20c400e84ef19861054418801d1a3a600c3f387d12ff263cc6798d1718ce1724342836f28aa33fc30d856309d2226a00cc019003f1054418801d1a3a600c3f387d32ff263cc1fd8cf31a2e34442e487510db6557200cc4150c8620c400e98030fa21f4cc79883309de02dc117801f198634746798bcd0b920fac8b594550031007e25c8f27003e0ea2117c3fd016f1054418801d30061f9c3e898f309de515405b83e51986319c1b78cff19e62f3430d8563280249ba05bc4ef0c8620c4c798415003a08bc10f98030fce1f443e18833016e349c1988c6704d61d645e6426b99862bc41f48153217a061c2798234816f14c410f945508823eac82b832d2dd22bbc2f48ed5054209ac29a80b70e8e1ab4a0a40b79022269c4d5892312b2211c68e8aa5016e4f7c40386510afa0e2455b426ba17a13cc5528235037645148b58bdb156d08be29884150f06190c418801d1a3a600c3f387d10fa61f0cbfc98f31066202ca0d80df045e10ec21a843f06ba2674a47820915de3ea4ac08f03075213246dd83d928962a94a0a94552aba2044bff89a71356256442388070ca22adc1f68bda845f037c18d401d882a190cbfc98f3003a037c117874b04d60c6e64e808b043e2bba135c643082a63ccbfc82f101be600c3f387d3106620c421d8435087e0d74a47820915de56040c3808d1e060ea46dd92012e3a0abc0a98c6904d63192178c0df250662247ef843f011a2bba117c01d09de1054bfc8cc10c86600c3f3822f04d71d2caa882f0845f105406f864330061f44c798d3d0e96087ca2a82091a8a32dc0c3861b180d0076c7984152ff213bc2d3834904d6190c20a98030f865fe4c79801d045e33d200ec26b06921054c0187e72ff2007432198f3082a5fe4c0187c3045e1f44271422f87d60d143b6874f13161b1493786d70dca26a44b798df0f26334c2988d0f2896486a00ec34505621db430d801d0ac61d3c1f588130d8a26a44d088b7117a493c1a882df2b6a))) (q (ReplayFast.packedGroup 6 0x2f9412583f507da09941168b692eaa10bc11e842521e909961fa85ed0c2e092687a8265047a53fcbaa81870a6908c640c85031352269c4ad8911124650f427296e102d2092404b84a701e24b9a04fccd90462026426182910abe29bc4b089b1013e4d1c078895512ba14cc252924f124e5dbc991816905b114f62ed862312590b6622f87490696237460296110706216c2c489ba852308c404c847b17e2130c3c48b7514a2506c6998c4307d25ccc15a8bde849b18a427c9548846333a466c89b114de2554927976f0abe25849a384c3013e192425280f104625844430891d0a7908c604c89b11202547204ccc7f1916130c2af85850c8e093430c809914de26c49a3809f01e225544ae85c3094a14c492789272ede4c8c0b497b310ea246c29e8789045a116a04ccc7f0b0a2694645875308be130c4ad8911287a1384a1c829101e2129c16c809914ee52ac11842d99916117c3a989112872130c27080f112b650f43238a35146e1e2c29e92f3122e4b340b4891f1246493c4d3975b10320b64b0841698abe117c99181690af50936645898f128226ac9d84231846229dc126458598fe322c9c88c9e8ac3157c159836f07a6239c4a085f886b313241ac4559859606841ef45518c3a2d12212c65d0849151668298c319f50af615e977881871dfcc8440ab805a00a406180aa8a6f4d0c2bd453596ea2da45328b9a8a3b1edc2f9451b92fe24ba28cc6450b626392041c6470105144e07a8b1a8a130ec44e542dd87d60acc16e4505906a137227cc62901b3124406c40ef9f7e42b40778fb689ef1294254919089df05dc18544e38ee654a226ec65b0ce219d4336845a89af591c7de8792815f0ad40a9401f803e02ba05bc01f016d0ba600f82e88057007c015445b803e1672212c01f0ac1105600f851c8017007c0054413803e1092099c01f02650f2600f83c88027007c00941a9803e06a21fdc01f0a1104de00f813682ff007c0bf43d9803e426a1c4c01f1b2d06ae00f81aa86ff007c3814377803e62c2006c01f00190d8e00f85508163007c0584361803e5d4a1aec01f224d0d5600f91fa86a3007c89b4349803e3afa19bc01f0a890cc600f8de0865f007c6c9431b803e0d8a047c01f011d0c2e00f8a92860b007c4ed42f5803e1702175c01f13e10b4600f87a084db007ca42421b803e086a12bc01f188d08ce00f8304841f007c5144205803e095a0d8c01f1b6506be00f8db0833f007c26b417b803e13da0bcc01f1aad04e600f8d4a8237007c62840f9803e2eba055c01f1721024600f91aa80f7007c5b84079803e2dba03bc01f06c101d600f8afa80c3007c57b405b803e2ba202cc01f0e11015e00f9218806b007c01a4055803e0242029c05322fa193c8bb40538c960b42011d1751dd2431a00ac9c9139a1e0c5a68023168218f4b45840300922d24932849101b216e4697840f0826005402a4023969a1d2c4e489cd0f0620444d489a712b2008c024805316922c84a7187f50806165c58a805710662d1202bc403169a154c33d86d7168e103c6a080558a6e2cea011cb4d0e9620444d588471342493c4d3895912521fb430c862d0c6e2d145a185530b922ea495395b50dba1bbc329811b098a25b40114053969a27244e6878300920bd45a440498e9620444d38959135225bc4b286850ed21b74ca899550fd65dd4bd780490a261e3c0b784c12e0e1c9c454830b046609b2024c7690dba06c4aaa878e804f1ddc130401f80ea01242a4801f004e01d44f0806115bd007e02a801f00b61fc402c80490a62015c029874b00f20d0c19b8411139d009e02a801f00b61fc402c80490a62015c0298077004e104419b83430e9601e63b591fe80ef015403a822d00ee10443179758804f01d402485410a92016400f89e1004e274a03bc075009215244f0405580ea01242a48a7100aa007c03a80490a82016c3f8805912ee26cc422934113a5015603a862f0636296c03a80490a82291403a822d0c5e5d64201805300aa08140c380490a92016c02c801f004e20a450f405b80f2294a02cc079003e01643108a5280b3296c30c8075003e012402c80530636152467c84d3191e52cc4f089d123c234ac4e389df080a016a03ac079003e01242988c09035e01d403d87f10c3e02ac551856300ed02ae00f8c0900f206bc03a807b0fe202acc988ae081570124298801f0c3e04a203dc079003e01242988aa115a62b142af87e90c3a01de6a1865080eb01e4604801f009214c403a861900ee2a840948ad280ef007c3f880750c3201e460481af009214c403b82eb0ca214644a48773235e2094201819f144204a450a4077803e206c055804880eb302400f807700f6187c03a407b80f2275a03bc05300aa087cc784075803e206c03c8c09035e01dc0248f150a62016402b911b232620dc3d58075234a1afc5598129160501e6024807900b2015407c85b900ee01ec2f540f98c5203e46a6801e81f301242a1863f0c32007c02b89d324ca498c4ef40798cee1994282401f803e29ea03ac05900ae1eacc4e401f9b5220cc418801f003218f45a289df13c2275c5c289e280c3189c18d404986ee0124030864313c501860bc8837009205e41bb861910622c44685805900a636acc728a9709a62b849458939144620842018773033e2882024c17906ee012441b882b0c32) (q (ReplayFast.packedGroup 6 0xf9497480cb0261045e04c804119d2364408b8c970ea220644d489a7134222dc491924f26a64a9c2298725301602d40658bbb05c21a5caaf8c68822f02640208ce91b22045c69f8751103226a44d389a1116e248c9279353254e114c392980b016a032c55a8bdc822f02640208ce91b22150c2af87511032269c239811701960ffc098c3650865045e3a888191342493c4d38923135222dc2af86930bc20f3c05f857b0c32114c8d8980b0e4a02d455a8c110fda2fea05fc5430ef213243ae852b0c66051c16995890a9e4a5c4d781cb17b102ee09885cd0af902e659c824b163d027e974930e808302ec04f80410132347c05c8c2f1a9e1db437283f1248e64745ee83430486032c2ec40b9801602e4608972f18a902ee0208cc718762d3a05cc6e508f62f4204fc04118ee027c61d8b38813f2ce40208c770132305c658800b17760d140cc8c170eda1034baa83f52afa1f4c1a89247018632b2020cc6b008233a42af86930d060dbc04f8c0f1bd22c343aa83e70566206423d82c5263608f44d489a708ba0a5c42a88b7119a1ffc03283b90725027e02083c319d2026426d92e917a2383494491df2a420acc1258749156a148403282d910be23c420440418132010465893eb07fe305c4d2876d0132032c4ad809f2e825fec923409f8dca31a2020cce90ea2026404f80cb06de0fa440c89a71342248c8ef8041030e02e49f583ff043e314cba281d72e52377c096922908065124c438dbe817333a43a8836f07d220644d091df0082061c4d388cd124626a44b78099013e032c2af83ff043e075c09680b880835e7402040b98eca15fc1c984530d2e090cc0482fd0a621e5204fc0cb059e136c3418b3913ca279c5d1874907d220649f583ff134e268459588cd23be1db478d9861098a131c0c381890be251fc5c9809f07224d640968243048a3c2c17e883910ae10e405f8fc2813f1a0c1b783e90e9220644d38bff124626a44b7895b0abe027c249991d0d3a15e43738231255603d40d6409f8e92090c1c582fd0afe0d0cbb84099813202ec05c8d3314a22dd204cc09919b2157c22f809f135a15ec2bf8753022e1ff41c1816912b650f41c293e6822f04d46f68cd90abe117c04f80bb022e26b42bd86d7285629440e4416993524ff209ac09f0db202ec08b83f919b2157c04c81351a3e5dbc0c38012822f33644d68cd90132157c05d80b9026a5dbc0c3898f07fe117c2bf857b02d2243c48889011352045ca1e416988be1d4c26184e1159219241168d48826b117c49f893d1282256c49189ab287a15fc08bc38d27f902e604f8099022e1a5405c89a12a1d02e604f81170d2e02641228695007a02ec167924f19b2130c09a8ac102d20fa4124834f266e26a40c4818b0ace02e20b4c1351582026404f80bb022e33648ef8697048a1a5401e836f059e1a0c11b816910aa159c2b485ef09860dbc1f4824907a626a415c80b9922220f427084e510b603c405c41699582130c92787b7049217e44d481890316244427084e5094e03c40b49610846f04d45608099013e02ec08b8cd90986493c34b82450d2a00f41b782cf0d06158c42a82490b2217e44d484470312062c488883d09c2139442d80f12c2104d604c809f022e3364927869706de1a0c2af898f10aa04d42c48236826b026404f811719b2157c34b8135046f08dc2bd416990b623d441e84470d76120209ac099013e0dbc08b86950d2e3364927898f0d06157c42a84c30ffa04d427089111352092209ac09f0952026409a8169046f248c4d38248826b192429e411781320dbc05d81350e320ad408b8c3507d220645b489a7119a14241c7411784ca493c09a82b705721c9438c809906de02ec167809f046e2b0455e83e9049226a44d3895b119a1a741c9838f08aa059c1398117022617e2139c83f2c3508de341855f08be3c64532943d14da51f442a853712ba16243fe8913124e13840b480f10a3630da09ac099046e157c66481351342092209ac2370abe33243a984c3157a2b042b4856701320dbc04f868323be25cc1f4884910320f4c4d3818b119a4d641c9829702ce04d443788a91072214c35c831704e508de04c836f0d06099411b885484cb08f404c424987d24ff211ec3e9251108de66c87e7013e1a0c261875312e61adc3a98683098625cc3b38099249e0dbc04f86d707d24ff42fc8e1f1352269c0c4818b12b62334a1e869d07260e3c5608d9f08aa059c09a86d110de09a411b883884631ffc14b83b88177027c04c86930d0608f41a3855f04622a7454c8be51a521d54125836f07ce0acc13285352642019417082950522092405d813110b60e4c53588ad119e232c0c4895b23be215434e952108ae20f4429830d0a6514d645b89a911c10a4615983e706de092c3aa855f109e216c14882d905c222d44668473071e1ffc1dc45338d7a09ca16cc24901750a4615983e706de092c3aa8a6b1c4e062c05d42658abe12a4251853684930f9c04b84c70ac108c6349823d068e02641a58693047a0d1c22f87530986027c04c8a0714164ba4118423d81321a4c2f6823d07ea099430b829104960fb4124429197e24e446014265847a0fd404c822d04ca2fc4148854b0c3210bc58f42918ea6206428189a9134e061c48889231591099604c823d013e0d2c6d286e5106a368a11ec0990d26) (ReplayFast.packedGroup 6 0x13c04e8beb1c56026c41c40378966005c78880670d121a1c0b98d5d010204241418e8d006e511c9e68d2f0b0600a408781231c9600ec0238f23065e2b8c7ac8efb0952013c04e8e2b01d2026c4cb409d8d1214444208f3e808f392c01482830d0a1a0c0238f59054a0c8c7708efb07165304184830f01c238aa023ce4b0052160c2598def0d0e1a14254816d12ce25a4481889f08fe05bc79f8f4f1dc20bfc27686a8806f0204746828302e6005c78886890d0a07a40f38f391c5603a4189964110ce22b4483826f1df60a742b98f2302da3d6200bc6890d0a005c259810b008e3c8c01b8eb502e6357407c8f3505063d6477d809d1e9205b44b388a904e102760359678806f005c0238f23006e5604725809d1e9213bc7d4828305423a3409a8ee0813b005c106809d1e9d06a62888e2a813b170c27683c9013900de00b80471e4612cc0358f49006e191c7a784ed013901ae085817709de03e479a828305423d6477d81ed1dc1011e1538046806f005c25980750b06083403580a109523d6407c814d006d02862e1806701230c441e48f4e806f0ec4725801700ce37bc038849b1e7e112428794ed01223b840b7889f111e485c01b832b1c550246224850f0d4a59a427381f880d7170c00b84b300ea160c0338935125a24c44528943120622440b68f5900d6392c10680170d0e1a14050847f00d203b479f816f1c0a11242788ee080eb160c085806702e20ddc07c80551e6a3c8c7ac828305423bec77081ed1e92200425481e302d9005e03a8091002e160c75a8f431e92193c25280f501433d2475a80671e9e0f2440f401780ea3ad47a180911e92193c07a80670d121a1cac08e4b0076005c715804b0142043c0908e8d013661e2050c0171c56012cac08e4b007601d475a8f4301223d2432784a501ea10ec791806725c6019c6f796f9109e3d6414782891dc20c9c77d401784623814ac08e4b00ea3ad47a180911e92193c25280f508763c8c05083291e7208dc0aa8159011a005c0fe8f3f082a112423881a901be343211bc03b005e0c9477d804f0512409a118d58100ea3d0c04880b5046238ac11b927903ad08deac08f7684633ad4ac08e4b1e92193c43141c9816a5aba081c6890d0e05540879878812301d475a843b1e463d0c0bb84b503923d6415490ef012238ac0818e050bce1a1c2c185a91e7e1ba44369688839305dc07a80670d121a1c14b84a703923b8415080551daa040c7158e05009600e4a778095025620e4087815483930a5c01e812b1f5256047468e4b026b0b8c0b7407588763c8c342868303923d2425a82eb00ea04d47ac8c9905423bec77081ed27ba56040f481e71c963ce4715838b062a53020f6c03d0d0a045c095814b12150726083817308763c8c7a180670d121a1425281c91e6a015477d828305520a840278f591dc205b401e8967128e250c03988a9080e03ac1378e051c560c2405081e701c1072625281730d0e1a1425b84ab1eb23cfc0b68967120611fcb82858330ae3d4a00bcf491e86193c07a820d03fa3d4c20a8016808f12cc0858046835b12840b2416f8d121a0c1c5825082db1a143418801052e12a437a416988fa3cfa0b2c6870d0615e4232416181ea490a0aec4b9297104d614d8074825716a479f805100ce045c24e96b2822f1a1c34285830b523cfc24e847e80df0a1c1458f1105d63d62033c0671d6a057c73481651c9605ac791816d1e92056c6f7837480cf019c0408e6902ba06cc725406780ce01bc3438e8d087a3c8c0b7816702c23d247258e691a5e56040f385830b5238ac2138f3e817f025c05cc1c31c09027e04d809983663a32044c1a7035101060208835013201043ae87790a86022406583ff06ca602469287b28113026402085ed0d26010c0448d910a8633a43ae92e9013e26a44d0895b116e493c05c861916f24cfcab680bf32be4f8cae040b98abe17cc39280b908a6602c05a8b39156a2c7a05cc55f0be61c5c05c869c811313243ae8301267e19140448079901e0b9416582c900f2150c3ae9589091616c494b980b006a07440df812a8113203c17282c90eba1324180933f0a861de4c7288db0756022404387b30eea1c32021c0990082150c2648ce90eba157c34981170332010cc0484532b1218ccc7281ed07ea075c096857f12464f42021c6930132010408b81310992150c02184f52b1218ccc7281ed04020fd40cc81db001a069cbae40438132010408b875d0a864a5c0e581d1026a5d5408b80990082150c264875d135e1a4c098880f05ca0b2418081990f961f4c3ef837b07ae06a471c80c3090a147c101812500860eb4045815b013201042a184c90eba26bc34981170262203c172800b214e1e2426d8d910e1a31e40b48c971966481c89641699fd635e41994135822e0264020854309921d744d786930262203c172800b214e06642f6863302d21f2c3e9837b07ae06a4103848d090a049402183ad02b606b409a8d91079e09d45f983ed0e5906b604586930e1905a6baa8116826b150c63c84c90eba26bc26d869320d602fc64f8897066504c640782e505920b2c0cc85430ef21d7431f80790c66104cac4837b029e4a5c56a980a822f1a4c04c80410a861de4264875d1b2204c408b863f24aa14ac3198147304602fcbb280dd05a6602c06583b704821f941dd41318a86))))) (q (q (q (ReplayFast.packedGroup 6 0x79447a80071d6a019c0f796d51c55005e26d8067030e058459a8f42800f3ad40008f3b00ce1a146978007002e3d24b2593dd113216a42c18f531e7e125c0f28b451206076c446866b02c23d0a00bc0071a5e392c0008f3b00ce12842bc816511f623cc49788790bae029c2c192791d19001e6978e4b00023cec34280071e921284325857902ca3d4c47c88f3120621e405397231d1a043c93c82f30b06079479f400780523d0c3238177269d00060008f43000e009400b8eb50053193c3268f4911323d4a00bc0371d1a001c6978e4b002e3c446f78173288e4f34018802f005201147ac804701163c8c1ae88a32df621d40274045800e511c2c18173004a34bc725803b002e3c440008f4301ee1a1c3428683052a129c3c6812b0de63d244b3864912063d4c23f8e671e7d00960038d2f00023d0c00b8f110d0a1a0c0128173288e4f3402289531146022c7ac8295094e1e34379408b805200bc0188e4b1bde011c791835d052605bcb7d8ee0808b001c01293cd005200bc018944702e600dc7468d2f1c9637bc43a80451eb2011c791835d2df6013eb2e8ee0808f15bc5b680d505461fe4b5140459266001c01294470b0634bc725803b002e3c440008f4301ee019c14a84a702563d24188803d8cea3d3a012c0171e22019c75a8025112614fa012c00700023d0c3438909004a4f742c185a92d123cfa012c909000e34bc7258eb5007600047a180171e22019c34386851e92129401e8f3f004a11fc79185832aa500f601b80071a5e3d3cb4a84f503ad00de0038d2f1c9600ec00b8f1100023d0c07b806701024ddcb2592791d6a3c8c7a485830c9e0a4c25280a1126a24cc4528943039e4a4c0b7816d1e7e013c7708f591df608e4b504007802e3c440008f4301ee019c0038037010207bc0f881f31d6a38ac79c8bd906264b640224037800e3d2400b8f1100023d0c07b80671d1a00dc7a981eb03fa07fc75a8e2b1e72193c96c8a4e806f3a340008f43000e3d242528649006e3cfc01e81e71c5664a448a403d9d1a00dc79f80011e86001c7a486490c32129400b8f1101ee019c75a8415007a07ec715827b0136392c068958110ce160c4988310807b11242558f3906a262242388d0c806f00047a180071e92192430c84a5002e3c4407b80670d0e5c142c38903084e24b4715831103ce1052003c0171e2200047a180f71bde05dc01b8eb5007a3a340038e4b023a5604914958f2e1216942cf837507323cfc7a98f231dc2014424c864d237500f60008f43002e3c443438121188a3ea40f7958f1e72160c7158f3f06265a244368044800f00ec01b8eb5096a05dc00b8f1100023d0c07b8067007a001c04d80971c5638147538283252a1264023403d822600dc75a803b00023d0c03386890d0e00f471581fd1ea60584446883900a2011eac68f3e807b00047a180171e22019c13d85391ea607fc79c403780023d0c00b8f110d121a1c342808103d2079c7468f391c56430c189804b01363cfc022958f10ca043c08e883b0076392a000c0171e2212cc0008f49006e3ad46ae808105063a3401e81e903ce3ce4715831301d2026c069886711ea2284456808b1df60a7414c829f1e463b847ac816f022e5604725403d810212cc96f8d2f0062484c23784ed03bd00de01b864700023d240bb981c806f005c78880f300023d240bb80671bde1a2434180371c960474ac097090b3e0dd49148f2306fa0e6414982112dde3b8201bc0371e7e014400b8f1101e600047a4817700ce00ec108888d120600f40aa887f020600c47469213012e381201ec6870d0a160c241403780023d240bb85a913f1000625980171e22019c01b8eb5008e00f40008d2f1c9602740ba8f2302160094b758f3e804b0a4c0798051093600949498f2f0b0621d42e28159021e5c8a085c0171e2212cc01b8047007a000404e81751e460a4c75a80f300ce042c71581231e7e014401285870a2a3d4a091c1a90217381400b8f110966170c01b8047007a000404e81751e460a4c75a8d2f01e6019c02581c902b2160c0128f3f0a1a3d4c3258b4507920782012c6870d0a126c012409d9a5e0154986810503ad00f601d80391c9638140b8810500a900060008f590952005c7888295006e3ad407981351e7e14347a9864b00ce1444715804b2a85000601b8eb5002e3c446f7809d00023bec0858f3f007a04d4149828d1e463b8411c86a31c9e0dca01ecdef0d0a00ec01e8a690246392c77086cb00661134b7d413580a203cc03386870d0a4a4c4218893120611fc2c19581230e392a091c03d00723b842788e048217112428794ed021500061438000813b005c78880371d6a03cc0338def00e2126c79f84490a1a143ca768f530c96042c77d809d0115042eb50823f0a0e0982045c6890d0a048a023c0171e2200dc75a80f300ce1a24342808701160a0c023810b1eb20c8c77d800109363cfc2868f530c96085c44688a9024709bc186830f1e7207ec715410b850603cc03384a900023bec14e8f2302da241cb32400181e6019c3448685000238ac0fe81fb1ea63ce4325830d04de027645782168003013c3448685061e09bc45488ad1086219c00080d2808f0a0c0458087006e3ad425980171e221a24343930d02a2055c6978e8d0052043c09185831c96011c01d8f23065e2b8c7ac8efb0952) (ReplayFast.packedGroup 6 0x3d0c0128eb5002e392c01e804f00d300e405c404f81d60004734804d008d00f600b809f1c95005e0008e69009a00ec088803d1ea6005c01f8e2b01d6011c04a809b1c0a06d474640478d121a1c69d4017807a3d4c0008e69022200ec252804d0d121a1c3428981049e21f479f883b1e9e072c7028095002d00f60008e69022212942c586492bb63bf401e9844807f0004734858d0a3e3cfa012cf430c9e03d425280071e760004734806704222234481801b1e7e5a5426d889680371a1c342858d08fd001e3438683000e006c7a484a1035a118c7258047000e006c7a481ad1c963d3c0e38eb5000239a40dd8e8d02321a140048f3f0a2214347158f530b16521a00dc0070d0e1a0c0278f43097200fc75a81810cf2006c23184db0bc63d3c0db8b348037013c7a184b9007e3ad40c0810900aa0a0c0128e4b0946125c00d8f591e7e22ac0bf8d71113e0146791816f1dc100fe0278f43007e19ac7a7403f809e3d0c25c803f26ea3c8a01fcf4f0d0e1a0c00380691c0a00fc26d8463092e3cfc0278f43004a392c0008e69022201aa01fc0ed009e3d0c0008e69004a392c088803f00a2125c79f806b8a2238ac22c920480d3013c7a184b9007e019c0df94db09e63a340348051092e3cfc28892c31c5501a63bc8def01e6039c7888e2b0f52142c1404051800239a40268067220a15b4788404f800e1a1c341849f08c63d3c26f8e05009e06fc746404f800e1a1c341849f08c600947258f4f09be38140e58eb501ea0004734804f0bc2191cb26404f800239a407a86870d0a160c12792d31e7e19342d08f52804b001c343868302fa00947ac84a308c614b4023404583763a32012c0251e8601f47a740258d061a1c0038025008a118a023cf43008b137c017ce0503a23d3a012c071093e125c7a18f3f035205f407c8f11097a0004734802504da3dfc79188891df500963448685020a38140128efb061e11d413740258d9a153436a4007800e3ad447c887b000239a40128e4b008a00bc1f18e8c808b001c75a88fb111e00043cc8e68806f1a1c342847c804b001c75a80251e9223ec4479187000e3ad4479887911fe22940008e6900d203cc07680f51e2238147a1813700423c8c1be8f4f02de13cc1778ee0804b001c75a88f310f2000473480251c9604442bc9722805f03b40dc8e04804b00fc47c80071d6a0094746802983763d3a012c87b000239a402686890d0e488c08c8e890b1a20e47a98f3f0136005e28f8e2a800f23e401f8017004a3d242bc80071c95009647f88b1003623f442d88f311f200fc0008e69009a019c3448687004a3d0c01480e3020e03ec08080731e2238ac702806f05260a3405e80951df63c8c77082cf10720e7c0888e4a805300947a1818111fe22c400d88f9120600fc343868502d223cc47f80011cd201340338685095e34b4141807301ee3c4479a82a11df6052c7704025830212e433c85ea80371a14250849f0946125c7a48f431eb23cfc0c08109064635c477d82851dc1005e4798879000239a400b94bd1c95005e47c803f000f0004734804d0d121a1c0e181b31c0a3a3404b8119107100060008e4b000e071c7a74001800e0204746817300023cec01f86890d0e044c00b81e71c56012c04d8839107623e443281ad1e923d3c00d815d2e4e3d0a00dc0011e761a1c01f800701023a34089801703ce38ac0258689013620e447c81ad1e92006c48686850b0616a49248f3e802f001c0408e8d0226000479d80670d0a511c2c18017120a492479f85a91e9215e4a6b81ac802f001c0408e8d0226000479d803f0d121a1c47d81ad1e9216a479f80511e9e20ec04b81cb1c09001e0008f3b007e1a243438eb5000e009472580171ea607f40f98e2b1d1a012c073809b022620e490540178052005c3238eb50c9a192c7a18f49097247aa014c0251c96005c32380071d6a000479d86870d0a1a0c2c1814f029a00a47a9864d0c963d0c7a4958f1e7e014424b81e5120a240c47d846309b615b4b878f111eb20a545f54029804a392c00380011e76019c34185a503e616c47a48e8d1e7e15e408984ba804b001c75a80011e7637bc342811d2b02160c0128f530b4a07f40ff81f31afe16b42d88f491c563ce47468f3f0942039c04d81e511ea219cb208a4f2cce0c247888efb245209f42584025ab02160c0b8811d002e191c75a80011e7600fc0338def0d0a19343258f431e923d3c25c958f2e12167c79f827d24525c3c0e88051092e079479183991c0a240c0358f6701da210a00bc02f1d1a005c72595810052160c0128f3e802f001c0178e8d03de38ac0008f3b002e3d242508eb500ce059447d888f242d00be0008f3b002e3d242508eb5005e392c2bc816529a6029a017c0011e76005c7a484a100ce1a14ac0858300523cfc0f28903125a0242014d5811d6a00a407980f51e223d0c2568074805356042d785b51d6a019c6f786890d0648a41be80050732098c77083971e460a3cb778216802f001c75a80011e7600fc0338177002e21fc74680291ea607f4715804b01ce026c081402982ee005c75a80011e7600a479f84af0bc60ba47a7402980ce1a1c34284971e9e05747a1962702c1005e75a80011e761a1c34286830b0616942d48f531e7e125c0f28905120623ec4468463004a3a3400b8f4e804b000479d84970d0a)) (q (ReplayFast.packedGroup 6 0x4d044d091af249e191c0688cfb0a8a559430e855b19de4a7c31f80451a1d03460cd9341134226ac8d7884723723384677861f23a6138c29897a91849030e314849109f260dc29385b92a02105205fc3bf077a015205ec80f04660b2c01a407780ee187ca3b40b99a820cbc9e340ad96961b945a340ab8fde27d2053c4031609028630a8e6e813b269c4da91b281374cd43e487d10d6256449b186d108f255fc2cc837d1105025648f8923235e269c8d94093a4a243b41c6914680eb06640ee403985fa024c05c809d1492025415f80390fa60f8404d91ef21be439c129811f27f602840c3986b1f62341c1e18b4b03661f448738075106e137430240a1815235ac05080353242149203ac8370c8e1374697837d059e1e5c03a8b2f215641741f78895042d01d63cb883709ba34bc17e825921ce437c053807519264072053c83709ba34bc3fd80a702fa19dc2ee810d00a9029e3838145172a0c6203ac83709ba1fe403a852f0a561c4433b814506320704916865716e902860548d6b301e00d204dc2bf00721f4c1ed840d013a024c52482fd04a60afc01c87d307c20254c3590e721be02e40d993fb1492047c41b84dd013602a49bd8d6b006a0214292848b2b161052049c2bf00721f4c1f0818707b6100c3e8809505fa61ac7d890e71a0e0ebc9d0840d014206cc0498d2f013e1814bc4808502b64dec3cb80a6813740148a38fc501364422053c09f0fce029c5a58b4f063249045ca81c1136e1fe48ee895b16f62dacbcd8b80814f2d2c5a78b3116c25cac5b3407580ea2da2049d7932f1100e615f986b012a00e41ef842d013e077201cc0ab014229446978229057e61ac68382fd21be029c1d783f70e0e00e404e809506061d1c12181b3034a11040498403106e5d7422d85bb0a6235ac05684611d322ca434d8b9a815b45548a0907b2242222481040ab814229446978229013a0bf468380a7075e0afcc3590df07ee1c1c01c80950fbe0f84bae93a1036606ec0a2883708b635ac3cb8318814f028404a82bf30d6439c86f82fd101e00142aa825904a60b54093813f0366068401a8837089e02b40554039857e61ac86f8d0705fa203c36b80a707ee1b3c1d78239000a155416a8127089e00e205cd3fb296902b633b852481570cdc22d40a7857e61ac6838a51172a2d2a050c2bf30d6028404a822d106d028615f986b012a078404fc505106d027615f8d0705fa59c421483da812b437c20780948137471c8924099834a185a04ad833277502461ef940f21c9022e86090ba81031d7427f407f80fe20d40be8061096a0d9c18583691a5a0d9421f85e1086a1e6c3d38527252e432cc7284d10b46166c1b584d5016e0bc203fc07f02fa074403084b5301501fe41a85e10376489a013c80b004d01f63ae980880a7014c8628d39219101de627861b189501d6665862116bd01ce3fd82d480e326ac30d87ed0b9213a2037c7f10ac6356c4d088170e261c5c9c3406b89220364b7f4069936a26cc4ac884526823a7a033c7790159016e031904919ed014610f842e809f4fd458c404d880202aa00ac0190029012e01980c2808f126c27b404581b2552201fc39504cd00f602d831a8077012c44e4039834200d201bc1d7233e0782012c02507da0fa45de402f98be0fb45e2402996760fac58a402585f2315a010c0cb05fa38ec58384b300ed006e3f48405187a608200bd61903ad00263c48132800f060c2f44001800239a400d8e4b022200847a480071e76005c34280090051008600b80211c5600dc79f80011cd2006c72586870d0a14547a985930906243444289808043008470280011cd2006c7258111004a01340174037804238140008e690036392c0888025002e01342888e2b005f039404a80468043006c72580011cd2008448688851302005c0038f3b2dd63cfc0008e690b06164c7a9865f0bc100860038f3b002e5bac79f9213005a00847ac849d006d008600b80071e765b1c16781050036392c0008e6929463b8401788a310ea00841c58f2303060b42017c01b1c961a2434192112a0e3bec5668f2280533cfca528f4e8037006c0be852d002d006e00b80071e7600047348f4900523d3ca528f3f0936006c0e3890d1d6a221491180448053005c0008e690b1616347a9850d1e7d009601d8039005e392a00bcf43007a3ad407a80171e92001c79d80011cd2019c34380251ea619340148e4b02220844446888f1126240c43d889f123643dcae58f3f0b06013a014c029007d009600b8f490cc200fc00b8f491e9e06ec72585e1002e3d247a180011cd2160c2d080251e7d013e224969509b6225cbe680711eb252fcb4b8050807f3a3401e8eb5000239a41738f42807b001c79d80171e9212d47a180011cd2013403386890d0e060401e8e8d023200fc702803901e2025c41d883910ae013c71580fb00aa0a0c42584992d1a64a479f404f800239a408c804e807f072c7a7403d800e3cec00b8f49096a0004734803f0b06417c33786631ea6164c01e403f800239a40038f3b0366392c7a181b7004a00f679f95892d2a1d840da94c4804b1a1c342924a802f009475a8f43002e392c0008e69007a046404c403d9e86009475a80171c9600f4715803f00d206cc05f8e8c807f0004734858b007e3d4a034c0011cd20134344868700fe21f4034883a807b) (q (ReplayFast.packedGroup 6 0x3ee3ab855f01f505d60eb84f303b505ce41a8c08812b02542be416f93aa26cc1f492ad2552470a0a8c8451029049e3ef837b1c7200d2023c33b02a2011c8cd40d1906630240b9816f01a217242e28ce681a3049c3e9975502de1f9c3e9840f07ea0f740d28b430eb2186c06841738fa605ca038c07111c105ce207941e82df1f4c207941f014e1f4cbd387f50fee1f4c5be88310fee05bc60f8cf30eda0d14c2e416f8fa60fd420c40a18eba18a41ac80a08187087cab984430882066c406987f04121de40158307319a0b4c06e823b0469030606080c282035f64bf7810082db2c14bb983df07ba1ce4165837b1b7905a626b8ecc82cb12f40c1805482c31fcc67e415d8f361e9c140415b814e2cb459f8b3d06962d1a0acd02b2072193c81b41579f92420c803818f20c1054625384a90ae9053e8b185fd17b1052e8ac8c9122b502ee3c4883680cb04cc1b783e90aba052c3f6814f00ca02ea0a7c7190e46614a05dc31f07a61c54471406581763024bd6814b0fda04cc1b783e90aba019438a97c080cb053c0a585c70fda02ec604813306de0fa42ae950f30a626a44d389a10e461a1c3448001116e248c466892912b2477c0a983cd1c5264144c8975f076a061c1d981510312062c7d286ed10760ffc1c584a31096019405341519a0608649178b42829f02ec4198c08829702ec604883302963a2c690414b81763024bee8b4c817704cc05d83e9102a269c1b796170b0634640a587e713463484405877d029e0fa440a89a712464d4c22989a123be493c2e2836f079a46f4c2a87251856029c9538d012a26335c46a804509a6182a0a7c403105e190c5a6414b87d220544d3836f0aba262438a871b0b1e04be6908019169902ee09983e9102a269c4919449025e4d4c2ae80bb1c4a0dbc4ac89290b06191c2f085c50fda0e042a9975f0aca6414391871500023e4425183b302a61a240ea81cd1c263b1c04b978e826704cc09acc6b00322cb2099cc5b18ae2cb40998c690fd2620462f99311bd618fc110806b18ca04d42e19955106a319a09acc690792105493f85310a9231646e88c6680d701ac27c92652856053420a829f066d04ce62e813311be317c5968c5d026a474462c413598d21fa43ab940b0c3e5f746f5413391be317c2018405165a5d446094093812640c2095cd1f1a3a33fc6e98cf2814f029c0a5812b17a204cc5e68127178e2f0cc4b8bc52fba2c52053c127178e04d42a08bbf0a6204cc5e687c1178a2c545e78dd117960bd4053413582662f344c2812b17a2053c5e187f102662f3409a8ba7024e2f1cc4b9821178a2c546b28f5e829726cc422814a829f04d40938bc702662f343e080a7178904d60998bcd024e2f1c4f789f3026a2f0c3c380c10c522f2c0248bce829704ccc548bcc826b04cc5e6898502562f440998bcd312e04d45e240c1849a49942488629018105062e1955c826b5ea458a4133824e20d45e3412782562c540938bc3026662045e2413397822f4430e93ab0fd22f3a093cbd10fe2049c0998bc4824f2c540938bd0826764c45e0412b80322c52093c61f0fe2066c31c91d117822efc531809d0eae0834494940b24ee100c1d040a78e9648dc00a8bd1014e2f3c3238ba731262ef40938b14814f00545e8874b178e18749408187174e1db4c5488f7326a26845e187ef235e2f2c2718827306e029c5de4127978e048e3c4812189ba3cac20682250c5e06641fa92b703b6069c0b88140823f31b484240418082329a08bc1f30aad044ea138044822318fc209410f82ee0492086d42b19a5042e8d793d910a90426c229922820f43fc1c59042820b157c2b18c8082071dac205878e8117022c8574101b17654cc13b848e8137026c5a740ad8f0e2c8204dcb4d0e9620444d091af313218649fb89a712b224a44918b9d0f1204045a18b3f195627244e6878700922d24add8b410c3e5e2c4c885c70aba1bb4baf8c090dae02b43788453013504064d091af27ee100cc4c861906622d0a07dc4c32f9248b207cc36f131103de36b86e51a820112078d47f163903ae51d817a81d303d40768fd881cf1e2422d40e5827a075a071d8450fd2187438e855f150e0db46ad83b10752247cbd040d59fca32da069c14f0f0e0d2419e85a90b6a0b1c03d406f997632f430e8cc6808b01bc06980451a29034e00c8b4680df341452f806f002a3452068c22f102101be689806f01a632fc3a58b47008a341463196d1134246bc0688cfb312e33bc3158673184a10444d4896505ea26f4687406f8ed601145a38d051e560ff465f806f1792616498883eb135226846128001235e633c68984c1313218640688cfb09865e8c66840d183260342037cb471e5632fcc5489a1235e01bc202941b1849034e06980451a09034e06989b3108a318c5a388e114a22f22069cc630f122d1c0cc806f0442100c8eb8bc907da23844d488b707ea30ec61284dd2fce0b7a068ccef32725f74682406fa7ee344a022c045197e01bc67d81a509a646e46778ce10c3e1fc42e288f7013a4e6c3288d11125214c48f18479069a18e45a3406f808a32fc5a3840d008a32fc0cc861d23ae5f845828bc918c623841f689a100de46bc677929f1a1e0bd4c1b404581a2011466840d199c22d1c8e88cfb0c3a237cc98935719de1fbc4d98d0f09c60bd46124045968e) (ReplayFast.packedGroup 6 0x78405a8031087604cc0498243014e009416d88e0806310ec1ae4027802e20d4604843f2f7600b43ae836506be0d9c1b4842b006200cc23484cb059a01840138389006e076c0f0803930ea0efc1d28087060900e61b2970b026610ec049403780ae05f409f9573012d00b600b8365085610fc1fa957d10625f84baa8089106a5c2c3e5957902620e2200bc365085610fc21a8037002e00bc03a8089005a5dea00bc017085610d401b957d101e1ec41b2835f06d210fc61c80390f361e9c1b581dd033a02f424583d8807300dc2158017106a185c3188330802f10ac21a80372afa1ec441a801710360d941af8369087e02a41c49819034a00bc1ee83df0f961cc446d96952af6056a01bc835086a0d941b4843f00c601bc01b8b0b03ae185c2fd880d02b900de0378063006e1ec441a8c09086a0d941b4843f012218d430b81dd00721e6c033409180de00dc41a8017103610d421f8639015101be0318037106a10d41b2842b087e0824103948103ba075c30b8171023a62040aa4063806e1ec441a8c09002e206c21a836506be10ac21f819b0c2e02a46cc85830f361e9c0318091004618748f3806e80c710fc40d861718120d941af842b03ee01fc97591631b4e035404b80e30c8100de3d888351812005c40d843506ca0d7c1b4842b087e018c05196f30186467c01b807f19564baa061c35f00c65bcc3d88835181210d41b2843f0186366403f855681873d7430b4063906a10d421f806318121ec40a3836506be0da43cd87a705f60dac0eb807f00522f62031c7b1106a302421a836506d210fc03186170ef2366401c81dd00cf01fc3d380c280c720d400b881b086a0d941af8369085610fc2f6880d0f361e9c17d836b006e34bc0148cab02ad005e1af8369002e186403180670ad61364c4080e10f623d72033c42b0c3210d41b2843f00ce066c2224067901a18641af83690ef21ec43d380672b0d018e00b861900c502a630b838880c720c421a836506d210fc41a8c090c2e1ec43cd87a7028e0dac0ee818719b2340c9168ce8802f005c2c18831106a30243d8879b0f4e018c30b80a910622d3a054c43f086a0d946cc8369012200e403f916301520774061c0cd06d502a61b2819908ce331a048c43f086a0d946cc835f06d2051c86d855706d603a40a4807f03ba622c83b40638f5a10ec21a842b00c606bc31a80c280c746e43d3836906be2034033879b106210d41b281a500c6098400185ff0b0245b2031c1a3034a1e9c1b2879b06d220341b587ad0f6210ec6048831086a0d7c21f823b059a0c8452592e900665df40a7977700fe018c357888b240e45ba01cc43506ca10fca408090802f20d43bc843506be10ac21f88310712185c8ed880d08761ec43d687a7060e0984b4a80390d5e005c31c80a8802f0cc47ae80c3002d02a65cd8b69174a2e0c1ad8b74813f30245fc83eb0105025e0129162812307dc0ee4087885610fc09b957280e301c45a6408586ca10fc0b9807b804a2f62039c3eb1ebd018e1788613006d016e206802480a306fcc04861680730d049654017802e586461c80fd0072021c02880911f762c52028cc3901fa5864220803901fe55f40548051162a3eec12f921d0e721d0c292819d006a104c246844f00e5014606893d6802f005cb0c805b2de64dec2208087010a0f041be805101de41a47e990c922ba44c40af879905ae223ca58903f0376460202dd61900a241a47e9908921924574076809702321e64446888f110e4b340c683eb2c2501466558831002a2d2a00bcd2f0d3e005a025c789013d010e5078a3d080a29e201ed03d20ce222ca19402f80a230ec0cc880f14a25d54795821f07ea103441887cb06da1f4c3ef837906f60f7c1a882af0e720b2c0d5804b00f600bc6048617007a04240eb84f51c72018c95b83ad08820d0c02d8143020a329430e80428287186c2b1814280c73cac1fa840d03320f7c15797550fa60db43e5821f14a2203c30c851f04060eb42208343020a158c0318143a8020622082ccf500da06244d49401116e157c0828be7328235ea084c19900a2087c20697550fa60de41fa835107be0b2c03d8f2b0f960dec39c81ab0c2e00f40178c3b00960db44188a5103a2602c2298c090312269c491810900c62ea2084ccf50212336a087c281189900be0cc8051043e1034baa87d306f20fd41a883df059601ec0d5874306f61f7c3e58f2b14a200bc95b82030a3e114422983f507be1ce4604861719ba00f40c489a712464d4c675402f8332014410f840d2eaa1f4c1bc83f506a20f7c165807b1876012c0d587cb1e5629444078143075a043cab984410f5a5c2cb648c0919ba00bc30c8189134e24a4675816124ed00be0178bd880f7621c0a6807b303a13420c4c2ad10210146212861500a1060660f956523cd01c65a08b43162a01c4596417f829a081a0bbcc2d0c3e307a093c379024d05b62ae91e881e30fac94d40a1814246b405580f10aa102ae40d8b9d275502864d0924f0156157c5a580a1167a630c41a8b448143157c40d80a1168a2e744fa40ab87ea05dc59e80ab0c5205fa055c74b0ed6157c5a28551325e02ac6038403030e05b45a4417f845a50242a08415169a170ccaa8b4882ef268492789a7124626a4488855f31864f0c5a28619045a141407d40f1a68262a42ea80a101e1)))) (q (q (ReplayFast.packedGroup 6 0x41612b8b3c81ff1efc1b687b91cbd03ee1b7872907a50146872957f01f5009e02885410175000e001802681fb22cc013402b8056009a00fc01f004d03ee92b802681df085401340138026009a076cbb3004d03a61bf802681c7639401340e18a46009a068d2c1004d033e1d18026819b0e6c01340c58842009a061c363004d02f63808026816f49ac01340b5a4b2009a058c633004d023e0478026815710cc01340a5b286009a051d82f004d025e2258026812754640134091b13a009a045c233004d0226c058026810f0bdc0134085ae6e009a040d6f7004d01feaba802680fb55b4013407b92e2009a03cd319004d01d695e802680e71be401340718f56009a037c779004d019e3af802680c71d7401340618eb6009a02ec54d004d015e2a3802680a3150c01340479062009a021c835004d00fe3d98026807b20c401e402f833200fc4078003081a0fd4a0791e5043e00bc2ac83df03b601d422087310e721d0c0878c1524b100fe0908837007b0054013403b8c8e096a010c3ff004100e61558164806f187440a8151134226cc927851d1041009e6728b4b0032009a019c84527d2261a018c5c5288a045493b8b1b125203d44a6402d813a042c4c489a127d1009e0138647106d009e6848b4b1a3a0484112883309ba330c0138d1f19aa1fa49a089a1235e61946148411005a0ff4bee9341134e248c4d48911025633fc31580fa805b347468f87e9268226848d79865185204cc03283e919e6064c67f984f0a05009e6848b4b0242330c419976928fe00b44d080271a3d00b68d68bcc804f34743f491af30ca30a200bc0cf0639003e317839c80070d7c1b4842b087e005c3ae800f10621ec43cd88351812000c3098027037607440168031000a503c09f8cab00c25c64019814700a60bec03f4033aaea1d7432291db3012121cc7288db05f65f943e68c488063000c00b8613106a3024007836500e200b4001802703a220d4604879b0f62003c00b875d06be00c417d807d0f9a1f5c0a392911abd00c60018027002e20d4604879b0f6210d4418800f06ca0d7c1b38369085610fc03f80312afa07443ae91db0a5260242458e63027602f2018ccab162e052a016c027001e34ba013c0170006184c41a87ad0f3610d4418800f0eba0d7c1b4842b087e009c407957d02f230e413082cb005a075c1ee84f5024e267c98c80790c8900b6013880f0f36005c3ae842b086a55f40bc82610596000c1af800f06d230e43d881bf033a020401a844931c9009e00b80030c2620d460487ad0f361ec421a843b1062003c3ae836506be0d9c215843f1956009cb79802d01621cfc28c8146805b0d7c00b80030c26003c21f842b06ce0d94418843b086a1ec43cd87ad106a32ac01396f30eba0da498c91db0a52014478b81851cc5009e3c481d72c3203142758027302614a478b8b1707a1000e1b38365002e10d43d6875d0f62133c21d800f06be0da40708835181210fc001855700fe009c0f081db0856008c4188cab2afa067418280931659000e00788310c32000c5a18b3f01562d3a001c0170eba1ec42678831087e10d441a83890f3610ec1b2835f101a542c08d84cd2fe2000c05281b9048e024c099400f8032003a013c0eb1e7900969888bf8801f005c0138615004a17842a191db0ef200bc21a875d09b60d941af8789085610fc016843b0f5a0f4404f8f65229643148b9917f05ca05ac253992d001e029407a907322260744719846b1231003e8b98fd1001e41cc97a921e805b005c0138615005e009401886190bc2150c8ed8779181210d426d836506be0d9c3c4842b087e369c0218f5f0eb246b44d489a7135622dc4668847005a04cc1f6843b0f5a022c01981f703fa147c08f8145008e00dc0e88039144e3dd494a83b320b100e600791cd05620cd201bc017004e10d421f81d7044613d425f80608067022c0198fb902b200dc2e98c791e9a00fc6204037a30e224c48d90290a760ecc8a1402d804a005c2a180270c2a476c3bc8435085610fc0168529006610ec1b2835f06ce0ea42588f3d0f5a1f4cb369404806706ec304402d86ca0d7c013802f1ebe1d646d380170c2a009401885e10ef2302421a834301ba147c01687cd0fb210ec3d683a709621b44121806d05ba020c660955d1e0e1afc7bd402d886a0d941af802c806317842a18c09086a0d941af9319028e021406e802d85ca10ec11d4025802e150c013802f0c2a302421a836506be10ac21f85830c7e49543199319028e121c06e82e500c2292c0a6817f03760d5403d81332bce3fac199864d004a00f2013c435087e20d401388310711009e41a8c09087e00b41b2836706d210ac0188027006e0182013c42b002e20d4604803108761eb421f95731062009cbdd802d06be0d9c24a848904fe00cc0c398872452018c97591630ae2155c6d383c703fa16b42d98c191982017405b83150dc63aac01d8ef880670d9c215835f002e20d460480310876122413f843f2ae620c401397bb005a0d940199229007206e402b8063a522064202bd2eb22c6155c03981fd0b5a16cc60c805d016e0c54743403989fa045c0ee403388560d7c00b8835181200c421d8489011a1eb421f957310625eec0168365310e06e40ca978909fa05ec97591630ae201146d3807316b500c600b8027087e5eec01683650686) (q (ReplayFast.packedGroup 6 0xf40204131807a345203bc03d00ed00ee01e803a825700f41c4406d807a01b2094c03d079d003601e800c824f00f46d34123807a23b2090c03d1ebd047e01e872c823b00f482a411b807a2fca08cc03d16f1045e01e8346822700f4477410f807a4ba2086c03d2b99042e01e945a821300f46744105807a30b2081c03d1a3503f601e8a7481f700f420f40ef807a34fa074c03d192d036e01e8d4e81a300f467b40cd807a331a060c03d1a8d02b601e8d02814300f4600409b807a2fea04cc03d1b95025e01e8da4812700f45f84091807a34ca03fc19b001500ae0cd86390055017602b805d017d01ce309801880bf0d7403f821b03ae07c40fa818501a20152024c02f18310066005801919b20204024402d8fe2157430f802c8093017c0248cb518b20fa40398ccf0016087c0488ccd102a2e2456d861d1342306c66591af05ea4a7c669409180e6333c00580910c3e620466540918016066c1f4816f01b6100cc3f8c1a80e7206c0058073080640b460d808b845a5d34a0d818701e2029a039c3e90fc61fa466b405f80e6333c1fe8cb51036335c0458bbf07d64c44937805f1836269c4ac800b043e10445f794cb193a0ec417a83571995022e66b87e900e6333c045874b01ee257c664408b99ae1fa465a808b132a264c42291af30ca306c049808fa7620112045ccd70fd201cc667808b0dae4bf4664408b8116506c005408b9a82011466b87e9196a0f5460d4073808632d40458bbf07d61414039408b99921d2c66b87e9147e290c1be80f70116282408182ed0f8a09aa045ccb5103640b4005941b183501ce3a5876b19ae1fa411683fd103654d42808813080618644d489a700b225bc4ac807319da550466586d702190226795800a810b15aca2a800a807f000c01f4081805e002a03ac03d0176002c091804280e7332466c88df199901a621a8d9880b35f74005404f8e96369c6908c7d246e4902024ccb506de3162023c7e9198d00de10f800a8063294400540299b4e611406a83ce803f066c30b401d840e002a00ac00b043e1034208842b185a004c21480bb198e04bc323874b0eda119c36288132246429437886ef135205ac4b78a7514f2135a009cc2d068a029a005c00b1066002c0218b4f01362cfc5a687e911be383c9d598a90c3226a44b780130fd262a44d091af248226a44b789650e962984bdc977500920c3405640138ed61d2c0058b4116920074060400b80162d3c0238015169e002e0098037003e004c005837d168a01a402783c3167e2d0401480a70fe2187c2e28a630aba1d647d280310059013e5a2800b0026007c03483c3101a019c02c8b3f168201143f8861f0aba1d44027940b078a00b2034cb3f00d20114add8b4914ce2d32034cb3f07862034002881b00c2016401480a7102a0acc4d389a1124625648ef8b9d169a395c3df983880b32cfc40d8d41012e1b5c5ce8b4d195651cc97e404f808a1d4498a82bb1641007e59d801300162d149fd8b3f006e2d34c22801f27f62c8401b8b4d10362e743b989c9139a2d0430f8a630aee01a409440378bda206c04d401fa3724714318801f11a60262009cb43168a206c5ce9931167d002e0098b4300162cec596836f168a00dc0278815134256ec5a087f10c3e042c2ae8b3e809f00dc0058b2d168a0f9439483e9009e32d402c88f730f62d4a02cc0cb0eca544c001807b041e34941d795890121013e4069341134246bc26995bb16a664e42bb80870ee6306201bc00b006e2c5c5a4881b102a26848d7926719562cb40058b49006e2c5c40a89a1235e4a7c027805909a6203493384030c3226a44b28013103601cc0e9809b019d01ce3c387ef0ede206c23c86c704d20ce402fc0bb000501662698815134246bc94f861923be0abc16182c700b2061c07d8b3a809f004c5a1403780262d0c5a487ef00162cb401b929f326a26cc0018845268220549d883e507d22d541078cb4806f2d243f7868500162cb45a286190c3e134c01b802b237218343a58b530ab6614a01bc4d3101a2cb440d8187006e0fa41b788151342477c1e982af0176033201bcb4509a6187c4068b490016206c5a9987b196a16fc01b8b5100be2d3201bc0871955004e0058b2d168a1544ab28013162e05444d9929f16922c5c40a89a912b6105c36b804f006e01ca027c113014d004e5a680750dae2d142a88b2d001600dc001804f002620444d091af1d22100c4d3895930e6058c1d883ff1f66089c11580e9010a2c8203acb45165a002c2a8803700de000c0278013102226848d78e9108064a7cab28081169a61cc998807501de14541ff8f56809f004c40889a1235e4a7c4d389592aca0fa45a98cc116ae1b5c0278b55323a0e1c0b18b58809f028c01bcb771699004eab287130e2e1d443ab874b006e000c1f283e916a62d5465a80a3019602d403d96a30111002e0278b43165a002c5a2881b0aa2004c9508187173a46d2009d56516820fd40508b250ee6029c3ac83ed250249cc0c387ef2f862d22005c04f16861544005801312722cf2009c2bf07e6013c407800b045264d4001806701fa004c047808b030e507c12a91b5080606f4a05404f87ea4a940d28257036218640828b3d268226848d7929f1642056c5a494210806013a082c3f5034a06c430c92a3080604143ab85bf28162d243f895bb1681) (ReplayFast.packedGroup 6 0xc41fe8029023a003c0c383e5000a002c00a91ed102a255c00440298062003c0c383fd00fe00a427d8bc501e232ea014c0051346302430e91b4803b00146048c19030205ba007c001006210dc00e83fd07ca0014604800b041200a406e80df006e00bc4d38923007a186c02080ad101a5154b8a87c90fa20064092800f011a4e8c0624041800200bc4d38923181201bc0028a4b015a2034b8a84d300320984030800e807b00140684037800a302430e861f19d65c5400c875702864c5465c4029801600c41fe8133000a1784ac08437006e55fc01e82830082037c01440418002000c86c913b22fa410c88d80f3230e0c341a9403d80020014ac0803700620ff409985e1086e000c604826700a24394030806f00523e64160826123b6155a014c0051812020c014821d066900de01883fd026600142f08431181243ec01b80df005100de0839150806300040018031006e1102018c001000a000c21e803500620cfc8788183007300e40598d2d016d00c6002843d006a00c4005803d2b0207bc0ba97ea807b002c018843d040e001421e800d004e007a01ac197001500c6000843d000a01bc018958700f202a2018c43d1812014c5ec83b1000a002c06f8121024e0fac01e91ad134e027c9f6401b800200c41fe880d085203ec51d801a8043184c0104005810a0012017c815235a044a00dc19f010d0016002800a8027009c0274005981200bc01a801300960014c9880410fd21dcc6154005809600140098035005e30848f38d0118121fa400d89b928e626cc97e88450dae4ec403540058002004c01a802f00060014023c0490ee632ec020cc09326264bc3f48aa6802700d40178cdd00262f04025804101aa04cc02383e9196d004e3ac8001006a000c0028012808300bc604804b01aa3a4451189b30032211409c808e806b0424097802f015a157c02083e51812087c2e58035132a2484422927b0afa4ec44089341235a061c09681310e8e006408981750272013a01ac00100820f94017800300de01541d880cd021a04dc51d80671ca24eb4088803500e2009c02b84d11a8211da020c02f019a04246048815134e256449180ad0abe04bc2e580550afa04b4020810300da1a14a0e897501f20dc4370404180020ec400180050c7e02b403e9265017a0364051861704f252d459b8040809f000400180a501960384692854e809700040018004808f302461e8e90802f058c96e89950e26551200ac1870336028407880c0801f045c0078044802730240408cdd2e860354c6a400fa6aa0342002c21f0822037c31f800504150026087809b01de4ef407440058dee034a000c009017601640568001000a002c00480bb28365da49178019030e399491687bf01e2024a002c009017601d4005805901820244bb4922f2f9e0062000c0090176016405680050012013c05d8105056a1db400086d7001618bc3a5821f3152491c4d4801312de51fc3c780190a62646407387b50281001600086d70176002c3178075009e1d2c10f8049007a1db440889a9134e55744b78959008d00060048075019a0024027874b020a0ad4000942b020601b40078153000a5ca2007c0fd0e9604241098810800b1b743b683c710261b144d4830d2e250006004804f01a200049d981088003002400580bb00b202b40688563020a18bc027874b0dca01140028187000248cc00481050eda013c005821f1176477ca11813507fa03dc00a8013002e0822000c1870012034405d800b08060f1c1e5800f2b02204c004800b017601640568563009e1fb410f89a9134e22dc4c4800107fe012c0538b1303b1001602c80ad043e02bc732813500320ff430a97bb0009002603a804f315226848d793f701921b5c36e80bf312e00240458069183d022e202992b198101a636e86d7083650acc498c26801362a44d091af009e02fc06486dd0dca1b5cc4c861927ee100c05d80750016087cbf78009020233040728045011608143df83cb1cca0062004c0bf009e62a44d091af313218649fb84030ed602ec005821f28365da491788c30032061cac08fa9038a0024157806912c50396c5489a1235e013c06486dd27ee100c05d807500163304632836f011502fe072800b0176016466e83fd009e032403a86dd0dae62a44d091af313218649fb8403043e32ec67e8a5914aa479c08080bf19d5039602780c90dba1b5cc5489a1235e626430c93f7017601d40058059043e33742018cbb19fa479c032810119d5032602798a9134246bcc4c8619134e25644d4896f0fd21dac05d874b0016087caae8047808e550205fc04b009e1bc437798a9134e256449189a912de1fa43b580bb0c8e1d2c005821f2f16171c2ae975f02ce03fc0b48988800b001410f80eb08da05ec05f819501920392035c3e907d601140538d41026501566ee984500da5fcc404404f825e013c67a80bb00b22b6c680404f8016087c05d862b00d6016402a83c3009e473cbb481870032339c9168d0080ab01d466240478b860022010c40101961d9415e8047027e04f4010836104b202ec06140478eca032c2008ecb23f2089c115843f00aa0cb4873879e807b00f4023404f807a013a0a1c03d02ed009e01e8026805300f4014404b807a012a05dc03d0175004e01e8012802b00f400a413b807a24da054c03d015104de01e84668083))) (q (ReplayFast.packedGroup 5 0xe00080070852108c004842d000a178400180a900c6002c007804d0196107409c825900be04fc06180ab0089003e0008007001610442118005085a02a4040800906fa000c604800d001e00f4056802f134e26844d5892312b2493c42385f50ca2194c07a80b517c61b5ca248553012d003e003800b082202040028403134620944d98845001e011c8d68bd4801f4674053400d8102001460481290106009419a4009800e10b421180050256002400c861308060204006802308220462006c0810266001c201800518120034094816f010500360048019002600040058007085a108c002812b001200642f084290006003410081ff23b6009c05a80e321a6016c639400d801600142f080070846016c8b540098102001c9a089a1235e1d5c20181330012047401e800f0fda0434084816d0199002600380050806268cc1088230e3e002c42484110091001e00580010012001c01e8c0907fa000c10f8441076200344ca8357025d00360048089000e00f4604925b108a20449d89341005e1c5c00c800d254e008404c4007800200241fe80070c32001400189a30016087c22083b1002a33d404e89591bba336a00ac005134600241be80070c32302400a85c514c6157404a802d2736045428991d2802b002c0038c092aca18e466e400d80020efc1fe80b904ba031c03d400980020024218843d000a349c00683b1000e18640018081002a002c31c80a9016a004c36b8017000a268c604809d12b2202467a95651a01005e002809f002e354200acc09023a00f400787ed06ae26544228033268201cc08540098002000c005821f08820fd4004803d02120194066400f807a025c03280da80130004001800b043e3ecc0538005134611041fa813307ca001c30c8c0924de1d644d389ab0bca256442387730c7200745c780092aca64c466d40098002302400289a31a022844076400780160004040800907fe019c0028003043e110401a8007077a0efc007800d00de00ac02e80d7007e2afc0588616800f00040038003010200241ff821f08820ec40008005181200aca0d8127002600649a089a7002a256401d807706ae1014068401380020ffc0338012802b049c0028c09134e26844ac91af06ae048c06889a317ea0072003c0010006020400483ff043e11040028c09000e0054693805300e200ac05a861680470014604803b00ee087408f40158002087c001808100120ffc2208005006a30241de83bf001e0174029400f80020014001833f0071001e0008003010200241ff8441000a302400680230972001a004c03107fa003c0c38029023a002403f8005181200ec078811a8013) (q (ReplayFast.packedGroup 3 0x10a40958009000618648ed800b0822003c4d1861f0c3a33d467586132e62066c01594730032156c3ef87d107f6003440193410b7e0e9c09686d7134e52d4b3589230afa35f2007c001000e302400280810006002c208842d084604ac8ed861900121784214803d0c3602b4406819b00560fec017812d0a2e269c06e892304765124067813b17b1000e0028c09002604a40058007085a108c002812b1812003c0408013005e26ac42386530bc2194407a80030c26269c491803d0852007c31c916b22a2424409d80112891004e003842d0846001409580030c2600643ab84031346502a007c001000e000c004802b0035) (ReplayFast.packedGroup 0 0x2010c00080051812001c201842d0846)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37808 : (runProg 6 (evenMask 217) (s37808,get4 s37808 0) p37808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h27 h46 h58 h62 h64 h78 h91 h96 h103 h106 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s37808 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3072,Z6979,(R u1 Z4 1)⟩,⟨Z751,Z4172,Z751,Z751⟩,⟨(R u78 Z1543 78),Z5171,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2334,Z5982,Z2334,Z2334⟩⟩,⟨⟨(R u68 Z166 68),Z3427,(R Z7349 u46 46),(R u68 Z166 68)⟩,⟨(R Z969 u91 91),Z4398,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1790 u39 39),(R Z5373 u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2507,Z6236,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z371 68),Z3641,Z7567,(R u68 Z371 68)⟩,⟨Z1125,Z4696,Z1125,Z1125⟩,⟨Z1974,(R (R (R Z5485 u27 27) u91 91) u124 124),Z1974,Z1974⟩,⟨Z2699,Z6422,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z590 68),Z3829,(R Z7791 u46 46),(R u68 Z590 68)⟩,⟨Z1291,(R (R Z5026 u15 15) u124 124),Z1291,Z1291⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5758 u106 106) u124 124),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u117 Z2845 117),Z6646,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z3232 u61 61) u64 64),Z7034,(R u65 Z22 65)⟩,⟨(R u78 Z788 78),(R Z4244 u124 124),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u96 Z1634 96),(R (R Z5214 u27 27) u91 91),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2413,Z6042,Z2413,Z2413⟩⟩,⟨⟨(R u65 Z202 65),Z3491,(R Z7419 u46 46),(R u65 Z202 65)⟩,⟨(R u68 Z1008 68),(R Z4556 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),Z5403,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2599,Z6284,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z424 65),Z3708,Z7630,(R u65 Z424 65)⟩,⟨Z1156,(R (R (R Z4922 u15 15) u27 27) u91 91),Z1156,Z1156⟩,⟨(R u103 Z2022 103),(R (R (R Z5507 u27 27) u91 91) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2731 53),Z6486,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3873,(R Z7843 u46 46),(R u78 Z633 78)⟩,⟨Z1329,(R Z5050 u15 15),Z1329,Z1329⟩,⟨Z2220,(R (R Z5783 u106 106) u124 124),Z2220,Z2220⟩,⟨Z2897,(R Z6694 u46 46),Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3325,(R Z7163 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z854 65),(R (R Z4322 u27 27) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1653 96),(R (R Z5274 u106 106) u124 124),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2446,Z6112,Z2446,Z2446⟩⟩,⟨⟨(R Z254 u14 14),Z3546,Z7451,(R Z254 u14 14)⟩,⟨(R u117 Z1059 117),(R Z4587 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,(R (R Z5426 u27 27) u91 91),Z1871,Z1871⟩,⟨Z2634,Z6322,Z2634,Z2634⟩⟩,⟨⟨(R Z490 u106 106),Z3739,Z7685,(R Z490 u106 106)⟩,⟨Z1181,(R (R (R Z4957 u15 15) u27 27) u91 91),Z1181,Z1181⟩,⟨(R u103 Z2058 103),Z5559,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2750 117),Z6542,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z688 78),Z3938,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z5092 u27 27) u91 91) u106 106),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2241,(R Z5815 u124 124),Z2241,Z2241⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z6826,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3380,Z7248,(R u4 Z146 4)⟩,⟨Z913,(R (R Z4345 u27 27) u91 91),Z913,Z913⟩,⟨Z1734,(R (R Z5320 u27 27) u91 91),Z1734,Z1734⟩,⟨(R u128 Z2486 128),Z6174,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨Z328,Z3591,Z7501,Z328⟩,⟨Z1101,(R Z4640 u124 124),Z1101,Z1101⟩,⟨(R Z1945 u46 46),(R (R (R Z5467 u27 27) u91 91) u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2674,Z6361,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z554 4),Z3786,Z7754,(R u4 Z554 4)⟩,⟨(R u96 Z1219 96),(R Z4996 u15 15),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2093 57),Z5681,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2785 117),Z6580,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4108 u15 15),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1498,Z5130,Z1498,Z1498⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5851 u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 Z2945 121),Z6910,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3078 u58 58) u64 64),Z6995,(R u1 Z9 1)⟩,⟨Z755,Z4186,Z755,Z755⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R Z5180 u124 124),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨Z2345,Z5994,Z2345,Z2345⟩⟩,⟨⟨(R u68 Z170 68),Z3445,Z7367,(R u68 Z170 68)⟩,⟨(R u4 Z978 4),Z4480,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1799,(R (R Z5379 u106 106) u124 124),Z1799,Z1799⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6246,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),Z3647,(R Z7584 u46 46),(R u68 Z378 68)⟩,⟨Z1129,Z4708,Z1129,Z1129⟩,⟨(R u103 Z2005 103),(R (R Z5490 u27 27) u91 91),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R Z2714 u124 124),(R Z6434 u46 46),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z618,Z3837,Z7809,Z618⟩,⟨Z1300,(R Z5031 u15 15),Z1300,Z1300⟩,⟨Z2195,(R Z5767 u106 106),Z2195,Z2195⟩,⟨Z2859,(R Z6660 u46 46),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3237 u61 61),Z7071,(R u65 Z28 65)⟩,⟨(R u78 Z797 78),(R (R Z4254 u27 27) u91 91),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5218 u27 27) u91 91),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u103 Z2432 103),Z6058,(R u103 Z2432 103),(R u103 Z2432 103)⟩⟩,⟨⟨(R u65 Z212 65),Z3498,Z7429,(R u65 Z212 65)⟩,⟨(R u68 Z1015 68),(R Z4563 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),Z5408,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2606,Z6298,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z431 65),Z3719,Z7647,(R u65 Z431 65)⟩,⟨Z1163,(R Z4932 u15 15),Z1163,Z1163⟩,⟨(R u103 Z2026 103),Z5531,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2737 117),Z6506,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z639,Z3877,Z639,Z639⟩,⟨Z1337,Z5069,Z1337,Z1337⟩,⟨Z2224,Z5792,Z2224,Z2224⟩,⟨Z2901,Z6725,Z2901,Z2901⟩⟩⟩,⟨⟨⟨Z88,Z3341,Z7185,Z88⟩,⟨Z879,(R (R (R Z4330 u27 27) u91 91) u106 106),Z879,Z879⟩,⟨(R u65 Z1689 65),(R Z5282 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,Z6126,Z2459,Z2459⟩⟩,⟨⟨(R u78 Z269 78),Z3551,Z7458,(R u78 Z269 78)⟩,⟨(R u117 Z1067 117),Z4599,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R (R Z5444 u27 27) u91 91) u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2646,Z6330,Z2646,Z2646⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3758,Z7694,(R (R Z518 u15 15) u27 27)⟩,⟨Z1192,(R (R (R Z4961 u15 15) u27 27) u91 91),Z1192,Z1192⟩,⟨(R u103 Z2064 103),Z5571,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2754 53),Z6549,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z692 78),(R (R (R Z4061 u15 15) u27 27) u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1453,(R (R Z5096 u27 27) u91 91),Z1453,Z1453⟩,⟨Z2248,(R Z5825 u124 124),Z2248,Z2248⟩,⟨(R u121 Z2933 121),Z6839,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3386,Z7262,(R u4 Z153 4)⟩,⟨Z917,(R (R Z4349 u27 27) u91 91),Z917,Z917⟩,⟨Z1739,(R (R (R Z5324 u27 27) u91 91) u124 124),Z1739,Z1739⟩,⟨(R u128 Z2490 128),Z6193,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u4 Z340 4),Z3596,Z7512,(R u4 Z340 4)⟩,⟨Z1105,Z4670,Z1105,Z1105⟩,⟨Z1957,(R (R (R Z5472 u27 27) u91 91) u106 106),Z1957,Z1957⟩,⟨Z2679,Z6374,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z561 4),Z3794,(R Z7759 u46 46),(R u4 Z561 4)⟩,⟨(R u96 Z1228 96),(R Z5001 u15 15),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2102 57),Z5694,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2807 53),Z6594,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z737,(R Z4120 u15 15),Z737,Z737⟩,⟨(R u62 Z1507 62),(R Z5150 u106 106),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2293 u124 124),Z5859,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z3000 57),Z6934,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z7009,(R u1 Z13 1)⟩,⟨(R (R Z780 u14 14) u15 15),(R (R Z4196 u27 27) u91 91),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u96 Z1587 96),(R Z5191 u124 124),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u78 Z2378 78),Z6008,(R u78 Z2378 78),(R u78 Z2378 78)⟩⟩,⟨⟨(R u68 Z174 68),Z3471,Z7389,(R u68 Z174 68)⟩,⟨(R u4 Z986 4),Z4496,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z1808 103),Z5385,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6258,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3675,Z7595,(R u1 Z389 1)⟩,⟨Z1136,(R Z4728 u124 124),Z1136,Z1136⟩,⟨(R u103 Z2010 103),(R (R Z5495 u27 27) u91 91),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2718 u124 124),Z6453,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3854,Z7821,(R (R Z622 u14 14) u15 15)⟩,⟨(R Z1311 u58 58),(R Z5036 u15 15),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2206,(R Z5773 u106 106),Z2206,Z2206⟩,⟨(R Z2881 u64 64),(R Z6673 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R u96 Z3299 96) 128),(R Z7091 u46 46),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),Z4291,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5248 u106 106),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u103 Z2438 103),Z6074,(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u65 Z219 65),Z3505,Z7436,(R u65 Z219 65)⟩,⟨(R u53 Z1027 53),(R Z4571 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1854 68),Z5414,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2610,Z6306,Z2610,Z2610⟩⟩,⟨⟨Z456,Z3727,Z7657,Z456⟩,⟨Z1169,(R Z4940 u15 15),Z1169,Z1169⟩,⟨Z2030,(R (R Z5548 u106 106) u124 124),Z2030,Z2030⟩,⟨(R u117 Z2741 117),(R Z6518 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z651,Z3881,Z651,Z651⟩,⟨Z1394,Z5080,Z1394,Z1394⟩,⟨Z2233,Z5803,Z2233,Z2233⟩,⟨(R u128 Z2905 128),Z6781,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3355,Z7200,(R u4 (R u1 Z92 1) 4)⟩,⟨Z888,(R (R Z4335 u27 27) u91 91),Z888,Z888⟩,⟨Z1706,Z5298,Z1706,Z1706⟩,⟨(R (R Z2475 u46 46) u64 64),Z6142,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3570,(R Z7470 u46 46),(R (R Z303 u15 15) u39 39)⟩,⟨Z1082,Z4608,Z1082,Z1082⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5448 u27 27) u91 91),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2661,(R Z6336 u46 46),Z2661,Z2661⟩⟩,⟨⟨(R Z540 u91 91),Z3762,Z7724,(R Z540 u91 91)⟩,⟨Z1205,(R (R Z4969 u15 15) u106 106),Z1205,Z1205⟩,⟨Z2068,(R Z5663 u106 106),Z2068,Z2068⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6554 u46 46),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4068 u15 15),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1471 u61 61),(R (R Z5101 u27 27) u91 91),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2258,Z5831,Z2258,Z2258⟩,⟨(R u121 Z2937 121),Z6851,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3413,(R Z7279 u46 46),(R u4 Z157 4)⟩,⟨(R Z941 u27 27),(R (R Z4356 u27 27) u91 91),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1761,Z5332,Z1761,Z1761⟩,⟨(R u128 Z2494 128),Z6210,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R u4 Z347 4),Z3611,Z7525,(R u4 Z347 4)⟩,⟨Z1115,Z4678,Z1115,Z1115⟩,⟨Z1963,(R (R Z5476 u27 27) u91 91),Z1963,Z1963⟩,⟨Z2684,Z6390,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z574 68),Z3800,Z7770,(R u68 Z574 68)⟩,⟨(R u57 Z1254 57),(R (R Z5017 u15 15) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2126 121),Z5701,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2819 53),(R Z6614 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z743,(R (R Z4130 u27 27) u91 91),Z743,Z743⟩,⟨(R u96 Z1527 96),(R Z5156 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2310,Z5954,Z2310,Z2310⟩,⟨(R u57 Z3011 57),Z6943,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R Z7023 u46 46),(R u1 Z17 1)⟩,⟨(R (R Z784 u14 14) u32 32),Z4219,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1594,(R (R Z5208 u27 27) u91 91),Z1594,Z1594⟩,⟨Z2401,Z6018,Z2401,Z2401⟩⟩,⟨⟨(R u1 Z181 1),Z3477,Z7400,(R u1 Z181 1)⟩,⟨(R u68 Z999 68),Z4509,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z5390,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2581 u58 58),Z6272,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u1 Z398 1),Z3691,(R Z7623 u46 46),(R u1 Z398 1)⟩,⟨Z1151,(R (R Z4911 u15 15) u106 106),Z1151,Z1151⟩,⟨(R u103 Z2014 103),(R (R (R Z5500 u27 27) u91 91) u124 124),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2725 53),Z6470,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z628 78),Z3861,(R Z7833 u46 46),(R u78 Z628 78)⟩,⟨Z1322,(R (R Z5044 u15 15) u124 124),Z1322,Z1322⟩,⟨Z2213,(R Z5778 u106 106),Z2213,Z2213⟩,⟨(R u128 Z2893 128),Z6680,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3317,Z7132,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z840 65),(R (R Z4313 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1649 96),(R Z5269 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u103 Z2442 103),Z6090,(R u103 Z2442 103),(R u103 Z2442 103)⟩⟩,⟨⟨(R Z249 u14 14),Z3534,Z7447,(R Z249 u14 14)⟩,⟨(R u53 Z1043 53),(R (R Z4579 u106 106) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1862 68),(R (R Z5422 u27 27) u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2620,Z6312,Z2620,Z2620⟩⟩,⟨⟨(R Z466 u14 14),Z3733,(R Z7678 u46 46),(R Z466 u14 14)⟩,⟨Z1177,(R Z4951 u15 15),Z1177,Z1177⟩,⟨(R Z2052 u39 39),Z5553,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2745 117),Z6533,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z683 78),Z3885,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5084,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2237,(R Z5808 u124 124),Z2237,Z2237⟩,⟨(R u57 Z2922 57),Z6800,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3373,Z7238,(R u68 (R u65 Z118 65) 68)⟩,⟨Z901,(R (R Z4339 u27 27) u91 91),Z901,Z901⟩,⟨Z1723,(R (R Z5315 u27 27) u91 91),Z1723,Z1723⟩,⟨Z2481,(R Z6154 u46 46),Z2481,Z2481⟩⟩,⟨⟨(R u103 Z317 103),Z3585,Z7480,(R u103 Z317 103)⟩,⟨Z1093,Z4624,Z1093,Z1093⟩,⟨(R u117 Z1917 117),(R (R Z5453 u27 27) u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2667,Z6344,Z2667,Z2667⟩⟩,⟨⟨(R Z545 u91 91),Z3778,Z7735,(R Z545 u91 91)⟩,⟨(R u96 Z1210 96),(R (R Z4976 u15 15) u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2082,(R (R Z5669 u106 106) u124 124),Z2082,Z2082⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6561,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4092 u15 15),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1487,Z5108,Z1487,Z1487⟩,⟨Z2266,Z5842,Z2266,Z2266⟩,⟨(R u121 Z2941 121),Z6871,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3420,(R Z7288 u46 46),(R u68 Z162 68)⟩,⟨(R Z964 u91 91),(R (R Z4367 u27 27) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1765,(R Z5353 u106 106),Z1765,Z1765⟩,⟨Z2498,Z6222,Z2498,Z2498⟩⟩,⟨⟨(R u68 Z361 68),Z3632,Z7533,(R u68 Z361 68)⟩,⟨Z1119,(R Z4683 u124 124),Z1119,Z1119⟩,⟨Z1970,(R (R Z5481 u27 27) u91 91),Z1970,Z1970⟩,⟨Z2693,Z6408,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z583 68),Z3823,Z7785,(R u68 Z583 68)⟩,⟨(R u121 Z1279 121),(R Z5022 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,(R Z5754 u106 106),Z2151,Z2151⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6634,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z747,Z4143,Z747,Z747⟩,⟨(R u78 Z1534 78),(R Z5162 u124 124),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5970,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u121 Z3039 121),(R Z6967 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3073 u58 58) u64 64),Z6985,(R u1 Z5 1)⟩,⟨Z752,Z4175,Z752,Z752⟩,⟨Z1553,Z5177,Z1553,Z1553⟩,⟨Z2336,Z5986,Z2336,Z2336⟩⟩,⟨⟨(R u68 Z167 68),Z3428,Z7353,(R u68 Z167 68)⟩,⟨Z970,Z4406,Z970,Z970⟩,⟨(R Z1791 u39 39),(R Z5375 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6238,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),Z3642,Z7573,(R u68 Z372 68)⟩,⟨Z1126,(R Z4700 u124 124),Z1126,Z1126⟩,⟨Z1975,(R (R Z5487 u27 27) u91 91),Z1975,Z1975⟩,⟨Z2704,Z6426,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z592 68),Z3830,Z7803,(R u68 Z592 68)⟩,⟨Z1294,(R Z5028 u15 15),Z1294,Z1294⟩,⟨Z2189,(R Z5760 u106 106),Z2189,Z2189⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6654,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3233 u61 61) u64 64),Z7048,(R u65 Z24 65)⟩,⟨(R u96 Z790 96),Z4250,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5215 u27 27) u91 91),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R (R Z2426 u15 15) u39 39),Z6046,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩⟩,⟨⟨(R u65 Z206 65),Z3493,Z7421,(R u65 Z206 65)⟩,⟨(R u68 Z1010 68),(R Z4560 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),Z5404,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2601,Z6286,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z427 65),Z3710,Z7633,(R u65 Z427 65)⟩,⟨Z1158,(R Z4923 u15 15),Z1158,Z1158⟩,⟨(R u103 Z2023 103),(R Z5522 u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2732 53),Z6493,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3874,(R Z7844 u46 46),(R u78 Z634 78)⟩,⟨Z1330,(R Z5053 u15 15),Z1330,Z1330⟩,⟨Z2221,(R Z5785 u106 106),Z2221,Z2221⟩,⟨Z2898,Z6702,Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3327,Z7164,(R u68 (R u65 Z63 65) 68)⟩,⟨Z864,(R (R Z4323 u27 27) u91 91),Z864,Z864⟩,⟨Z1659,(R Z5276 u106 106),Z1659,Z1659⟩,⟨(R u103 Z2447 103),Z6114,(R u103 Z2447 103),(R u103 Z2447 103)⟩⟩,⟨⟨(R u78 Z262 78),Z3547,Z7455,(R u78 Z262 78)⟩,⟨(R u117 Z1062 117),(R Z4588 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1879 53),(R (R Z5427 u27 27) u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2635,Z6326,Z2635,Z2635⟩⟩,⟨⟨Z493,Z3750,Z7691,Z493⟩,⟨Z1182,(R (R (R Z4958 u15 15) u27 27) u91 91),Z1182,Z1182⟩,⟨(R u103 Z2059 103),Z5560,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2751 117),Z6545,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4052 u15 15),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1447,(R (R Z5093 u27 27) u91 91),Z1447,Z1447⟩,⟨Z2242,Z5817,Z2242,Z2242⟩,⟨(R u121 Z2930 121),Z6829,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3382,Z7252,(R u4 Z147 4)⟩,⟨Z914,(R (R Z4346 u27 27) u91 91),Z914,Z914⟩,⟨Z1735,(R (R Z5321 u27 27) u91 91),Z1735,Z1735⟩,⟨Z2487,Z6176,Z2487,Z2487⟩⟩,⟨⟨Z334,Z3593,(R Z7508 u46 46),Z334⟩,⟨Z1102,Z4646,Z1102,Z1102⟩,⟨(R Z1948 u46 46),(R (R (R Z5468 u27 27) u91 91) u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2675,Z6362,Z2675,Z2675⟩⟩,⟨⟨(R u4 Z555 4),Z3787,(R Z7755 u46 46),(R u4 Z555 4)⟩,⟨(R u96 Z1222 96),(R Z4997 u15 15),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2095 57),Z5682,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2786 117),Z6582,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z732,(R (R Z4112 u15 15) u124 124),Z732,Z732⟩,⟨Z1499,Z5132,Z1499,Z1499⟩,⟨(R Z2290 u106 106),Z5853,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2981 121),(R Z6913 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u121 (R u117 Z3142 117) 121),Z6996,(R u1 Z10 1)⟩,⟨Z756,Z4187,Z756,Z756⟩,⟨(R u96 Z1581 96),Z5183,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2346,Z5998,Z2346,Z2346⟩⟩,⟨⟨(R u68 Z171 68),Z3446,(R Z7379 u46 46),(R u68 Z171 68)⟩,⟨(R u4 Z980 4),Z4484,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z1802 103),(R Z5381 u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6250,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),Z3649,Z7586,(R u68 Z379 68)⟩,⟨Z1130,Z4718,Z1130,Z1130⟩,⟨(R u103 Z2007 103),(R (R (R Z5491 u27 27) u91 91) u124 124),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2715,Z6438,Z2715,Z2715⟩⟩,⟨⟨Z619,Z3839,Z7810,Z619⟩,⟨Z1302,(R Z5032 u15 15),Z1302,Z1302⟩,⟨Z2196,(R Z5768 u106 106),Z2196,Z2196⟩,⟨Z2865,Z6662,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 Z3245 128),Z7072,(R u65 Z29 65)⟩,⟨(R u96 (R u78 Z798 78) 96),(R (R Z4256 u27 27) u91 91),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R (R Z5219 u27 27) u91 91) u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2434,Z6061,Z2434,Z2434⟩⟩,⟨⟨(R u65 Z213 65),Z3500,(R Z7430 u46 46),(R u65 Z213 65)⟩,⟨(R u68 Z1016 68),(R Z4565 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),(R Z5409 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2607,Z6300,Z2607,Z2607⟩⟩,⟨⟨Z436,Z3722,(R Z7648 u46 46),Z436⟩,⟨Z1165,(R Z4936 u15 15),Z1165,Z1165⟩,⟨(R u103 Z2027 103),(R Z5542 u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2738 117),Z6510,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z641,Z3878,Z641,Z641⟩,⟨Z1338,(R (R Z5073 u27 27) u91 91),Z1338,Z1338⟩,⟨Z2225,Z5795,Z2225,Z2225⟩,⟨(R u128 Z2902 128),Z6734,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3351,Z7191,(R u4 (R u1 Z89 1) 4)⟩,⟨Z882,(R (R (R Z4332 u27 27) u91 91) u106 106),Z882,Z882⟩,⟨(R u65 Z1692 65),Z5284,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,Z6129,Z2461,Z2461⟩⟩,⟨⟨(R u78 Z274 78),Z3563,Z7461,(R u78 Z274 78)⟩,⟨(R u117 Z1069 117),Z4600,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),(R (R Z5445 u27 27) u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2648,Z6332,Z2648,Z2648⟩⟩,⟨⟨Z523,Z3759,Z7700,Z523⟩,⟨Z1195,(R (R (R Z4962 u15 15) u27 27) u91 91),Z1195,Z1195⟩,⟨(R u103 Z2065 103),Z5572,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6550,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u78 Z693 78),(R (R (R Z4062 u15 15) u27 27) u91 91),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1459,(R (R Z5097 u27 27) u91 91),Z1459,Z1459⟩,⟨Z2254,Z5827,Z2254,Z2254⟩,⟨(R u121 Z2934 121),Z6842,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3388,Z7269,(R u4 Z154 4)⟩,⟨Z924,(R (R Z4350 u27 27) u91 91),Z924,Z924⟩,⟨Z1744,(R (R Z5326 u27 27) u91 91),Z1744,Z1744⟩,⟨Z2491,Z6194,Z2491,Z2491⟩⟩,⟨⟨(R u4 Z341 4),Z3599,Z7516,(R u4 Z341 4)⟩,⟨Z1108,Z4674,Z1108,Z1108⟩,⟨Z1959,(R (R Z5473 u27 27) u91 91),Z1959,Z1959⟩,⟨Z2680,Z6378,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z563 4),Z3795,Z7760,(R u4 Z563 4)⟩,⟨Z1231,(R (R Z5012 u15 15) u106 106),Z1231,Z1231⟩,⟨(R u121 Z2121 121),(R Z5695 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2808 53),Z6602,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z738,Z4126,Z738,Z738⟩,⟨(R u62 Z1509 62),(R Z5152 u106 106),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2294 u106 106) u124 124),Z5865,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z3001 57),Z6940,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z7017,(R u1 Z14 1)⟩,⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4198,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1588 96),(R (R Z5193 u27 27) u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u78 Z2383 78),Z6009,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨Z175,Z3472,(R Z7392 u46 46),Z175⟩,⟨(R u4 Z987 4),Z4499,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,Z5386,Z1815,Z1815⟩,⟨Z2560,Z6262,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z392 1),Z3677,Z7600,(R u1 Z392 1)⟩,⟨Z1137,(R Z4905 u15 15),Z1137,Z1137⟩,⟨(R u103 Z2011 103),(R (R (R Z5496 u27 27) u91 91) u124 124),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2721 53),Z6454,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3858,Z7824,(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1313 u58 58),(R Z5041 u15 15),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2207,(R Z5774 u106 106),Z2207,Z2207⟩,⟨(R Z2883 u64 64),(R Z6674 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 (R u96 Z3300 96) 128),Z7122,(R u65 Z33 65)⟩,⟨(R u1 Z823 1),Z4295,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1646 96),Z5249,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2439,Z6078,Z2439,Z2439⟩⟩,⟨⟨Z225,Z3506,Z7439,Z225⟩,⟨(R u53 Z1032 53),(R Z4572 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1857 68),(R Z5416 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2611,Z6308,Z2611,Z2611⟩⟩,⟨⟨(R Z461 u14 14),Z3729,Z7667,(R Z461 u14 14)⟩,⟨Z1172,(R (R Z4942 u15 15) u106 106),Z1172,Z1172⟩,⟨Z2044,(R Z5550 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2742 117),Z6522,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z679 78),Z3882,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1409,Z5081,Z1409,Z1409⟩,⟨Z2234,(R Z5804 u124 124),Z2234,Z2234⟩,⟨Z2908,Z6787,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3357,Z7212,(R u68 (R u65 Z115 65) 68)⟩,⟨Z895,(R (R Z4336 u27 27) u91 91),Z895,Z895⟩,⟨Z1712,Z5309,Z1712,Z1712⟩,⟨(R (R Z2477 u46 46) u64 64),Z6146,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R Z304 u39 39),Z3581,Z7472,(R Z304 u39 39)⟩,⟨Z1087,(R Z4612 u124 124),Z1087,Z1087⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z5449 u27 27) u91 91),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2662,Z6338,Z2662,Z2662⟩⟩,⟨⟨Z541,Z3763,(R Z7727 u46 46),Z541⟩,⟨(R Z1207 u32 32),(R Z4970 u15 15),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2070,(R Z5665 u106 106),Z2070,Z2070⟩,⟨(R u53 Z2759 53),Z6557,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4076 u15 15),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R Z1472 u61 61),Z5103,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2259,Z5834,Z2259,Z2259⟩,⟨(R u121 Z2938 121),Z6853,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3415,Z7280,(R u4 Z158 4)⟩,⟨(R Z942 u27 27),(R (R (R Z4358 u27 27) u91 91) u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1762 u106 106),Z5333,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2495,Z6212,Z2495,Z2495⟩⟩,⟨⟨(R u4 Z351 4),Z3613,Z7526,(R u4 Z351 4)⟩,⟨Z1116,Z4679,Z1116,Z1116⟩,⟨Z1965,(R (R Z5477 u27 27) u91 91),Z1965,Z1965⟩,⟨Z2689,Z6394,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z577 68),Z3801,Z7782,(R u68 Z577 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z5018 u15 15) u106 106) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),(R Z5702 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2821 53),Z6618,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z744,(R (R Z4131 u27 27) u91 91),Z744,Z744⟩,⟨(R u96 Z1528 96),Z5157,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5958,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u57 Z3013 57),Z6944,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3211,(R Z7027 u46 46),(R u1 Z18 1)⟩,⟨(R u78 Z785 78),Z4220,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1595,(R (R Z5210 u27 27) u91 91),Z1595,Z1595⟩,⟨Z2402,Z6020,Z2402,Z2402⟩⟩,⟨⟨(R u1 Z186 1),Z3483,Z7401,(R u1 Z186 1)⟩,⟨(R u68 Z1002 68),Z4510,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z5393,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2582 u58 58),Z6274,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u1 Z404 1),Z3692,Z7624,(R u1 Z404 1)⟩,⟨Z1152,(R Z4915 u15 15),Z1152,Z1152⟩,⟨(R u103 Z2016 103),(R (R Z5502 u27 27) u91 91),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2726 53),Z6474,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z629 78),Z3862,Z7835,(R u78 Z629 78)⟩,⟨Z1325,(R Z5046 u15 15),Z1325,Z1325⟩,⟨Z2216,(R Z5779 u106 106),Z2216,Z2216⟩,⟨(R u128 Z2894 128),Z6682,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3319,(R Z7133 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z843 65),(R (R Z4314 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5270 u106 106),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2443,Z6094,Z2443,Z2443⟩⟩,⟨⟨(R Z250 u14 14),Z3536,Z7448,(R Z250 u14 14)⟩,⟨(R u117 Z1053 117),(R (R Z4580 u106 106) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1863 68),(R (R Z5423 u27 27) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2621,Z6314,Z2621,Z2621⟩⟩,⟨⟨(R u78 Z467 78),Z3735,Z7679,(R u78 Z467 78)⟩,⟨Z1178,(R (R (R Z4952 u15 15) u27 27) u91 91),Z1178,Z1178⟩,⟨(R Z2053 u39 39),Z5555,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2747 117),Z6537,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z685 78),Z3886,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1420 u32 32),Z5087,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2238,Z5810,Z2238,Z2238⟩,⟨(R u57 Z2926 57),Z6803,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3375,Z7243,(R u4 Z143 4)⟩,⟨Z905,(R (R Z4340 u27 27) u91 91),Z905,Z905⟩,⟨Z1724,(R (R (R Z5317 u27 27) u91 91) u106 106),Z1724,Z1724⟩,⟨(R u128 Z2483 128),Z6160,(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨Z321,Z3586,(R Z7483 u46 46),Z321⟩,⟨Z1097,Z4631,Z1097,Z1097⟩,⟨Z1924,(R (R (R Z5464 u27 27) u91 91) u106 106),Z1924,Z1924⟩,⟨Z2668,Z6350,Z2668,Z2668⟩⟩,⟨⟨Z546,Z3780,Z7736,Z546⟩,⟨Z1212,(R Z4978 u15 15),Z1212,Z1212⟩,⟨Z2083,Z5672,Z2083,Z2083⟩,⟨(R u117 Z2780 117),Z6562,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4096 u15 15),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1495,(R Z5112 u124 124),Z1495,Z1495⟩,⟨Z2267,Z5843,Z2267,Z2267⟩,⟨(R u121 Z2942 121),(R Z6874 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3422,Z7290,(R u68 Z163 68)⟩,⟨Z966,(R (R Z4368 u27 27) u91 91),Z966,Z966⟩,⟨(R Z1787 u39 39),Z5354,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u128 Z2499 128),Z6224,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u68 Z365 68),Z3633,Z7536,(R u68 Z365 68)⟩,⟨Z1121,Z4690,Z1121,Z1121⟩,⟨Z1971,(R (R Z5482 u27 27) u91 91),Z1971,Z1971⟩,⟨Z2695,Z6409,Z2695,Z2695⟩⟩,⟨⟨(R u68 Z586 68),Z3826,(R Z7787 u46 46),(R u68 Z586 68)⟩,⟨(R u121 Z1280 121),(R Z5023 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5755 u106 106),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u117 Z2836 117),Z6636,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z748,Z4166,Z748,Z748⟩,⟨(R u96 Z1537 96),Z5164,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2323,Z5972,Z2323,Z2323⟩,⟨(R (R Z3050 u91 91) u124 124),Z6976,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3074 u58 58) u64 64),(R Z6988 u46 46),(R u1 Z7 1)⟩,⟨Z753,(R Z4179 u124 124),Z753,Z753⟩,⟨Z1568,Z5178,Z1568,Z1568⟩,⟨Z2342,Z5989,Z2342,Z2342⟩⟩,⟨⟨(R u68 Z168 68),Z3430,Z7356,(R u68 Z168 68)⟩,⟨(R u4 Z973 4),Z4417,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z1792 103),(R Z5376 u106 106),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6242,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z373 68),Z3644,(R Z7574 u46 46),(R u68 Z373 68)⟩,⟨Z1127,Z4705,Z1127,Z1127⟩,⟨Z1976,(R (R Z5488 u27 27) u91 91),Z1976,Z1976⟩,⟨Z2705,Z6430,Z2705,Z2705⟩⟩,⟨⟨Z595,Z3833,Z7806,Z595⟩,⟨Z1296,(R Z5029 u15 15),Z1296,Z1296⟩,⟨Z2191,(R Z5761 u106 106),Z2191,Z2191⟩,⟨(R u117 Z2847 117),Z6656,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3234 u61 61) u64 64),Z7050,(R u65 Z25 65)⟩,⟨(R u96 Z794 96),Z4252,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u96 Z1637 96),(R (R Z5216 u27 27) u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u103 Z2429 103),Z6050,(R u103 Z2429 103),(R u103 Z2429 103)⟩⟩,⟨⟨(R u65 Z207 65),Z3495,Z7424,(R u65 Z207 65)⟩,⟨(R u68 Z1012 68),(R Z4561 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),(R Z5405 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2602,Z6294,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z428 65),Z3712,(R Z7639 u46 46),(R u65 Z428 65)⟩,⟨Z1161,(R (R Z4927 u15 15) u106 106),Z1161,Z1161⟩,⟨(R u103 Z2024 103),Z5524,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2735 53),Z6494,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3875,Z7846,(R u78 Z635 78)⟩,⟨Z1335,(R (R Z5055 u15 15) u124 124),Z1335,Z1335⟩,⟨Z2222,(R (R Z5787 u106 106) u124 124),Z2222,Z2222⟩,⟨(R u128 Z2899 128),Z6716,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3331,(R Z7167 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z873,(R (R Z4324 u27 27) u91 91),Z873,Z873⟩,⟨(R u1 Z1663 1),Z5277,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2450,Z6118,Z2450,Z2450⟩⟩,⟨⟨(R u78 Z263 78),Z3548,Z7456,(R u78 Z263 78)⟩,⟨(R u117 Z1064 117),Z4592,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1888 53),(R (R (R Z5428 u27 27) u91 91) u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2637,Z6328,Z2637,Z2637⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3754,Z7692,(R (R Z514 u15 15) u27 27)⟩,⟨Z1186,(R (R (R Z4959 u15 15) u27 27) u91 91),Z1186,Z1186⟩,⟨(R u103 Z2061 103),(R Z5563 u124 124),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2752 117),Z6546,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4054 u15 15),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1448,(R (R Z5094 u27 27) u91 91),Z1448,Z1448⟩,⟨Z2243,Z5823,Z2243,Z2243⟩,⟨(R u121 Z2931 121),(R Z6835 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3384,(R Z7253 u46 46),(R u4 Z149 4)⟩,⟨Z915,(R (R Z4347 u27 27) u91 91),Z915,Z915⟩,⟨Z1736,(R (R Z5322 u27 27) u91 91),Z1736,Z1736⟩,⟨(R u128 Z2488 128),Z6186,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u4 Z335 4),Z3594,Z7509,(R u4 Z335 4)⟩,⟨Z1103,Z4648,Z1103,Z1103⟩,⟨(R Z1949 u46 46),(R (R (R Z5469 u27 27) u91 91) u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2677,Z6366,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z557 4),Z3789,Z7756,(R u4 Z557 4)⟩,⟨(R u96 Z1223 96),(R Z4998 u15 15),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2097 57),Z5683,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2789 117),Z6584,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z733,(R Z4117 u15 15),Z733,Z733⟩,⟨Z1500,Z5137,Z1500,Z1500⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5854 u124 124),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6914,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 (R u117 Z3148 117) 121),(R Z6997 u46 46),(R u1 Z11 1)⟩,⟨Z758,(R (R Z4194 u27 27) u91 91),Z758,Z758⟩,⟨(R u96 Z1582 96),(R Z5184 u124 124),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2347,Z6002,Z2347,Z2347⟩⟩,⟨⟨(R u68 Z172 68),Z3469,(R Z7384 u46 46),(R u68 Z172 68)⟩,⟨(R u4 Z982 4),Z4488,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z1803 103),Z5382,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6253,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z384,Z3651,Z7592,Z384⟩,⟨Z1134,Z4719,Z1134,Z1134⟩,⟨(R u103 Z2008 103),(R (R Z5493 u27 27) u91 91),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2716 u124 124),Z6442,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3840,(R Z7812 u46 46),(R (R Z620 u14 14) u15 15)⟩,⟨Z1305,(R (R Z5033 u15 15) u124 124),Z1305,Z1305⟩,⟨Z2198,(R Z5769 u106 106),Z2198,Z2198⟩,⟨Z2878,Z6664,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 Z3247 128),Z7087,(R u65 Z30 65)⟩,⟨(R u96 (R u78 Z800 78) 96),(R Z4275 u106 106),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5221 u27 27) u91 91),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u103 Z2435 103),Z6062,(R u103 Z2435 103),(R u103 Z2435 103)⟩⟩,⟨⟨(R u65 Z214 65),Z3501,Z7431,(R u65 Z214 65)⟩,⟨Z1018,(R Z4567 u106 106),Z1018,Z1018⟩,⟨(R u68 Z1851 68),Z5411,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2608,Z6302,Z2608,Z2608⟩⟩,⟨⟨Z440,Z3725,Z7649,Z440⟩,⟨Z1166,(R (R (R Z4937 u15 15) u27 27) u91 91),Z1166,Z1166⟩,⟨(R u103 Z2028 103),(R Z5544 u106 106),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2739 117),Z6512,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z644,Z3879,Z644,Z644⟩,⟨Z1339,Z5076,Z1339,Z1339⟩,⟨Z2228,Z5796,Z2228,Z2228⟩,⟨(R u128 Z2903 128),Z6745,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3352,Z7197,(R u4 (R u1 Z90 1) 4)⟩,⟨Z885,(R (R Z4333 u27 27) u91 91),Z885,Z885⟩,⟨(R u65 Z1694 65),Z5288,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,Z6130,Z2463,Z2463⟩⟩,⟨⟨Z277,Z3566,(R Z7464 u46 46),Z277⟩,⟨Z1070,Z4602,Z1070,Z1070⟩,⟨(R u117 Z1905 117),(R (R Z5446 u27 27) u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2649,(R Z6333 u46 46),Z2649,Z2649⟩⟩,⟨⟨Z526,Z3760,Z7702,Z526⟩,⟨Z1198,(R (R (R (R Z4963 u15 15) u27 27) u91 91) u124 124),Z1198,Z1198⟩,⟨(R u103 Z2066 103),Z5573,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2756 53),Z6552,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z694 78),(R (R (R Z4063 u15 15) u27 27) u91 91),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R Z1469 u61 61),(R (R Z5098 u27 27) u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2255,Z5828,Z2255,Z2255⟩,⟨(R u121 Z2935 121),Z6845,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3390,(R Z7274 u46 46),(R u4 Z155 4)⟩,⟨(R Z938 u27 27),(R (R Z4354 u27 27) u91 91),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1750,(R Z5330 u106 106),Z1750,Z1750⟩,⟨(R u128 Z2492 128),Z6202,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R u4 Z345 4),Z3603,(R Z7518 u46 46),(R u4 Z345 4)⟩,⟨Z1113,Z4675,Z1113,Z1113⟩,⟨Z1961,(R (R Z5474 u27 27) u91 91),Z1961,Z1961⟩,⟨Z2681,Z6382,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z564 4),Z3797,(R Z7763 u46 46),(R u4 Z564 4)⟩,⟨Z1235,(R (R Z5013 u15 15) u106 106),Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z5698,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2810 53),Z6606,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z740,Z4127,Z740,Z740⟩,⟨(R u62 Z1518 62),(R Z5153 u106 106),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2295,(R Z5867 u124 124),Z2295,Z2295⟩,⟨(R u57 Z3002 57),Z6941,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R Z7018 u46 46),(R u1 Z15 1)⟩,⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z4216 u106 106),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1589 96),Z5199,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u78 Z2389 78),Z6010,(R u78 Z2389 78),(R u78 Z2389 78)⟩⟩,⟨⟨(R u1 Z176 1),Z3473,(R Z7393 u46 46),(R u1 Z176 1)⟩,⟨(R u4 Z989 4),Z4500,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,(R Z5387 u124 124),Z1818,Z1818⟩,⟨Z2573,Z6266,Z2573,Z2573⟩⟩,⟨⟨(R u1 Z395 1),Z3689,(R Z7601 u46 46),(R u1 Z395 1)⟩,⟨Z1146,(R (R (R Z4906 u15 15) u27 27) u91 91),Z1146,Z1146⟩,⟨(R u103 Z2012 103),(R (R Z5498 u27 27) u91 91),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2722 53),Z6462,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z626 78),Z3859,Z7825,(R u78 Z626 78)⟩,⟨Z1316,(R Z5042 u15 15),Z1316,Z1316⟩,⟨Z2210,(R Z5775 u106 106),Z2210,Z2210⟩,⟨(R Z2884 u64 64),(R Z6676 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R u96 Z3310 96) 128),(R Z7124 u46 46),(R u65 Z34 65)⟩,⟨(R u1 Z825 1),Z4309,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5257,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2440,Z6082,Z2440,Z2440⟩⟩,⟨⟨Z228,Z3530,(R Z7440 u46 46),Z228⟩,⟨(R u53 Z1038 53),(R Z4573 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),(R (R Z5419 u27 27) u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2613,Z6309,Z2613,Z2613⟩⟩,⟨⟨(R Z462 u14 14),Z3730,(R Z7674 u46 46),(R Z462 u14 14)⟩,⟨Z1175,(R Z4944 u15 15),Z1175,Z1175⟩,⟨Z2045,Z5551,Z2045,Z2045⟩,⟨(R u117 Z2743 117),Z6524,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z680 78),Z3883,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1410,Z5082,Z1410,Z1410⟩,⟨Z2235,Z5806,Z2235,Z2235⟩,⟨(R u57 Z2920 57),(R Z6789 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3359,Z7224,(R u68 (R u65 Z116 65) 68)⟩,⟨Z897,(R (R Z4337 u27 27) u91 91),Z897,Z897⟩,⟨Z1718,(R Z5311 u124 124),Z1718,Z1718⟩,⟨(R (R Z2478 u46 46) u64 64),Z6148,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3582,(R Z7475 u46 46),(R (R Z306 u15 15) u39 39)⟩,⟨Z1088,Z4619,Z1088,Z1088⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z5450 u27 27) u91 91),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2665,Z6340,Z2665,Z2665⟩⟩,⟨⟨(R Z543 u91 91),Z3775,Z7730,(R Z543 u91 91)⟩,⟨(R Z1208 u32 32),(R Z4973 u15 15),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2071,(R Z5666 u106 106),Z2071,Z2071⟩,⟨(R u53 Z2760 53),Z6558,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4084 u15 15) u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1473 u61 61),(R Z5105 u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2261,Z5838,Z2261,Z2261⟩,⟨(R u121 Z2939 121),Z6869,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3417,(R Z7283 u46 46),(R u68 Z160 68)⟩,⟨Z944,(R (R Z4365 u27 27) u91 91),Z944,Z944⟩,⟨(R Z1763 u106 106),Z5334,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u128 Z2496 128),Z6214,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R u4 Z352 4),Z3620,(R Z7527 u46 46),(R u4 Z352 4)⟩,⟨Z1117,Z4680,Z1117,Z1117⟩,⟨Z1968,(R (R (R Z5478 u27 27) u91 91) u124 124),Z1968,Z1968⟩,⟨Z2690,Z6402,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z580 68),Z3803,(R Z7783 u46 46),(R u68 Z580 68)⟩,⟨(R u121 Z1270 121),(R (R Z5020 u15 15) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2131 u106 106),Z5704,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2833 117),Z6622,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z745,Z4134,Z745,Z745⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5159,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5962,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u121 Z3036 121),Z6952,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3230,(R Z7031 u46 46),(R u65 Z20 65)⟩,⟨(R u78 Z786 78),Z4224,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1599,(R (R (R Z5212 u27 27) u91 91) u106 106),Z1599,Z1599⟩,⟨Z2404,Z6022,Z2404,Z2404⟩⟩,⟨⟨(R u1 Z192 1),Z3488,(R Z7407 u46 46),(R u1 Z192 1)⟩,⟨(R u68 Z1004 68),Z4511,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),Z5396,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2585 u58 58),(R Z6278 u46 46),(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u65 Z415 65),Z3696,(R Z7627 u46 46),(R u65 Z415 65)⟩,⟨Z1153,(R Z4917 u15 15),Z1153,Z1153⟩,⟨(R u103 Z2018 103),(R (R (R Z5503 u27 27) u91 91) u124 124),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2728 53),(R Z6478 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3866,(R Z7837 u46 46),(R u78 Z631 78)⟩,⟨Z1327,(R Z5047 u15 15),Z1327,Z1327⟩,⟨Z2217,(R (R Z5780 u106 106) u124 124),Z2217,Z2217⟩,⟨Z2895,(R Z6690 u46 46),Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3321,Z7134,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z845 65),(R (R Z4315 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5272 u106 106),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u103 Z2444 103),Z6102,(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨Z251,Z3540,(R Z7449 u46 46),Z251⟩,⟨(R u117 Z1056 117),(R Z4585 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1864 68),(R (R Z5424 u27 27) u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2622,Z6318,Z2622,Z2622⟩⟩,⟨⟨(R u78 Z472 78),Z3737,(R Z7682 u46 46),(R u78 Z472 78)⟩,⟨Z1179,(R (R (R Z4954 u15 15) u27 27) u91 91),Z1179,Z1179⟩,⟨(R Z2055 u39 39),(R Z5556 u124 124),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2748 117),Z6538,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z3915 u27 27) u91 91),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u96 Z1431 96),(R (R Z5088 u27 27) u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2239,(R Z5811 u124 124),Z2239,Z2239⟩,⟨(R u57 Z2927 57),Z6823,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3376,(R Z7244 u46 46),(R u4 Z144 4)⟩,⟨Z908,(R (R Z4342 u27 27) u91 91),Z908,Z908⟩,⟨Z1726,(R (R Z5318 u27 27) u91 91),Z1726,Z1726⟩,⟨Z2484,Z6162,Z2484,Z2484⟩⟩,⟨⟨(R u103 Z322 103),Z3587,(R Z7484 u46 46),(R u103 Z322 103)⟩,⟨Z1098,Z4632,Z1098,Z1098⟩,⟨Z1928,(R (R (R Z5465 u27 27) u91 91) u106 106),Z1928,Z1928⟩,⟨Z2671,Z6354,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z548 4),Z3782,Z7738,(R u4 Z548 4)⟩,⟨(R u96 Z1213 96),(R Z4993 u15 15),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2086 57),Z5675,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2782 117),Z6570,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4103 u15 15),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1496,Z5114,Z1496,Z1496⟩,⟨Z2273,Z5846,Z2273,Z2273⟩,⟨(R u121 Z2943 121),(R Z6878 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3424,Z7297,(R u68 Z164 68)⟩,⟨(R Z967 u91 91),Z4374,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1788 u39 39),Z5358,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u128 Z2500 128),Z6226,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u68 Z366 68),Z3635,(R Z7557 u46 46),(R u68 Z366 68)⟩,⟨Z1123,Z4692,Z1123,Z1123⟩,⟨Z1972,(R (R Z5483 u27 27) u91 91),Z1972,Z1972⟩,⟨Z2696,Z6410,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z587 68),Z3827,Z7788,(R u68 Z587 68)⟩,⟨Z1288,(R Z5024 u15 15),Z1288,Z1288⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5756 u106 106),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u117 Z2843 117),(R Z6638 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z749,Z4167,Z749,Z749⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5166,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2325,Z5974,Z2325,Z2325⟩,⟨Z3060,Z6977,Z3060,Z3060⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3075 u58 58) u64 64),Z6992,(R u1 Z8 1)⟩,⟨Z754,Z4185,Z754,Z754⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5179,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2344,Z5990,Z2344,Z2344⟩⟩,⟨⟨(R u68 Z169 68),Z3441,Z7357,(R u68 Z169 68)⟩,⟨(R u4 Z976 4),Z4418,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z1796 103),(R Z5377 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6244,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),Z3645,Z7576,(R u68 Z377 68)⟩,⟨Z1128,Z4707,Z1128,Z1128⟩,⟨(R u103 Z2004 103),(R (R Z5489 u27 27) u91 91),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2713 u124 124),Z6432,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z599,Z3835,(R Z7808 u46 46),Z599⟩,⟨Z1299,(R Z5030 u15 15),Z1299,Z1299⟩,⟨Z2194,(R (R Z5765 u106 106) u124 124),Z2194,Z2194⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6658 u46 46),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3235 u61 61) u64 64),Z7068,(R u65 Z26 65)⟩,⟨(R u96 (R u78 Z796 78) 96),(R (R Z4253 u27 27) u91 91),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1638 96),(R (R Z5217 u27 27) u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2431,Z6054,Z2431,Z2431⟩⟩,⟨⟨(R u65 Z208 65),Z3496,Z7428,(R u65 Z208 65)⟩,⟨(R u68 Z1013 68),(R Z4562 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),Z5407,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2605,Z6296,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z430 65),Z3713,Z7641,(R u65 Z430 65)⟩,⟨Z1162,(R Z4928 u15 15),Z1162,Z1162⟩,⟨(R u103 Z2025 103),Z5526,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6502,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z637,Z3876,(R Z7849 u46 46),Z637⟩,⟨Z1336,(R (R Z5058 u27 27) u91 91),Z1336,Z1336⟩,⟨Z2223,Z5790,Z2223,Z2223⟩,⟨(R u128 Z2900 128),Z6719,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3337,(R Z7184 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z877,(R (R (R Z4329 u27 27) u91 91) u106 106),Z877,Z877⟩,⟨Z1680,Z5281,Z1680,Z1680⟩,⟨Z2454,Z6122,Z2454,Z2454⟩⟩,⟨⟨(R u78 Z268 78),Z3550,(R Z7457 u46 46),(R u78 Z268 78)⟩,⟨(R u117 Z1065 117),Z4596,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1891 53),(R (R Z5430 u27 27) u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2639,Z6329,Z2639,Z2639⟩⟩,⟨⟨(R Z515 u15 15),Z3756,(R Z7693 u46 46),(R Z515 u15 15)⟩,⟨Z1189,(R (R (R Z4960 u15 15) u27 27) u91 91),Z1189,Z1189⟩,⟨(R u103 Z2062 103),Z5565,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2753,Z6548,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z691 78),(R Z4056 u15 15),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1450,(R (R Z5095 u27 27) u91 91),Z1450,Z1450⟩,⟨Z2245,Z5824,Z2245,Z2245⟩,⟨(R u121 Z2932 121),Z6836,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3385,Z7254,(R u4 Z152 4)⟩,⟨Z916,(R (R Z4348 u27 27) u91 91),Z916,Z916⟩,⟨Z1738,(R (R Z5323 u27 27) u91 91),Z1738,Z1738⟩,⟨Z2489,Z6190,Z2489,Z2489⟩⟩,⟨⟨(R u4 Z339 4),Z3595,Z7510,(R u4 Z339 4)⟩,⟨Z1104,(R Z4662 u124 124),Z1104,Z1104⟩,⟨Z1951,(R (R (R (R Z5470 u27 27) u91 91) u106 106) u124 124),Z1951,Z1951⟩,⟨Z2678,Z6370,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z560 4),Z3793,Z7757,(R u4 Z560 4)⟩,⟨(R u96 Z1226 96),(R (R Z4999 u15 15) u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2100 57),Z5693,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2806,Z6592,Z2806,Z2806⟩⟩,⟨⟨Z736,(R Z4119 u15 15),Z736,Z736⟩,⟨Z1505,(R Z5148 u106 106),Z1505,Z1505⟩,⟨(R (R Z2292 u106 106) u124 124),Z5856,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z2999,(R Z6928 u46 46),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 (R u117 Z3149 117) 121),(R Z7005 u46 46),(R u1 Z12 1)⟩,⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4195 u27 27) u91 91),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1583 96),Z5189,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2376,Z6006,Z2376,Z2376⟩⟩,⟨⟨(R u68 Z173 68),Z3470,(R Z7388 u46 46),(R u68 Z173 68)⟩,⟨(R u4 Z984 4),Z4491,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,Z5383,Z1805,Z1805⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6254,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z387,Z3674,(R Z7593 u46 46),Z387⟩,⟨Z1135,Z4720,Z1135,Z1135⟩,⟨(R u103 Z2009 103),(R (R Z5494 u27 27) u91 91),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2717 u124 124),Z6450,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3841,Z7818,(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1310 u58 58),(R Z5035 u15 15),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2200,(R Z5770 u106 106),Z2200,Z2200⟩,⟨(R Z2880 u64 64),Z6666,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3263,Z7089,(R u65 Z31 65)⟩,⟨(R u1 Z814 1),Z4287,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1643 96),Z5234,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u103 Z2436 103),Z6070,(R u103 Z2436 103),(R u103 Z2436 103)⟩⟩,⟨⟨(R u65 Z218 65),Z3503,Z7434,(R u65 Z218 65)⟩,⟨Z1023,(R Z4569 u106 106),Z1023,Z1023⟩,⟨(R u68 Z1853 68),(R Z5412 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2609,Z6304,Z2609,Z2609⟩⟩,⟨⟨Z450,Z3726,(R Z7656 u46 46),Z450⟩,⟨Z1167,(R Z4938 u15 15),Z1167,Z1167⟩,⟨(R u103 Z2029 103),(R Z5547 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2740 117),Z6514,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z645,Z3880,Z645,Z645⟩,⟨Z1340,(R Z5078 u106 106),Z1340,Z1340⟩,⟨Z2230,Z5802,Z2230,Z2230⟩,⟨Z2904,Z6761,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3353,(R Z7198 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z887,(R (R Z4334 u27 27) u91 91),Z887,Z887⟩,⟨(R u65 Z1700 65),Z5291,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z6138,Z2472,Z2472⟩⟩,⟨⟨Z281,Z3568,Z7466,Z281⟩,⟨Z1076,Z4604,Z1076,Z1076⟩,⟨(R u117 Z1907 117),(R (R Z5447 u27 27) u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2660,(R Z6334 u46 46),Z2660,Z2660⟩⟩,⟨⟨Z532,Z3761,(R Z7723 u46 46),Z532⟩,⟨(R Z1203 u32 32),(R (R (R Z4965 u15 15) u27 27) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2067,(R Z5585 u124 124),Z2067,Z2067⟩,⟨(R u53 Z2757 53),(R Z6553 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z4064 u15 15) u27 27) u91 91),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1470 u61 61),(R (R (R Z5099 u27 27) u91 91) u124 124),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2256,(R Z5829 u124 124),Z2256,Z2256⟩,⟨(R u121 Z2936 121),Z6850,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3412,Z7275,(R u4 Z156 4)⟩,⟨Z940,(R (R Z4355 u27 27) u91 91),Z940,Z940⟩,⟨(R Z1760 u106 106),Z5331,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2493,Z6206,Z2493,Z2493⟩⟩,⟨⟨(R u4 Z346 4),Z3606,Z7520,(R u4 Z346 4)⟩,⟨Z1114,Z4676,Z1114,Z1114⟩,⟨Z1962,(R (R Z5475 u27 27) u91 91),Z1962,Z1962⟩,⟨Z2683,(R Z6386 u46 46),Z2683,Z2683⟩⟩,⟨⟨(R u4 Z566 4),Z3799,Z7766,(R u4 Z566 4)⟩,⟨(R u57 Z1242 57),(R (R Z5014 u15 15) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),(R Z5699 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2817 53),Z6610,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z742,(R (R Z4129 u27 27) u91 91),Z742,Z742⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5154 u106 106) u124 124),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2308,Z5914,Z2308,Z2308⟩,⟨(R u57 Z3010 57),(R Z6942 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7020,(R u1 Z16 1)⟩,⟨(R (R Z783 u15 15) u32 32),Z4217,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1593,Z5207,Z1593,Z1593⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z6014 u46 46),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩⟩,⟨⟨(R u1 Z180 1),Z3475,Z7398,(R u1 Z180 1)⟩,⟨(R u4 Z990 4),(R Z4504 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),Z5389,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2576,Z6270,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z396 1),Z3690,(R Z7619 u46 46),(R u1 Z396 1)⟩,⟨Z1147,(R Z4907 u15 15),Z1147,Z1147⟩,⟨(R u103 Z2013 103),(R (R Z5499 u27 27) u91 91),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2724 53),Z6466,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z627 78),Z3860,(R Z7827 u46 46),(R u78 Z627 78)⟩,⟨Z1317,(R Z5043 u15 15),Z1317,Z1317⟩,⟨Z2212,(R (R Z5776 u106 106) u124 124),Z2212,Z2212⟩,⟨(R Z2885 u64 64),Z6678,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨Z35,(R u128 (R (R Z3311 u124 124) u126 126) 128),Z7131,Z35⟩,⟨Z833,Z4311,Z833,Z833⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5268 u106 106),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u103 Z2441 103),(R Z6086 u46 46),(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨Z244,Z3531,Z7444,Z244⟩,⟨(R u53 Z1041 53),(R Z4575 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1860 68),(R (R (R Z5421 u27 27) u91 91) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2618,Z6310,Z2618,Z2618⟩⟩,⟨⟨Z464,Z3732,Z7676,Z464⟩,⟨Z1176,(R Z4948 u15 15),Z1176,Z1176⟩,⟨Z2046,Z5552,Z2046,Z2046⟩,⟨(R u117 Z2744 117),Z6526,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z682 78),Z3884,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5083,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2236,Z5807,Z2236,Z2236⟩,⟨(R u57 Z2921 57),Z6790,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3372,Z7235,(R u68 (R u65 Z117 65) 68)⟩,⟨Z899,(R (R Z4338 u27 27) u91 91),Z899,Z899⟩,⟨Z1720,(R (R Z5313 u27 27) u91 91),Z1720,Z1720⟩,⟨(R (R Z2480 u46 46) u64 64),Z6150,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u103 Z316 103),Z3583,(R Z7479 u46 46),(R u103 Z316 103)⟩,⟨Z1090,Z4620,Z1090,Z1090⟩,⟨(R u117 Z1914 117),(R (R (R Z5451 u27 27) u91 91) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2666,Z6342,Z2666,Z2666⟩⟩,⟨⟨(R Z544 u91 91),Z3776,Z7733,(R Z544 u91 91)⟩,⟨Z1209,(R Z4974 u15 15),Z1209,Z1209⟩,⟨Z2072,(R Z5667 u106 106),Z2072,Z2072⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6560,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4088 u15 15),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1484,Z5107,Z1484,Z1484⟩,⟨Z2264,Z5839,Z2264,Z2264⟩,⟨(R u121 Z2940 121),(R Z6870 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3418,(R Z7287 u46 46),(R u68 Z161 68)⟩,⟨Z956,(R (R Z4366 u27 27) u91 91),Z956,Z956⟩,⟨(R Z1764 u106 106),Z5339,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u128 Z2497 128),(R Z6218 u46 46),(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u4 Z353 4),Z3621,Z7528,(R u4 Z353 4)⟩,⟨Z1118,(R Z4682 u124 124),Z1118,Z1118⟩,⟨Z1969,(R (R Z5480 u27 27) u91 91),Z1969,Z1969⟩,⟨Z2692,Z6406,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z581 68),Z3806,Z7784,(R u68 Z581 68)⟩,⟨(R u121 Z1271 121),(R Z5021 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2138,(R Z5753 u106 106),Z2138,Z2138⟩,⟨(R u117 Z2834 117),Z6630,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z746,Z4135,Z746,Z746⟩,⟨(R u78 Z1532 78),Z5161,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5966,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u121 Z3037 121),(R Z6955 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3231,(R Z7032 u46 46),(R u65 Z21 65)⟩,⟨(R u96 (R u78 Z787 78) 96),Z4240,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R Z1605 u91 91),(R (R Z5213 u27 27) u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2407,Z6030,Z2407,Z2407⟩⟩,⟨⟨(R u1 Z193 1),Z3489,Z7418,(R u1 Z193 1)⟩,⟨(R u68 Z1006 68),Z4512,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),Z5402,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2598,Z6282,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z418 65),Z3707,(R Z7628 u46 46),(R u65 Z418 65)⟩,⟨Z1155,(R Z4920 u15 15),Z1155,Z1155⟩,⟨(R u103 Z2021 103),(R (R Z5505 u27 27) u91 91),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2729 53),Z6482,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3868,(R Z7838 u46 46),(R u78 Z632 78)⟩,⟨Z1328,(R (R Z5048 u15 15) u124 124),Z1328,Z1328⟩,⟨Z2219,(R Z5782 u106 106),Z2219,Z2219⟩,⟨(R u128 Z2896 128),(R Z6692 u46 46),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3323,Z7142,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z849 65),(R (R Z4321 u27 27) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5273 u106 106),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u103 Z2445 103),Z6110,(R u103 Z2445 103),(R u103 Z2445 103)⟩⟩,⟨⟨(R Z253 u14 14),Z3545,Z7450,(R Z253 u14 14)⟩,⟨(R u117 Z1058 117),(R Z4586 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1865,(R (R Z5425 u27 27) u91 91),Z1865,Z1865⟩,⟨Z2623,Z6320,Z2623,Z2623⟩⟩,⟨⟨(R u78 Z478 78),Z3738,(R Z7683 u46 46),(R u78 Z478 78)⟩,⟨Z1180,(R (R (R (R Z4956 u15 15) u27 27) u91 91) u106 106),Z1180,Z1180⟩,⟨Z2056,Z5558,Z2056,Z2056⟩,⟨(R u117 Z2749 117),Z6541,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z687 78),Z3926,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1432 96),(R (R Z5090 u27 27) u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2240,Z5813,Z2240,Z2240⟩,⟨(R u57 Z2928 57),(R Z6825 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3378,Z7245,(R u4 Z145 4)⟩,⟨Z911,(R (R Z4344 u27 27) u91 91),Z911,Z911⟩,⟨Z1729,(R (R Z5319 u27 27) u91 91),Z1729,Z1729⟩,⟨Z2485,Z6170,Z2485,Z2485⟩⟩,⟨⟨(R u103 Z327 103),Z3589,Z7496,(R u103 Z327 103)⟩,⟨Z1100,Z4636,Z1100,Z1100⟩,⟨Z1937,(R (R (R Z5466 u27 27) u91 91) u106 106),Z1937,Z1937⟩,⟨Z2673,Z6358,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z551 4),Z3784,Z7742,(R u4 Z551 4)⟩,⟨(R u96 Z1217 96),(R Z4994 u15 15),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2089 57),(R Z5677 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2783 117),Z6578,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4104 u15 15),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1497,Z5129,Z1497,Z1497⟩,⟨Z2275,Z5849,Z2275,Z2275⟩,⟨(R u121 Z2944 121),Z6902,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3425,(R Z7303 u46 46),(R u68 Z165 68)⟩,⟨(R Z968 u91 91),Z4392,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1789,Z5362,Z1789,Z1789⟩,⟨Z2502,Z6234,Z2502,Z2502⟩⟩,⟨⟨(R u68 Z367 68),Z3639,Z7558,(R u68 Z367 68)⟩,⟨Z1124,Z4694,Z1124,Z1124⟩,⟨Z1973,(R (R Z5484 u27 27) u91 91),Z1973,Z1973⟩,⟨Z2698,Z6418,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z589 68),Z3828,Z7789,(R u68 Z589 68)⟩,⟨Z1289,(R Z5025 u15 15),Z1289,Z1289⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5757 u106 106),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6642,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z750,Z4171,Z750,Z750⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5168,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2330,Z5978,Z2330,Z2330⟩,⟨Z3061,(R Z6978 u46 46),Z3061,Z3061⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37808 ok37808)
