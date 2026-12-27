import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s36668 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359035) (lf 90117) (lf 90117)) (node (lf 12550791339) (lf 1117004866700378188) (lf 12550791339) (lf 12550791339)) (node (lf 6107553867) (lf 9297996778346138517550) (lf 6107553867) (lf 6107553867)) (node (lf 15504023753) (lf 6124985643284297842702) (lf 15504023753) (lf 15504023753))) (node (node (lf 1812045835) (lf 3457393) (lf 1812045835) (lf 1812045835)) (node (lf 16174686383) (lf 927837185984806940) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192783) (lf 1117018059967332442) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523751535) (lf 103364025614356) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013756563) (lf 11678031918) (lf 12013756563) (lf 12013756563)) (node (lf 94300641405253634983526424) (lf 1080989262411497500) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1098999269854576788) (lf 828750299010629664) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7852564533) (lf 999890387479085088) (lf 7852564533) (lf 7852564533))) (node (node (lf 1318945) (lf 1008901982968873006) (lf 1318945) (lf 1318945)) (node (lf 12685025441) (lf 139651667968076) (lf 12685025441) (lf 12685025441)) (node (lf 138553499295948) (lf 2056414) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204310257855) (lf 999913478834225208) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1335435) (lf 3162439) (lf 1335435) (lf 1335435)) (node (lf 15906152589) (lf 1080981565829988357) (lf 15906152589) (lf 15906152589)) (node (lf 121509793849541) (lf 9150548929844295155764) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117019166727536808) (lf 990883187016384526) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 13758472331) (lf 3375485) (lf 13758472331) (lf 13758472331)) (node (lf 837768498751226002) (lf 117653515976732) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123709085573321) (lf 138003474382860) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718415) (lf 96767089967126) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256777044238889312262) (lf 13825064965) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 94905178115550791936065562) (lf 136351119769646) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122609976631495) (lf 15235055652) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800679) (lf 122060555943968) (lf 8523800679) (lf 8523800679))) (node (node (lf 8338730055520019054755) (lf 98964972716084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 138552827412566) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401054597152) (lf 7305577262904345001996) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260681) (lf 114361826410556) (lf 3260681) (lf 3260681)))) (node (node (node (lf 188423) (lf 3227993) (lf 188423) (lf 188423)) (node (lf 91277957943850287122169894) (lf 1135030260326170720) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132620) (lf 117653784674358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056429) (lf 118756785979406) (lf 2056429) (lf 2056429))) (node (node (lf 3288473615) (lf 131950455947269) (lf 3288473615) (lf 3288473615)) (node (lf 103915996995749) (lf 1026932871938015260) (lf 103915996995749) (lf 103915996995749)) (node (lf 8855446076609906933904) (lf 1022431474555158548) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958563) (lf 14765178902) (lf 958563) (lf 958563))) (node (node (lf 10268893333) (lf 15301927012) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860085) (lf 12482723894) (lf 68723570860085) (lf 68723570860085)) (node (lf 66526426882121) (lf 138003474743352) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872496543863466033208) (lf 7010609516003201613862) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88858040197222780681601030) (lf 8926216246) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768226848774) (lf 136354743648356) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1013430876934635680) (lf 6125039685380314759180) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293461) (lf 14899773508) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1253511) (lf 3375461) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715651750) (lf 12080021532) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609439695047) (lf 8855364999165921312826) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194637) (lf 7010483405318030360596) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027071633) (lf 6040027141) (lf 14027071633) (lf 14027071633)) (node (lf 31339772796951) (lf 1008923970718318620) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832787605) (lf 15234940950) (lf 14832787605) (lf 14832787605)) (node (lf 2023651) (lf 7231970438291049119770) (lf 2023651) (lf 2023651))) (node (node (lf 10403070090) (lf 17046683655) (lf 10403070090) (lf 10403070090)) (node (lf 69823216705583) (lf 123157785346106) (lf 69823216705583) (lf 69823216705583)) (node (lf 16711950553) (lf 16845930564) (lf 16711950553) (lf 16711950553)) (node (lf 2072701) (lf 990896383437815856) (lf 2072701) (lf 2072701))) (node (node (lf 12416524455) (lf 1035930177802911802) (lf 12416524455) (lf 12416524455)) (node (lf 5436416069) (lf 7600869301964008489006) (lf 5436416069) (lf 5436416069)) (node (lf 130307497435301) (lf 999900281741705228) (lf 130307497435301) (lf 130307497435301)) (lf 3260709)))) (node (node (node (node (lf 155659) (lf 3506491) (lf 155659) (lf 155659)) (node (lf 11879669925) (lf 113255738097669) (lf 11879669925) (lf 11879669925)) (node (lf 13893198019) (lf 9150611976940543574062) (lf 13893198019) (lf 13893198019)) (node (lf 16711999689) (lf 82472901722126) (lf 16711999689) (lf 16711999689))) (node (node (lf 11476770955) (lf 3424627) (lf 11476770955) (lf 11476770955)) (node (lf 16174686353) (lf 1116988373152940060) (lf 16174686353) (lf 16174686353)) (node (lf 62127843418185) (lf 1144050653250650202) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449927759) (lf 14765162516) (lf 7449927759) (lf 7449927759))) (node (node (lf 83417800140907063963435012) (lf 12080701492) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416622745) (lf 1144046255204073500) (lf 12416622745) (lf 12416622745)) (node (lf 47834326425623) (lf 1022435873407041568) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114357) (lf 96767761055776) (lf 16712114357) (lf 16712114357))) (node (node (lf 10625756950164750401552) (lf 1116988374025961518) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 104466222612640) (lf 125358150811726) (lf 104466222612640) (lf 104466222612640)) (node (lf 140202699579599) (lf 6936615359831718608908) (lf 140202699579599) (lf 140202699579599)) (node (lf 1148555360443547838) (lf 118759604551736) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1597603) (lf 3342663) (lf 1597603) (lf 1597603)) (node (lf 1062946280492531852) (lf 1144031962022789206) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 130306155323589) (lf 9298167918430513791028) (lf 130306155323589) (lf 130306155323589)) (node (lf 893027) (lf 96766553096206) (lf 893027) (lf 893027))) (node (node (lf 43433863553039) (lf 3473789) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538661834773) (lf 138546787041308) (lf 33538661834773) (lf 33538661834773)) (node (lf 132505178595473) (lf 1022431474152505358) (lf 132505178595473) (lf 132505178595473)) (node (lf 1657386792662171728) (lf 7010609507207108591638) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 117657878806662) (lf 14362386518) (lf 117657878806662) (lf 117657878806662)) (node (lf 105016045559963) (lf 102266661453876) (lf 105016045559963) (lf 105016045559963)) (node (lf 122609976533143) (lf 1022435873809694758) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798647) (lf 96768029491236) (lf 7986798647) (lf 7986798647))) (node (node (lf 10773348927599102173188) (lf 1116991672560844852) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 125907840311491) (lf 15435874394) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025179345) (lf 990874390789013516) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244301) (lf 122060556173372) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1237127) (lf 3359067) (lf 1237127) (lf 1237127)) (node (lf 105015240155303) (lf 1117018060839911524) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523106831) (lf 131948912263222) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056431) (lf 5903633724897170210836) (lf 2056431) (lf 2056431))) (node (node (lf 5435957261) (lf 95666437472284) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447573) (lf 1135019264605519900) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839151171) (lf 124809469132820) (lf 5839151171) (lf 5839151171)) (node (lf 974931) (lf 990879889286758426) (lf 974931) (lf 974931))) (node (node (lf 10805780629) (lf 16107044869) (lf 10805780629) (lf 10805780629)) (node (lf 12685107381) (lf 737334) (lf 12685107381) (lf 12685107381)) (node (lf 12691792317210438467608) (lf 1022425979681292348) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16712114393) (lf 104464745218086) (lf 16712114393) (lf 16712114393))) (node (node (lf 1035920284480454790) (lf 126452763508790) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127007486173379) (lf 136354877866086) (lf 127007486173379) (lf 127007486173379)) (node (lf 811043) (lf 7010483400919983849484) (lf 811043) (lf 811043)) (node (lf 3227927) (lf 118760544075846) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253509) (lf 3359079) (lf 1253509) (lf 1253509)) (node (lf 8781505959233624260750) (lf 13825064988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609439662223) (lf 1135009369000984634) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175177957) (lf 990882087907393556) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 125353251864604) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 1135024762163740700) (lf 34638307581975) (lf 34638307581975)) (node (lf 16443449541) (lf 1130506870898262042) (lf 16443449541) (lf 16443449541)) (node (lf 2056403) (lf 999902481704517658) (lf 2056403) (lf 2056403))) (node (node (lf 102264984453258) (lf 95666437537838) (lf 102264984453258) (lf 102264984453258)) (node (lf 17114325179) (lf 136351925076026) (lf 17114325179) (lf 17114325179)) (node (lf 136904298930377) (lf 1022435876628267088) (lf 136904298930377) (lf 136904298930377)) (node (lf 1711436586065690684) (lf 999913478297354288) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1384613) (lf 1144016568860000314) (lf 1384613) (lf 1384613)) (node (lf 14027399367) (lf 9150395804158429397038) (lf 14027399367) (lf 14027399367)) (node (lf 13208400242012121219110) (lf 990895281510252556) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440943)))) (node (node (node (node (lf 548883) (lf 3309887) (lf 548883) (lf 548883)) (node (lf 12684976269) (lf 1080977169327194190) (lf 12684976269) (lf 12684976269)) (node (lf 44535388921925) (lf 1144013269854765108) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175112361) (lf 84671925010446) (lf 16175112361) (lf 16175112361))) (node (node (lf 13624270987) (lf 3375481) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 963869282075574300) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 1022398488668962828) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449731119) (lf 999883789738131478) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268876947) (lf 1105974) (lf 10268876947) (lf 10268876947)) (node (lf 16711622825) (lf 102266258800686) (lf 16711622825) (lf 16711622825)) (node (lf 122610110882003) (lf 15235022880) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007269) (lf 7969840204539308245024) (lf 2007269) (lf 2007269))) (node (node (lf 1335331) (lf 98964972421172) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 138552290541646) (lf 1597507) (lf 1597507)) (node (lf 139653010940110) (lf 5682263784414951669772) (lf 139653010940110) (lf 139653010940110)) (node (lf 3260675) (lf 7231979464182001549372) (lf 3260675) (lf 3260675)))) (node (node (node (lf 172037) (lf 3408207) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 131948912263173) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 9372062981116543303732) (lf 130306155323533) (lf 130306155323533)) (node (lf 909387) (lf 103363622961166) (lf 909387) (lf 909387))) (node (node (lf 783705509597364358) (lf 3383707) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64325255864341) (lf 102260621656092) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556881) (lf 15234875406) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657386792527724592) (lf 104463671476246) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 3825410071) (lf 1089626) (lf 3825410071) (lf 3825410071)) (node (lf 105015911211163) (lf 12080332852) (lf 105015911211163) (lf 105015911211163)) (node (lf 8191327264458147414166) (lf 1022425978875985968) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 990899681167441956) (lf 16712130775) (lf 16712130775))) (node (node (lf 12148088997) (lf 112155286749189) (lf 12148088997) (lf 12148088997)) (node (lf 15369609413) (lf 17046683738) (lf 15369609413) (lf 15369609413)) (node (lf 123709890961569) (lf 6789095450437302304780) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211535) (lf 114361960628286) (lf 3211535) (lf 3211535)))) (node (node (node (lf 204805) (lf 3490139) (lf 204805) (lf 204805)) (node (lf 131403519221903) (lf 1135033558861054054) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300615) (lf 1144046255204073526) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859755) (lf 6789095454835348815892) (lf 1859755) (lf 1859755))) (node (node (lf 9731956877) (lf 9060139036) (lf 9731956877) (lf 9731956877)) (node (lf 134702322458773) (lf 1008919572671741980) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728707) (lf 1022408384944848918) (lf 1728707) (lf 1728707)) (node (lf 679987) (lf 91269800181786) (lf 679987) (lf 679987))) (node (node (lf 14563942553) (lf 16644087928) (lf 14563942553) (lf 14563942553)) (node (lf 139100906021045) (lf 16107044918) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101272279) (lf 138003474776124) (lf 15101272279) (lf 15101272279)) (node (lf 1121531563521802424) (lf 999917875672842278) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2751782949) (lf 136348368306230) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 138554572243056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859747) (lf 87970325725196) (lf 1859747) (lf 1859747)) (node (lf 3490077) (lf 118761215164496) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1384593) (lf 3359083) (lf 1384593) (lf 1384593)) (node (lf 1369121227842846736) (lf 15301640220) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8781587041621250719886) (lf 9372080998813587701818) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484325) (lf 91269397528596) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570256915) (lf 131950455947292) (lf 5570256915) (lf 5570256915)) (node (lf 93696104703966975552176150) (lf 136347495645212) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832672917) (lf 124809334964250) (lf 14832672917) (lf 14832672917)) (node (lf 1728691) (lf 108861986488346) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 918829986595848197) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819341497) (lf 117661435084876) (lf 12819341497) (lf 12819341497)) (node (lf 1558312547387064394) (lf 16846028880) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1139548160517701820) (lf 122060556075056) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1400875) (lf 963882479369502796) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 1026916379263418414) (lf 14564270277) (lf 14564270277)) (node (lf 16040911015) (lf 108861046964236) (lf 16040911015) (lf 16040911015)) (lf 3309873)))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 12685025421) (lf 117656670388310) (lf 12685025421) (lf 12685025421)) (node (lf 12249124496039062568972) (lf 9150503893848021368884) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16712081577) (lf 7674566188674247294990) (lf 16712081577) (lf 16712081577))) (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 1080962874132037660) (lf 12148170915) (lf 12148170915)) (node (lf 114912858317001) (lf 1022420478901846028) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194287) (lf 87970996813846) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237015) (lf 12483354682) (lf 1237015) (lf 1237015)) (node (lf 34638710399003) (lf 11677679662) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610110881943) (lf 1022424878559035428) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523817079) (lf 107762877497376) (lf 8523817079) (lf 8523817079))) (node (node (lf 11476967587) (lf 927840488210939956) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 125358687682646) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 6789068428839538032652) (lf 53332287299617) (lf 53332287299617)) (node (lf 3383707) (lf 107764756545596) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1220741) (lf 3424599) (lf 1220741) (lf 1220741)) (node (lf 34637904994343) (lf 139646903238746) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960629901) (lf 1144016568389681206) (lf 130306960629901) (lf 130306960629901)) (node (lf 614443) (lf 108861181181966) (lf 614443) (lf 614443))) (node (node (lf 927837190347636870) (lf 3506559) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 93091568025196665124454420) (lf 927853678659469340) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8855446076609906966728) (lf 1022405086275698708) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057660081) (lf 114359276273686) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5972893717) (lf 15033171975) (lf 5972893717) (lf 5972893717)) (node (lf 9224218816401005428890) (lf 131953475846196) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076798001593970114710) (lf 16845766704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050661371723990) (lf 999895885439959078) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 56628540153895) (lf 113258757996598) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687899719) (lf 136354475212896) (lf 56630687899719) (lf 56630687899719)) (node (lf 8302034753247350751392) (lf 7969687071156861091852) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178773) (lf 114362363281476) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335897) (lf 3408225) (lf 335897) (lf 335897)) (node (lf 105015105872015) (lf 1135043454465704056) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967751) (lf 7896125300132025040954) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023323630321834) (lf 990876590349172756) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715085) (lf 113258757996572) (lf 10805715085) (lf 10805715085)) (node (lf 9002839869819446395028) (lf 1117005965339246620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832836819) (lf 1022435872735952918) (lf 14832836819) (lf 14832836819)) (node (lf 2007267) (lf 6936804518712649908250) (lf 2007267) (lf 2007267))) (node (node (lf 50031738724379) (lf 16912449543) (lf 50031738724379) (lf 50031738724379)) (node (lf 2072765) (lf 112162668904506) (lf 2072765) (lf 2072765)) (node (lf 136904298930391) (lf 1022431477373730878) (lf 136904298930391) (lf 136904298930391)) (node (lf 1007675) (lf 14899527718) (lf 1007675) (lf 1007675))) (node (node (lf 3825541157) (lf 927843786745823290) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 139654889193596) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 7010555458514021908492) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277089) (lf 14765719640) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646761) (lf 3285391) (lf 1646761) (lf 1646761)) (node (lf 11879702673) (lf 16912449564) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 1144027563506221134) (lf 1712209) (lf 1712209)) (node (lf 2072813) (lf 999900282278576148) (lf 2072813) (lf 2072813))) (node (node (lf 14161191059) (lf 138546786828295) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 1035951066443415580) (lf 66524279136309) (lf 66524279136309)) (node (lf 990910679371776148) (lf 16845586458) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8121131109) (lf 14765211674) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537319477269) (lf 963865986695086126) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819308705) (lf 126457528238156) (lf 12819308705) (lf 12819308705)) (node (lf 15101305037) (lf 15235530972) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902529086) (lf 103366441533496) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1400995) (lf 1026932874152804428) (lf 1400995) (lf 1400995)) (node (lf 1777865) (lf 7527109347266800336942) (lf 1777865) (lf 1777865)) (node (lf 135805189808295) (lf 122060555780108) (lf 135805189808295) (lf 135805189808295)) (lf 3473719))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 155653) (lf 155653)) (node (lf 11745452171) (lf 1135019265209892940) (lf 11745452171) (lf 11745452171)) (node (lf 13893214411) (lf 9298086850338686091310) (lf 13893214411) (lf 13893214411)) (node (lf 16712081639) (lf 6936642382528994508814) (lf 16712081639) (lf 16712081639))) (node (node (lf 1812062219) (lf 3482023) (lf 1812062219) (lf 1812062219)) (node (lf 1450153) (lf 95663551791132) (lf 1450153) (lf 1450153)) (node (lf 53331750412305) (lf 1144040757645852762) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211023) (lf 104463537258516) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161240211) (lf 11678048302) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289750265880) (lf 1135032458745249820) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1761367) (lf 1022420480244023328) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 91270202834976) (lf 16980582645) (lf 16980582645))) (node (node (lf 1297054836503805968) (lf 1026916381478387758) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12416589985) (lf 117661569302606) (lf 12416589985) (lf 12416589985)) (node (lf 123710025162959) (lf 5903597691702104670220) (lf 123710025162959) (lf 123710025162959)) (node (lf 140203773386943) (lf 114361557975096) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597579) (lf 3211591) (lf 1597579) (lf 1597579)) (node (lf 15906349197) (lf 1080981567239487574) (lf 15906349197) (lf 15906349197)) (node (lf 112713566560397) (lf 1080962874132348980) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117024664419893416) (lf 91268994875406) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 13758505101) (lf 3391869) (lf 13758505101) (lf 13758505101)) (node (lf 1482805) (lf 125351036895260) (lf 1482805) (lf 1482805)) (node (lf 132505178595529) (lf 124809469067276) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718383) (lf 6936804516513626652694) (lf 17114718383) (lf 17114718383))) (node (node (lf 83573018345606) (lf 13825515598) (lf 83573018345606) (lf 83573018345606)) (node (lf 94905178124557991190806554) (lf 138550143057966) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122609976631447) (lf 1022420480646676518) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800663) (lf 14765260832) (lf 8523800663) (lf 8523800663))) (node (node (lf 1351717) (lf 1026919680013271092) (lf 1351717) (lf 1351717)) (node (lf 11953832472922519257092) (lf 139652339056726) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123710025212121) (lf 990873291277369356) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293449) (lf 990910677894496316) (lf 3293449) (lf 3293449)))) (node (node (node (lf 319495) (lf 3277145) (lf 319495) (lf 319495)) (node (lf 97318524510375) (lf 1144037459580928096) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854107422429315212) (lf 1035945568885194806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941707) (lf 122060555796494) (lf 1941707) (lf 1941707))) (node (node (lf 5435957263) (lf 229381) (lf 5435957263) (lf 5435957263)) (node (lf 103915996995733) (lf 1035940071326973980) (lf 103915996995733) (lf 103915996995733)) (node (lf 8855446076609772716176) (lf 1022435872601735188) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958547) (lf 14899396630) (lf 958547) (lf 958547))) (node (node (lf 10805780631) (lf 15435874309) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860061) (lf 13690830902) (lf 68723570860061) (lf 68723570860061)) (node (lf 66526426882073) (lf 12348842040) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130777) (lf 999902482509824038) (lf 16712130777) (lf 16712130777))) (node (node (lf 127005338427555) (lf 123154228576310) (lf 127005338427555) (lf 127005338427555)) (node (lf 118211393167559) (lf 138553766936676) (lf 118211393167559) (lf 118211393167559)) (node (lf 827491) (lf 6493974566855176880140) (lf 827491) (lf 827491)) (node (lf 3326229) (lf 114362497499206) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1384583) (lf 3391845) (lf 1384583) (lf 1384583)) (node (lf 8781442908838841073806) (lf 442396) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 113813078204559) (lf 8855401027962940342330) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389501029) (lf 990879888884105236) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027202705) (lf 123151744991239) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930791) (lf 1026938369496236060) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832836805) (lf 16845553686) (lf 14832836805) (lf 14832836805)) (node (lf 2023635) (lf 7674692296060883664922) (lf 2023635) (lf 2023635))) (node (node (lf 12483518610) (lf 17046757502) (lf 12483518610) (lf 12483518610)) (node (lf 69823216672815) (lf 125356808634426) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101272217) (lf 124809469542470) (lf 15101272217) (lf 15101272217)) (node (lf 1711436586065756268) (lf 104465416306736) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1384615) (lf 1080966174076698682) (lf 1384615) (lf 1384615)) (node (lf 5973286981) (lf 810743596478529582) (lf 5973286981) (lf 5973286981)) (node (lf 9003074083391570215076) (lf 101164465455116) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162407)))) (node (node (node (node (lf 286731) (lf 3522875) (lf 286731) (lf 286731)) (node (lf 11879669901) (lf 113258623877198) (lf 11879669901) (lf 11879669901)) (node (lf 13893197963) (lf 9298194936729743179822) (lf 13893197963) (lf 13893197963)) (node (lf 16711999657) (lf 5903651735997144842254) (lf 16711999657) (lf 16711999657))) (node (node (lf 13624254603) (lf 3473779) (lf 13624254603) (lf 13624254603)) (node (lf 16174686377) (lf 1135002771930857500) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192781) (lf 1144052852273938522) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927727) (lf 14899380244) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182728842672787832836) (lf 442373) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622837) (lf 1144052852273938460) (lf 16711622837) (lf 16711622837)) (node (lf 65426780905495) (lf 124809335013408) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549861) (lf 999900283083882528) (lf 16980549861) (lf 16980549861))) (node (node (lf 15100813465) (lf 1135002772535476270) (lf 15100813465) (lf 15100813465)) (node (lf 104466222547104) (lf 126457662455886) (lf 104466222547104) (lf 104466222547104)) (node (lf 1144037465621446862) (lf 7010402336126691033100) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1148555359906676926) (lf 122060556140600) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877965000844) (lf 123154228576346) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 114912724033677) (lf 8855473082258443518004) (lf 114912724033677) (lf 114912724033677)) (node (lf 893003) (lf 999900281875922958) (lf 893003) (lf 893003))) (node (node (lf 9961448974183116652550) (lf 3506557) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33538930286629) (lf 139646432886812) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085556937) (lf 124809334865934) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657386792662171696) (lf 990895282181341206) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1253401) (lf 14362001415) (lf 1253401) (lf 1253401)) (node (lf 103916399648923) (lf 112162266251316) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804653068439) (lf 124809335062566) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986667575) (lf 990893084097576996) (lf 7986667575) (lf 7986667575))) (node (node (lf 12148056227) (lf 1135006071070359604) (lf 12148056227) (lf 12148056227)) (node (lf 15369543875) (lf 16107044954) (lf 15369543875) (lf 15369543875)) (node (lf 123710025179297) (lf 999881590043754508) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260685) (lf 14765490236) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1368199) (lf 3391835) (lf 1368199) (lf 1368199)) (node (lf 97318524477583) (lf 1135032459349426276) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920481182758551622) (lf 1117019159478976566) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1958091) (lf 6789077440436839301140) (lf 1958091) (lf 1958091))) (node (node (lf 3288604689) (lf 95666571690012) (lf 3288604689) (lf 3288604689)) (node (lf 101716973625493) (lf 1144026463994478620) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586627) (lf 15234924564) (lf 6107586627) (lf 6107586627)) (node (lf 974899) (lf 87971265249306) (lf 974899) (lf 974899))) (node (node (lf 12416393365) (lf 16107217008) (lf 12416393365) (lf 12416393365)) (node (lf 1548475) (lf 15033172022) (lf 1548475) (lf 1548475)) (node (lf 12691900403601495359512) (lf 1022431477239513148) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712114361) (lf 108862791794726) (lf 16712114361) (lf 16712114361))) (node (node (lf 1035923583082487942) (lf 126452897726518) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023044291) (lf 138553901154406) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876195) (lf 7674566187574735667212) (lf 1876195) (lf 1876195)) (node (lf 3277079) (lf 122060556255302) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384581) (lf 3408231) (lf 1384581) (lf 1384581)) (node (lf 1450033) (lf 14362001436) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 9298167921729048674362) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980517101) (lf 90169885884436) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812111379) (lf 125353386082332) (lf 1812111379) (lf 1812111379)) (node (lf 65424633159703) (lf 1144031961552699420) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564237461) (lf 1022425977399590938) (lf 14564237461) (lf 14564237461)) (node (lf 2056371) (lf 103364428267546) (lf 2056371) (lf 2056371))) (node (node (lf 18143888236565) (lf 95666571755566) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325167) (lf 138550948364346) (lf 17114325167) (lf 17114325167)) (node (lf 136904298930329) (lf 124809335406672) (lf 136904298930329) (lf 136904298930329)) (node (lf 14020088513050675347516) (lf 114361021104176) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12416589993) (lf 927853678659469317) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 9297969756748374245422) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563297027211302) (lf 103363488743436) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12685025445) (lf 1117005966212005966) (lf 12685025445) (lf 12685025445)) (node (lf 44535388872717) (lf 8264979113515059462196) (lf 44535388872717) (lf 44535388872717)) (node (lf 16711983305) (lf 6125039686479826386958) (lf 16711983305) (lf 16711983305))) (node (node (lf 11476885643) (lf 3408249) (lf 11476885643) (lf 11476885643)) (node (lf 3959857203) (lf 98962086723612) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192721) (lf 1022401787203895308) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 84672461881366) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147925139) (lf 12482723845) (lf 12147925139) (lf 12147925139)) (node (lf 16711622809) (lf 112161863598126) (lf 16711622809) (lf 16711622809)) (node (lf 119311441748167) (lf 16845635616) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443547829) (lf 990895282852429856) (lf 16443547829) (lf 16443547829))) (node (node (lf 2617548835) (lf 837768495663366196) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 139651802185806) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621446862) (lf 5903624713299868942348) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3293443) (lf 7305766440476973973564) (lf 3293443) (lf 3293443)))) (node (node (node (lf 303109) (lf 3440975) (lf 303109) (lf 303109)) (node (lf 26941189349415) (lf 131950321729626) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960629957) (lf 9372080995515052818484) (lf 130306960629957) (lf 130306960629957)) (node (lf 909355) (lf 990896381156114446) (lf 909355) (lf 909355))) (node (node (lf 927820697673220230) (lf 3408255) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 33538661720085) (lf 1008908577555300380) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178579089) (lf 9530466318) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194321) (lf 999907978994302998) (lf 16175194321) (lf 16175194321))) (node (node (lf 5972893719) (lf 737287) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150620029098) (lf 123157382692916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076798002144061571222) (lf 1022431476434206768) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783975) (lf 14765293604) (lf 17114783975) (lf 17114783975))) (node (node (lf 15369412773) (lf 112159112134710) (lf 15369412773) (lf 15369412773)) (node (lf 8412634141899923931268) (lf 125359358771296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890896033) (lf 6936669403027247153164) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244303) (lf 14765506622) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598021) (lf 3539291) (lf 598021) (lf 598021)) (node (lf 105015105904807) (lf 1135033558995271782) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609573945547) (lf 1135043453861691446) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056395) (lf 6936669407425293664276) (lf 2056395) (lf 2056395))) (node (node (lf 10805715087) (lf 102263641554972) (lf 10805715087) (lf 10805715087)) (node (lf 6936804533563976614036) (lf 1026933971449659420) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728659) (lf 1022418280549646358) (lf 1728659) (lf 1728659)) (node (lf 111830139851395718072385586) (lf 6936768489915630878746) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14564139161) (lf 16644104312) (lf 14564139161) (lf 14564139161)) (node (lf 16980091067) (lf 16643981366) (lf 16980091067) (lf 16980091067)) (node (lf 14564384969) (lf 138003608993852) (lf 14564384969) (lf 14564384969)) (node (lf 1024123) (lf 118758396592166) (lf 1024123) (lf 1024123))) (node (node (lf 3288670247) (lf 138547391594550) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 139654083887216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 6936723446222775697420) (lf 1876069) (lf 1876069)) (node (lf 3178785) (lf 122060556337232) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646737) (lf 3391851) (lf 1646737) (lf 1646737)) (node (lf 11216124826914795094032) (lf 15435874332) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8781650092566125297806) (lf 1144026463994593356) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906676941) (lf 7010555462912068419604) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 136348368306204) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 138546787336220) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16443482261) (lf 138003474497562) (lf 16443482261) (lf 16443482261)) (node (lf 9224480056518695862450) (lf 114359544709146) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537051025429) (lf 918829990421299246) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819341489) (lf 13690945612) (lf 12819341489) (lf 12819341489)) (node (lf 1558312547387064346) (lf 124809469689944) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 9335178535360133824700) (lf 14765391920) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3959808043) (lf 112156226453509) (lf 3959808043) (lf 3959808043)) (node (lf 1646789) (lf 1116988373153005614) (lf 1646789) (lf 1646789)) (node (lf 16577781959) (lf 114358605185036) (lf 16577781959) (lf 16577781959)) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 15906250893) (lf 1008923973201428566) (lf 15906250893) (lf 15906250893)) (node (lf 114912724082885) (lf 8855364995867386429492) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117024664420122824) (lf 999887087736193038) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 9887580933094851559428) (lf 3506553) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12148170899) (lf 1135006070465789980) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573325) (lf 1022431474018287628) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718439) (lf 6936723451720333836310) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256632912558071889926) (lf 13690830853) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 94905178124558541550665770) (lf 123156980039726) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804250415303) (lf 1022431475628900388) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147495) (lf 108862389141536) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013838499) (lf 963869282075574277) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 126458199326806) (lf 14161600707) (lf 14161600707)) (node (lf 193520556769360) (lf 6936642381429482881036) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178761) (lf 990900782289698876) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1351813) (lf 3490135) (lf 1351813) (lf 1351813)) (node (lf 26941189316623) (lf 1026943869269082208) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 963882476215304246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 109412288176133264657432618) (lf 999913476015652878) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 103916265447603) (lf 963882476215304220) (lf 103916265447603) (lf 103916265447603)) (node (lf 8265082710607389065360) (lf 1022407285298987028) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16174948529) (lf 999917874599100438) (lf 16174948529) (lf 16174948529))) (node (node (lf 3825475609) (lf 15033491552) (lf 3825475609) (lf 3825475609)) (node (lf 9224227823600260169882) (lf 136351522422836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777753) (lf 1022420481854636088) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 96768163708966) (lf 2039929) (lf 2039929))) (node (node (lf 30239724199971) (lf 117653515976709) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687948871) (lf 138553498501216) (lf 56630687948871) (lf 56630687948871)) (node (lf 1013431976714764448) (lf 990876589812301836) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195157) (lf 118760409858116) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598057) (lf 3440993) (lf 598057) (lf 598057)) (node (lf 131403384938639) (lf 1144050653720461432) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606508239) (lf 9371864826031473524794) (lf 131406606508239) (lf 131406606508239)) (node (lf 1941613) (lf 84672327663636) (lf 1941613) (lf 1941613))) (node (node (lf 11879456909) (lf 117653515763717) (lf 11879456909) (lf 11879456909)) (node (lf 9002857884217955877012) (lf 1135020364117164060) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564352197) (lf 124809334931478) (lf 14564352197) (lf 14564352197)) (node (lf 2007251) (lf 999900282681229338) (lf 2007251) (lf 2007251))) (node (node (lf 50031738707987) (lf 16912539772) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564735) (lf 113262180548666) (lf 1564735) (lf 1564735)) (node (lf 136903762043081) (lf 138003474792510) (lf 136903762043081) (lf 136903762043081)) (node (lf 2072827) (lf 990893084902883376) (lf 2072827) (lf 2072827))) (node (node (lf 3825606697) (lf 963872583764852794) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 810743594062610478) (lf 4899528773) (lf 4899528773)) (node (lf 15906676933) (lf 7674638245168773726220) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 14899937368) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7379454317793767374980) (lf 3375473) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16174686383) (lf 17046683676) (lf 16174686383) (lf 16174686383)) (node (lf 53331750412365) (lf 1144031961552732246) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941709) (lf 101165002326036) (lf 1941709) (lf 1941709))) (node (node (lf 10403111059) (lf 138547525812252) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136297) (lf 1080987063388209180) (lf 66524279136297) (lf 66524279136297)) (node (lf 1098999269854691476) (lf 1022407286104293408) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8121131061) (lf 14899429402) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477261) (lf 963865986829303854) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819243169) (lf 131955086458956) (lf 12819243169) (lf 12819243169)) (node (lf 16980386013) (lf 1859804) (lf 16980386013) (lf 16980386013)) (node (lf 1720444884832141374) (lf 104465953177656) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1532075) (lf 1035940073407561804) (lf 1532075) (lf 1532075)) (node (lf 1663051) (lf 837765194242801710) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 14765096972) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211577))))) (node (node (node (node (node (lf 90119) (lf 3440955) (lf 90119) (lf 90119)) (node (lf 12550758563) (lf 1144026464464650316) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 9298122879135705120814) (lf 13758980291) (lf 13758980291)) (node (lf 16175128777) (lf 7010429358823966933006) (lf 16175128777) (lf 16175128777))) (node (node (lf 9597722763) (lf 3359091) (lf 9597722763) (lf 9597722763)) (node (lf 1450129) (lf 1026916379263352860) (lf 1450129) (lf 1450129)) (node (lf 62127843434513) (lf 1135039055815114842) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584210991) (lf 107762072190996) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 12080021509) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308765289616048152) (lf 1135033558256893980) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 48934106587207) (lf 1022425977802244128) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712114405) (lf 7674638256163890004000) (lf 16712114405) (lf 16712114405))) (node (node (lf 10625756950164750401552) (lf 1035923580733145134) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 855787295642878112) (lf 13825163342) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 140202833862871) (lf 6124958620587021942796) (lf 140202833862871) (lf 140202833862871)) (node (lf 1148555360443678942) (lf 990910677626060856) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 846773498378748044) (lf 1117010364258517078) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 121509793849485) (lf 1116991671688183860) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117024664285675688) (lf 7674638246268285353998) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 918813498284261508) (lf 3416479) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638579237) (lf 131948911968284) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353743) (lf 15234859020) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040714415) (lf 999900282412793878) (lf 16040714415) (lf 16040714415))) (node (node (lf 963853893275631750) (lf 13825531982) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559987) (lf 139649654702126) (lf 105016045559987) (lf 105016045559987)) (node (lf 118211661586583) (lf 1022425978204897318) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800631) (lf 14899478560) (lf 8523800631) (lf 8523800631))) (node (node (lf 55528894308389) (lf 1035926879268028468) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940559313576148996) (lf 15033172058) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123710025212113) (lf 81373255860236) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326217) (lf 999917877149237308) (lf 3326217) (lf 3326217)))) (node (node (node (lf 581639) (lf 3293529) (lf 581639) (lf 581639)) (node (lf 105015240155307) (lf 1035953267547095140) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707854109071898083468) (lf 1117010363385823286) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941675) (lf 14765113358) (lf 1941675) (lf 1941675))) (node (node (lf 2214731789) (lf 229383) (lf 2214731789) (lf 2214731789)) (node (lf 99517816152213) (lf 1080976068271767580) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 124809334915092) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 6936696432321592819738) (lf 958515) (lf 958515))) (node (node (lf 12416393367) (lf 15435874311) (lf 12416393367) (lf 12416393367)) (node (lf 68723570810909) (lf 13825065014) (lf 68723570810909) (lf 68723570810909)) (node (lf 66526963769417) (lf 15235219512) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130745) (lf 103365233573926) (lf 16712130745) (lf 16712130745))) (node (node (lf 783718705347707014) (lf 123154362794038) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127008023060679) (lf 139653278580836) (lf 127008023060679) (lf 127008023060679)) (node (lf 843875) (lf 6789122472035066576908) (lf 843875) (lf 843875)) (node (lf 3162391) (lf 990910678565584966) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646727) (lf 3424613) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715651726) (lf 12482723868) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439694991) (lf 9298122885732774887482) (lf 122609439694991) (lf 122609439694991)) (node (lf 7315693645) (lf 87970862596116) (lf 7315693645) (lf 7315693645))) (node (node (lf 7674638256168252850316) (lf 123154362794012) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930775) (lf 1080981565829988380) (lf 34638441930775) (lf 34638441930775)) (node (lf 16443482329) (lf 1022405086678351898) (lf 16443482329) (lf 16443482329)) (node (lf 2023603) (lf 7969840201240773361690) (lf 2023603) (lf 2023603))) (node (node (lf 12483518602) (lf 810743599364210734) (lf 12483518602) (lf 12483518602)) (node (lf 1432179320012849198) (lf 126456320278586) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 16711885001) (lf 15235334214) (lf 16711885001) (lf 16711885001)) (node (lf 14020088513050675347516) (lf 107763951239216) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11879653541) (lf 1116994971095728186) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 8412526041208705155118) (lf 5973352521) (lf 5973352521)) (node (lf 1892455) (lf 7010609501709550452748) (lf 1892455) (lf 1892455)) (lf 3227943)))) (node (node (node (node (lf 548875) (lf 3244349) (lf 548875) (lf 548875)) (node (lf 12684976293) (lf 1008919575154917454) (lf 12684976293) (lf 12684976293)) (node (lf 927853687049044106) (lf 9372062977818008420398) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712081637) (lf 6125012664882062114830) (lf 16712081637) (lf 16712081637))) (node (node (lf 10403045515) (lf 3506547) (lf 10403045515) (lf 10403045515)) (node (lf 16174686353) (lf 98959670804508) (lf 16174686353) (lf 16174686353)) (node (lf 53331750395921) (lf 9372063007504822370404) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523735119) (lf 6936669408524805292054) (lf 8523735119) (lf 8523735119))) (node (node (lf 10182836929063844724740) (lf 1089590) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136901614280873) (lf 98967723868206) (lf 136901614280873) (lf 136901614280873)) (node (lf 12618104419557713788998) (lf 138003474546720) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072821) (lf 101165807632416) (lf 2072821) (lf 2072821))) (node (node (lf 15100813457) (lf 1135002772669693998) (lf 15100813457) (lf 15100813457)) (node (lf 104465954111648) (lf 131955220676686) (lf 104465954111648) (lf 104465954111648)) (node (lf 123160269340878) (lf 7674485122781442850828) (lf 123160269340878) (lf 123160269340878)) (node (lf 9408965512754617893054) (lf 14765457464) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1089541) (lf 3457357) (lf 1089541) (lf 1089541)) (node (lf 1062952877562298508) (lf 125353251864666) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 130306960662733) (lf 9150620987438333214772) (lf 130306960662733) (lf 130306960662733)) (node (lf 892971) (lf 101164599672846) (lf 892971) (lf 892971))) (node (node (lf 9961593089371192508422) (lf 3539325) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 33538930286613) (lf 918836583665713180) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178579145) (lf 124809469083662) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510795824) (lf 999902481436082198) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677910037) (lf 14362402902) (lf 1677910037) (lf 1677910037)) (node (lf 103916399583387) (lf 113261777895476) (lf 103916399583387) (lf 103916399583387)) (node (lf 135804116066455) (lf 15235072038) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114800375) (lf 103365099356196) (lf 17114800375) (lf 17114800375))) (node (node (lf 15369281699) (lf 1144013270325116980) (lf 15369281699) (lf 15369281699)) (node (lf 13758963909) (lf 16643981402) (lf 13758963909) (lf 13758963909)) (node (lf 123710025113761) (lf 82472767504396) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326221) (lf 14899707964) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1630343) (lf 3440987) (lf 1630343) (lf 1630343)) (node (lf 131403519221927) (lf 1144039658604183652) (lf 131403519221927) (lf 131403519221927)) (node (lf 12322920481182758551566) (lf 1135033558256894006) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1958059) (lf 82473304375316) (lf 1958059) (lf 1958059))) (node (node (lf 5436088337) (lf 98964972404764) (lf 5436088337) (lf 5436088337)) (node (lf 134702591025317) (lf 963883575726948380) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107586579) (lf 16845537300) (lf 6107586579) (lf 6107586579)) (node (lf 811091) (lf 7010510430214329516058) (lf 811091) (lf 811091))) (node (node (lf 14563877013) (lf 16107233392) (lf 14563877013) (lf 14563877013)) (node (lf 16980091067) (lf 15301640246) (lf 16980091067) (lf 16980091067)) (node (lf 103972048137830297584074776) (lf 1022435875286089788) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905641107641) (lf 999913477626265638) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1035923583015338118) (lf 131950321729590) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023109831) (lf 139653412798566) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892579) (lf 7969714092754625363980) (lf 1892579) (lf 1892579)) (node (lf 3293463) (lf 14765572166) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646725) (lf 3424615) (lf 1646725) (lf 1646725)) (node (lf 62125695688745) (lf 737308) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781650092566125297862) (lf 9298239979323086733370) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177933) (lf 6936723450620822208532) (lf 16175177933) (lf 16175177933))) (node (node (lf 5570207763) (lf 126452897726492) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 125351037190172) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443449493) (lf 1022431474957811738) (lf 16443449493) (lf 16443449493)) (node (lf 1859795) (lf 104463939911706) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236557) (lf 837765197128482862) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551866543) (lf 139650460008506) (lf 140200551866543) (lf 140200551866543)) (node (lf 9150593986187843141784) (lf 124809469624400) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1139548161054703836) (lf 999917876343930928) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1450153) (lf 927853682350473292) (lf 1450153) (lf 1450153)) (node (lf 1646791) (lf 9371756733043346669614) (lf 1646791) (lf 1646791)) (node (lf 16577847527) (lf 104463000387596) (lf 16577847527) (lf 16577847527)) (lf 3211569)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 11879620749) (lf 1144027563976278094) (lf 11879620749) (lf 11879620749)) (node (lf 12249124497688531386436) (lf 8855274923874838855732) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16711983273) (lf 6493974567954688507918) (lf 16711983273) (lf 16711983273))) (node (node (lf 13624369291) (lf 3424633) (lf 13624369291) (lf 13624369291)) (node (lf 3959873587) (lf 1008905279020367900) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 1022405085738827788) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114734831) (lf 6789122477532624715798) (lf 17114734831) (lf 17114734831))) (node (node (lf 12147957909) (lf 12483338298) (lf 12147957909) (lf 12147957909)) (node (lf 1116994424494424216) (lf 113261375242286) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 122610110881991) (lf 1022418281489170468) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007221) (lf 103364830920736) (lf 2007221) (lf 2007221))) (node (node (lf 2886000675) (lf 918833285130780677) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 14362034262) (lf 13356277955) (lf 13356277955)) (node (lf 139652943757518) (lf 6051198665889813790732) (lf 139652943757518) (lf 139652943757518)) (node (lf 3416479) (lf 7674701321951836094524) (lf 3416479) (lf 3416479)))) (node (node (node (lf 565253) (lf 3457359) (lf 565253) (lf 565253)) (node (lf 34637904994347) (lf 136348368306266) (lf 34637904994347) (lf 34637904994347)) (node (lf 121509793800333) (lf 1116994970222805046) (lf 121509793800333) (lf 121509793800333)) (node (lf 811083) (lf 104463134605326) (lf 811083) (lf 811083))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025198314593337380) (lf 1080966172666970140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353737) (lf 16845488142) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507191877809) (lf 108861718052886) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214797333) (lf 1106010) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029082) (lf 125356405981236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076770979996205891734) (lf 124809335144496) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 14899511332) (lf 17114783959) (lf 17114783959))) (node (node (lf 8412526037914533249156) (lf 112159246352438) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 126458870415456) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 7231817308207136849932) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260687) (lf 14899724350) (lf 3260687) (lf 3260687)))) (node (node (node (lf 204817) (lf 3318163) (lf 204817) (lf 204817)) (node (lf 96218744414351) (lf 1135039056419192944) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858300559) (lf 1144050653250650166) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056363) (lf 7231817312605183361044) (lf 2056363) (lf 2056363))) (node (node (lf 11879456911) (lf 112159112134684) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759972) (lf 1035941170838618140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134467) (lf 1022420479572934678) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 7010555466210603302938) (lf 2023669) (lf 2023669))) (node (node (lf 7969822190145161576596) (lf 16912449541) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1548469) (lf 16912449590) (lf 1548469) (lf 1548469)) (node (lf 16711885015) (lf 15235252284) (lf 16711885015) (lf 16711885015)) (node (lf 1040507) (lf 122060555993126) (lf 1040507) (lf 1040507))) (node (node (lf 3825541159) (lf 139646903238710) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489772093574) (lf 138555109113976) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13134604257418382426180) (lf 7010510422517748121612) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211553) (lf 14765654096) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384601) (lf 3457387) (lf 1384601) (lf 1384601)) (node (lf 1369155862660448272) (lf 16107044892) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8781650092566125265038) (lf 8265105228598277226574) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941733) (lf 96766955749396) (lf 1941733) (lf 1941733))) (node (node (lf 10403094675) (lf 136348502523932) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 139646433181724) (lf 1515577) (lf 1515577)) (node (lf 16443285653) (lf 124809469181978) (lf 16443285653) (lf 16443285653)) (node (lf 2007157) (lf 990910675612794906) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025421) (lf 927837189676056622) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819341473) (lf 123158993305676) (lf 12819341473) (lf 12819341473)) (node (lf 1558312547386998810) (lf 15235481688) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2089087) (lf 14899609648) (lf 2089087) (lf 2089087))) (node (node (lf 3959775267) (lf 112159112249420) (lf 3959775267) (lf 3959775267)) (node (lf 14564335817) (lf 1135002771930923054) (lf 14564335817) (lf 14564335817)) (node (lf 16577781927) (lf 990910674673270796) (lf 16577781927) (lf 16577781927)) (lf 3522869)))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 12684927117) (lf 1008923973335646294) (lf 12684927117) (lf 12684927117)) (node (lf 121510062301387) (lf 9150512901047276126260) (lf 121510062301387) (lf 121510062301387)) (node (lf 1117024664420122792) (lf 87970459942926) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824099) (lf 1144013269854748700) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595533) (lf 1022435872064864268) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040911055) (lf 999890386807996438) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777027746147745798) (lf 13691297868) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124558541550665754) (lf 126455514972206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441649815) (lf 1022435873675477028) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 114359947362336) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476983971) (lf 963869285229969460) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 131955757547606) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 193520556769312) (lf 7010429357724455305228) (lf 193520556769312) (lf 193520556769312)) (node (lf 3211529) (lf 999907981544439868) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1613957) (lf 3178841) (lf 1613957) (lf 1613957)) (node (lf 34637904994319) (lf 1035951068523839584) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117504253868195217548) (lf 113255738097718) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958125) (lf 114358739402766) (lf 1958125) (lf 1958125))) (node (node (lf 1140973581) (lf 9060139013) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740197) (lf 112156226453532) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855378520966094717072) (lf 1022418280415428628) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085498367919390896) (lf 118757322850326) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972959257) (lf 15301640197) (lf 5972959257) (lf 5972959257)) (node (lf 1548349) (lf 138550545711156) (lf 1548349) (lf 1548349)) (node (lf 53332287348809) (lf 1022431476971077688) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693419988264583256) (lf 6936804525309719674918) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 56628540137507) (lf 117656670355510) (lf 56628540137507) (lf 56628540137507)) (node (lf 98530627489893313900199942) (lf 139653010145376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1013431976714698912) (lf 84671790792716) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227925) (lf 122060556238916) (lf 3227925) (lf 3227925)))) (node (node (node (lf 79791760605869320014184452) (lf 3490145) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131404458745999) (lf 1144052852743716988) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609573945487) (lf 7896134307331279798330) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584194661) (lf 6789122476433113088020) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940557) (lf 117656670355484) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424645268) (lf 1144027563506122780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564352149) (lf 138003474464790) (lf 14564352149) (lf 14564352149)) (node (lf 2007219) (lf 101165404979226) (lf 2007219) (lf 2007219))) (node (node (lf 50031738707979) (lf 17046683653) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638576148527) (lf 117660227125306) (lf 34638576148527) (lf 34638576148527)) (node (lf 136903762043033) (lf 15235268670) (lf 136903762043033) (lf 136903762043033)) (node (lf 2089211) (lf 101166881374256) (lf 2089211) (lf 2089211))) (node (node (lf 11342766245) (lf 102263507599418) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 6862999539014284247086) (lf 5436416071) (lf 5436416071)) (node (lf 16443547813) (lf 96766418878476) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 1818844) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1138699) (lf 3408241) (lf 1138699) (lf 1138699)) (node (lf 11879702697) (lf 810743593928343580) (lf 11879702697) (lf 11879702697)) (node (lf 62127843434573) (lf 8855464093750886432854) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 7010609506107596963860) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 139646903238684) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136281) (lf 1135030259721961500) (lf 66524279136281) (lf 66524279136281)) (node (lf 1098997070428668052) (lf 1022408385615937568) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8389566565) (lf 90170691190816) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537050976269) (lf 95663551791109) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685090993) (lf 136353133035596) (lf 12685090993) (lf 12685090993)) (node (lf 139103322218701) (lf 2056412) (lf 139103322218701) (lf 139103322218701)) (node (lf 1720444884832075838) (lf 999906881764360248) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1400971) (lf 1080976068271767557) (lf 1400971) (lf 1400971)) (node (lf 5302231115) (lf 8412553062806469427246) (lf 5302231115) (lf 5302231115)) (node (lf 16175128805) (lf 14899314700) (lf 16175128805) (lf 16175128805)) (lf 3277113))))) (node (node (node (node (node (lf 548871) (lf 3473723) (lf 548871) (lf 548871)) (node (lf 12550758539) (lf 963883578881130574) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 1026916379263713326) (lf 13758980235) (lf 13758980235)) (node (lf 16175128745) (lf 81373390077966) (lf 16175128745) (lf 16175128745))) (node (node (lf 10403029131) (lf 3391859) (lf 10403029131) (lf 10403029131)) (node (lf 1974449) (lf 1080959575597105180) (lf 1974449) (lf 1974449)) (node (lf 53331750395977) (lf 1144046255204073562) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735143) (lf 114359142055956) (lf 8523735143) (lf 8523735143))) (node (node (lf 1220629) (lf 12080685108) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 1135039055815114780) (lf 12416622761) (lf 12416622761)) (node (lf 48934106488855) (lf 1022431475360464928) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040053) (lf 999895885037305888) (lf 2040053) (lf 2040053))) (node (node (lf 1297089471455625232) (lf 1080959577006932014) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 104466222612656) (lf 123159127523406) (lf 104466222612656) (lf 104466222612656)) (node (lf 140202833862863) (lf 6493893502061884063756) (lf 140202833862863) (lf 140202833862863)) (node (lf 1148555360443678910) (lf 999917876880801848) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1597587) (lf 3260743) (lf 1597587) (lf 1597587)) (node (lf 1062952877965000868) (lf 1135024762768031830) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 121510062301381) (lf 1144013269855060020) (lf 121510062301381) (lf 121510062301381)) (node (lf 909421) (lf 990888684574605326) (lf 909421) (lf 909421))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 31339638579221) (lf 136347495350300) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085573265) (lf 1022413881966198798) (lf 123709085573265) (lf 123709085573265)) (node (lf 1974385) (lf 101165136543766) (lf 1974385) (lf 1974385))) (node (node (lf 117657945956486) (lf 14362001413) (lf 117657945956486) (lf 117657945956486)) (node (lf 105016045559979) (lf 12080037940) (lf 105016045559979) (lf 105016045559979)) (node (lf 135804653068487) (lf 1022431475763118118) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798679) (lf 990888686051000356) (lf 7986798679) (lf 7986798679))) (node (node (lf 10773132748219717271556) (lf 1080962875541815348) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13758931139) (lf 15301640282) (lf 13758931139) (lf 13758931139)) (node (lf 123710025212065) (lf 5903633720499123699724) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195149) (lf 118759872987196) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1171591) (lf 3342681) (lf 1171591) (lf 1171591)) (node (lf 97318524510351) (lf 1080989263820882020) (lf 97318524510351) (lf 97318524510351)) (node (lf 1695823) (lf 1135024762163740726) (lf 1695823) (lf 1695823)) (node (lf 1958115) (lf 14899331086) (lf 1958115) (lf 1958115))) (node (node (lf 3288473613) (lf 1105948) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447589) (lf 1117004865827602460) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107619411) (lf 138003474448404) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 7969714100451206758426) (lf 974947) (lf 974947))) (node (node (lf 14563877015) (lf 15436144742) (lf 14563877015) (lf 14563877015)) (node (lf 1423205656064065564) (lf 14362001462) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 66526963769369) (lf 16845832248) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775325369) (lf 990896382766727206) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8486285992611741450374) (lf 125353251864630) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211393151171) (lf 131956831289446) (lf 118211393151171) (lf 118211393151171)) (node (lf 811075) (lf 6936696424625011425292) (lf 811075) (lf 811075)) (node (lf 3211543) (lf 999917877820325958) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187973) (lf 3457381) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715618958) (lf 13690830876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606491847) (lf 1080966172667232314) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389501005) (lf 7231862348601457147924) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 125351036682245) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 1117010363385823260) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832836757) (lf 1022420479841370138) (lf 14832836757) (lf 14832836757)) (node (lf 2056419) (lf 990895282449776666) (lf 2056419) (lf 2056419))) (node (node (lf 102264984453258) (lf 810743599498428462) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819325103) (lf 131953878499386) (lf 12819325103) (lf 12819325103)) (node (lf 16711884953) (lf 16845946950) (lf 16711884953) (lf 16711884953)) (node (lf 1711436586065756220) (lf 108863462883376) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12416524453) (lf 1135009369605242938) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 8486313017503677579310) (lf 13490512069) (lf 13490512069)) (node (lf 13208400242012121219142) (lf 7969840193544191967244) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3260711)))) (node (node (node (node (lf 286739) (lf 3309885) (lf 286739) (lf 286739)) (node (lf 11476967565) (lf 1080977167783411717) (lf 11476967565) (lf 11476967565)) (node (lf 1679437) (lf 837768490630168628) (lf 1679437) (lf 1679437)) (node (lf 16175112393) (lf 7010456380421731205134) (lf 16175112393) (lf 16175112393))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 918833285130780700) (lf 1466419) (lf 1466419)) (node (lf 62127843418129) (lf 9372081032898448162936) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523735087) (lf 990876590483390486) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182836931263069331460) (lf 442375) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 136901614280857) (lf 11677384750) (lf 136901614280857) (lf 136901614280857)) (node (lf 12618104419557713788950) (lf 124809469231136) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980549813) (lf 7010609512704666730528) (lf 16980549813) (lf 16980549813))) (node (node (lf 123156108083344) (lf 1144009971790233646) (lf 123156108083344) (lf 123156108083344)) (node (lf 103366442483872) (lf 136353267253326) (lf 103366442483872) (lf 103366442483872)) (node (lf 139653010940118) (lf 78074720927756) (lf 139653010940118) (lf 139653010940118)) (node (lf 3195139) (lf 14899675192) (lf 3195139) (lf 3195139)))) (node (node (node (lf 106501) (lf 3359055) (lf 106501) (lf 106501)) (node (lf 1062952877964951692) (lf 125353386082394) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 121510062301325) (lf 9298239976024551850036) (lf 121510062301325) (lf 121510062301325)) (node (lf 909411) (lf 7010609502809062080526) (lf 909411) (lf 909411))) (node (node (lf 113811198713999) (lf 3359103) (lf 113811198713999) (lf 113811198713999)) (node (lf 31339638464533) (lf 963872580610506780) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353741) (lf 9530269710) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792661942320) (lf 103364159832086) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2214797335) (lf 737285) (lf 2214797335) (lf 2214797335)) (node (lf 105015911276699) (lf 117659824472116) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002144061571270) (lf 16845684774) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 104464611000356) (lf 16712130791) (lf 16712130791))) (node (node (lf 125906229436579) (lf 102263507337270) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369576645) (lf 16912449626) (lf 15369576645) (lf 15369576645)) (node (lf 123709890961617) (lf 5903651734897633214476) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162383) (lf 108864402407486) (lf 3162383) (lf 3162383)))) (node (node (node (lf 139269) (lf 3473755) (lf 139269) (lf 139269)) (node (lf 105015240155279) (lf 1144039658738401380) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322920480632667160590) (lf 1135039055815114806) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1859787) (lf 5903651739295679725588) (lf 1859787) (lf 1859787))) (node (node (lf 5436219409) (lf 98965106622492) (lf 5436219409) (lf 5436219409)) (node (lf 103915996881045) (lf 113255738097692) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761491) (lf 1022405086409916438) (lf 1761491) (lf 1761491)) (node (lf 811059) (lf 999890387076431898) (lf 811059) (lf 811059))) (node (node (lf 12416458905) (lf 16643981317) (lf 12416458905) (lf 12416458905)) (node (lf 12685107381) (lf 15435874358) (lf 12685107381) (lf 12685107381)) (node (lf 12691900407449987383320) (lf 124809335242812) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16711884985) (lf 114360350015526) (lf 16711884985) (lf 16711884985))) (node (node (lf 1384489) (lf 131950455947318) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 136355548954736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859779) (lf 990879888347234316) (lf 1859779) (lf 1859779)) (node (lf 3326231) (lf 14899789894) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1253521) (lf 3457383) (lf 1253521) (lf 1253521)) (node (lf 62125695688721) (lf 15033171996) (lf 62125695688721) (lf 62125695688721)) (node (lf 8191291231262545068174) (lf 9372062984415078187066) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974509) (lf 7010510426915794632724) (lf 1974509) (lf 1974509))) (node (node (lf 1812127763) (lf 131950321729564) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855638) (lf 131948912263196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443482309) (lf 1130517866014703642) (lf 16443482309) (lf 16443482309)) (node (lf 1859763) (lf 990900780007997466) (lf 1859763) (lf 1859763))) (node (node (lf 33537319477275) (lf 837765197262700590) (lf 33537319477275) (lf 33537319477275)) (node (lf 139650796044462) (lf 113263388508236) (lf 139650796044462) (lf 139650796044462)) (node (lf 50033349713947) (lf 15235416144) (lf 50033349713947) (lf 50033349713947)) (node (lf 1139548161054703804) (lf 118759067680816) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1515689) (lf 963882476215304197) (lf 1515689) (lf 1515689)) (node (lf 14027399365) (lf 918829986595913774) (lf 14027399365) (lf 14027399365)) (node (lf 16040911047) (lf 990900779068473356) (lf 16040911047) (lf 16040911047)) (lf 3244337)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 15906250917) (lf 117653784674309) (lf 15906250917) (lf 15906250917)) (node (lf 12249124497688531386380) (lf 9371783757939645825076) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16712081609) (lf 6936696425724523053070) (lf 16712081609) (lf 16712081609))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550840499) (lf 1026919677798285340) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461164236816) (lf 1022407284762116108) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194319) (lf 999887088273063958) (lf 16175194319) (lf 16175194319))) (node (node (lf 810731505810817156) (lf 12482723847) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1531963) (lf 117659421818926) (lf 1531963) (lf 1531963)) (node (lf 135804653084887) (lf 1022420480512458788) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023543) (lf 104464342564896) (lf 2023543) (lf 2023543))) (node (node (lf 11208532131) (lf 918833288956182580) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 123159664394326) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 6493920523659648335884) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 7969849227131725791292) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155205) (lf 3244369) (lf 1155205) (lf 1155205)) (node (lf 26941189349391) (lf 138547391594586) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886822541) (lf 1135009369000722486) (lf 130305886822541) (lf 130305886822541)) (node (lf 811051) (lf 107761669537806) (lf 811051) (lf 811051))) (node (node (lf 927837190414786694) (lf 3473791) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 93091568025198314593337364) (lf 1144016568389681180) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353681) (lf 1022401787740766228) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177937) (lf 999913476552523798) (lf 16175177937) (lf 16175177937))) (node (node (lf 3825410069) (lf 15033475168) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150619963546) (lf 126455917625396) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076798002144061472918) (lf 15235153968) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 990888686185218086) (lf 16577781975) (lf 16577781975))) (node (node (lf 1368103) (lf 113258623778870) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 131956428636256) (lf 56630151028807) (lf 56630151028807)) (node (lf 1013431976714764496) (lf 7305604284502109274124) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326223) (lf 108864805060676) (lf 3326223) (lf 3326223)))) (node (node (node (lf 335889) (lf 3375457) (lf 335889) (lf 335889)) (node (lf 105015105904783) (lf 1144046255673950320) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609573945543) (lf 1144052852273938486) (lf 122609573945543) (lf 122609573945543)) (node (lf 1663147) (lf 7305604288900155785236) (lf 1663147) (lf 1663147))) (node (node (lf 14026940559) (lf 112159246352412) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759956) (lf 1080977167783411740) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 1022431474689376278) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 96767358402586) (lf 2056437) (lf 2056437))) (node (node (lf 1269787) (lf 16912523388) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 17046683702) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 16845865020) (lf 14564384921) (lf 14564384921)) (node (lf 1007707) (lf 14765309990) (lf 1007707) (lf 1007707))) (node (node (lf 3288670245) (lf 918836587491065914) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489704943750) (lf 139654620758136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13134604257418382426148) (lf 91268860657676) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3244321) (lf 14899871824) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646745) (lf 3539307) (lf 1646745) (lf 1646745)) (node (lf 1450159) (lf 16643981340) (lf 1450159) (lf 1450159)) (node (lf 8781650092016033906830) (lf 1117005965339344974) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484301) (lf 6936804515414115024916) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013707411) (lf 138546786828293) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 1026943867054456860) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269854691524) (lf 138003608715290) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8389599349) (lf 118757591285786) (lf 8389599349) (lf 8389599349))) (node (node (lf 18143888187405) (lf 963865983540641797) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819308721) (lf 125358016593996) (lf 12819308721) (lf 12819308721)) (node (lf 12765696388194831515674) (lf 16846094424) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1720444884832141422) (lf 7010609525898806263864) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1433771) (lf 1008918475643289676) (lf 1433771) (lf 1433771)) (node (lf 1712329) (lf 1144009971319881774) (lf 1712329) (lf 1712329)) (node (lf 15503777959) (lf 118756651761676) (lf 15503777959) (lf 15503777959)) (lf 3424567)))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 15906349221) (lf 1026938371710943318) (lf 15906349221) (lf 15906349221)) (node (lf 114912724082829) (lf 8855401024664405458996) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080990369708572840) (lf 90169483231246) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 9887797105876965343236) (lf 3219847) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550824083) (lf 102258474139676) (lf 12550824083) (lf 12550824083)) (node (lf 114912858316945) (lf 124809334849548) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911023) (lf 91269531746326) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546404981246148614) (lf 13691314252) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558541550600218) (lf 131953073193006) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135804250415255) (lf 138003474579492) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147447) (lf 118757993938976) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013854883) (lf 98962086723589) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 136353804124246) (lf 1613893) (lf 1613893)) (node (lf 193520556703776) (lf 7231790286609372577804) (lf 193520556703776) (lf 193520556703776)) (node (lf 3227913) (lf 108864268189756) (lf 3227913) (lf 3227913)))) (node (node (node (lf 122887) (lf 3211609) (lf 122887) (lf 122887)) (node (lf 34637770711055) (lf 1080987064797626464) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707800064226900869260) (lf 1080977167783411766) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941731) (lf 999917874062229518) (lf 1941731) (lf 1941731))) (node (node (lf 2214731791) (lf 8926216199) (lf 2214731791) (lf 2214731791)) (node (lf 101716973740181) (lf 1008918473160097820) (lf 101716973740181) (lf 101716973740181)) (node (lf 8855446076609906966672) (lf 1022420479438716948) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974965) (lf 122060555862038) (lf 974965) (lf 974965))) (node (node (lf 5973155865) (lf 15301910628) (lf 5973155865) (lf 5973155865)) (node (lf 33539064504349) (lf 139650057355316) (lf 33539064504349) (lf 33539064504349)) (node (lf 66526963769431) (lf 124809335210040) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988264583224) (lf 101166210285606) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 56628540203047) (lf 6040240133) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 131956697071716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976446263456) (lf 6051252709085342334988) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277077) (lf 14765555780) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1187975) (lf 3514795) (lf 1187975) (lf 1187975)) (node (lf 7010555477762724118670) (lf 11677319196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405666967695) (lf 927843783860142138) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389533805) (lf 6936696429023057936404) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879587985) (lf 117656804573212) (lf 11879587985) (lf 11879587985)) (node (lf 31339772796967) (lf 117653784674332) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832787653) (lf 124809469149206) (lf 14832787653) (lf 14832787653)) (node (lf 2056439) (lf 7010609509406131847194) (lf 2056439) (lf 2056439))) (node (node (lf 102264984453258) (lf 17046741118) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705591) (lf 12482986042) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272265) (lf 15235317828) (lf 15101272265) (lf 15101272265)) (node (lf 2056379) (lf 103365904662576) (lf 2056379) (lf 2056379))) (node (node (lf 11879653543) (lf 1026922978548154426) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 7527082325669036064814) (lf 5973286983) (lf 5973286983)) (node (lf 15369543845) (lf 6936804511016068513804) (lf 15369543845) (lf 15369543845)) (lf 3227941))) (node (node (node (lf 1006739467) (lf 3441009) (lf 1006739467) (lf 1006739467)) (node (lf 11879702673) (lf 918829986595848220) (lf 11879702673) (lf 11879702673)) (node (lf 62127843434569) (lf 9298194958719975735382) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211047) (lf 990895282047123476) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 11677319173) (lf 14161207443) (lf 14161207443)) (node (lf 11511025036863824265240) (lf 1035953265466703900) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1098999269451923604) (lf 1022413883174158368) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389566517) (lf 6936723457217891975200) (lf 8389566517) (lf 8389566517))) (node (node (lf 10478020867438799912972) (lf 95666437832750) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12685090977) (lf 138552156323916) (lf 12685090977) (lf 12685090977)) (node (lf 16980353229) (lf 1859806) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529086) (lf 999907981276004408) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11745452195) (lf 1080976069681348684) (lf 11745452195) (lf 11745452195)) (node (lf 6107537483) (lf 9150422825756193669166) (lf 6107537483) (lf 6107537483)) (node (lf 16711999717) (lf 5903624714399380570126) (lf 16711999717) (lf 16711999717)) (lf 3309881))))))
set_option maxRecDepth 524288 in
private def p36668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fda8a0c7011113225c44486d29083223c42047af913a1eba89fc88f0fad1dfe39086870efe14d289ec7210d0e11c43bfc3b50efe42bc2f3513ba102201a89cc89f0f4d44de0a8913581be01ea5fac35f06c22fd2899c181071d44c6143838ea25f1e9c44f87c6a25b162c6c04a2f945e28b403d47dd8fba1e72895c54f0f4301743d08842892f0f9409e85990a9e125c420888f106d1f7e44787de949f2934527807a90a3035c03d428d85020e320b2c723098e15cc428885f101222e418f86330efd058e0b2801f02c50a2e146828b00f544a613d869904c914060eb81a689f313e436d8500a24f0e6c1ca84f6a24b0a7c14e90b2a18b1d7435190c4a247202c40a8852a2431d74399869b0f0d447e3ac835f21b943ce87987869073225c41c511d81c601ea80cc75902b2406288dc8151015446613b8260a22f09dc13247f98ff24206441886e915f1d641af90808ef322bc40087550ef21b2c18d5115a01e2282804c75f2011444e4528858a2232284417c8b1105d42162e29084a21f1c843438776a21b0354059510b8776179a856c85d215944260468160a0134024199476f8cd61dba883c49d08e14416201843aa2070fcc03d51018aa213da87fc4c70ae11f663ec90fd8f42017287dc1e90c45211642287ff90aa1ffa87cc4c70a1d43962a890e4a1ef1a0442450f58f321dda879c6e5066543c63408776a1df1a6435e487590ea18ea876c6950f09420e39a878490970eec7e747958f2a228a3ccc757115e22cc3cc87951142212c841862b0ed1426e3ab83ff0cce426a875c75f04020d9c19b50e984021962873c3b1087521263ab885d109242b2872c4cf0a6543063af820106da1a8c19986e50f19212642487770f321afc86050e391622122856c7570aea15cc31890ac8efb1d543be50e180e601dc0c750df8d2a1e2a86ec7250ef521763a988af11661e643ca88a1109643723cbc79710b941c602e9071060943762ba85730c561b0c3b150db81f604a2853c681214d43667ac82e71d85435e2c08fdca1ab1344269802a8a6f1d7c39a83690f1114c629b86e30a61434e34787550e4a0d8c3bc50d18816102401550cf862a0e3a866c7550ec64234865c7550e421a1c3bc45eb8b8a17aa864c5cd0d3a0f3439b85faa18f100c84f50c586da1e1a0e3c5cd0ba2071a438c76b0c7622844588870a1871e5c42850c191421d8a85fc667217b1d5485c8763217722843cc8849115e3ff285cc4010d1a1d5435f86c30eee12fc2b850b7914a212a85ac65f0d0242743bb50b3880e101401544bf897e212a858c02702c142be84488b4a15b1b243bb50ab8b9e174401550a98e461dda416c883105915f62be86770ee1429e3928776a14b1aac851c8a3114a21f2850cfdf10f5427e33d9050a13b0ffc3aa909b91661e5442588af0f3222843b186c30ae1426634090978eaa1de284ac8a10f3222bc3bb5093833e0732848c20104c9423e2e5867520a1423683b88aea1171934324834b0665422644b886ca10f07cc120487390e618ea842c3bb0bd54016802877ea1071d5c2b886c30ecd420614a831aa0ff07cc14a83228eef1d543bb507d8ae2105c83dc849116220aa83cc84920ef22c445047eb91061faa83ac1c50d3e0722839c04b038a1a7c816430386060174838c7fd0f4321e43d045f1872a0f42126c04b0be209340e342dd807607740cb81b485a70b4c36e82dc8493012c0ef8249038941be3dd906d913e1f52835c0c5030541a607c80f70de5419e14b8332a0cb0fa422c84bca0c71b94378852ea0c316b435e505f8a22145c379505d8072052c03d505b8bee0fb48205059809a0e6420183cea0af19cc336861ea0ab11841cc83cea0a7187482983d507a6115c1ca843aa0a70f9c1f4843a8c3b118430e50518ebe07ec32c504f8d3a41362018658a083012c820504b8096078403d504981ea045a823c1db05fd411607a814b022d410e44f87eca083072401483d2a07f149c29086f2a07b0fa422b84c0a07701341f6807aa07300dc819503786ee3c2281ac5cd0eba1ccc379503381ea0b2c08b5031814a19ec113502f86f20e0c7b147dd913e1f72816c1dd0096065c0e4502b849240a602581df0395409e0068005000201741de879b1043227441050258eba1cb480d5023895601ea810c753203a15d418e88490d8a407e3cc88a10ed540763a9880110121e643cb88a110a215cc2ba86c30c561daa80dc6a306d61e1a80cc3210da215da80bc75b0ce21c2c3b7501586220c4c03d501387ee01ea808d0110ed622843cc8801110a0c6c31b86d2a02318a431686d30636222444b8804a01f22c4400500d8eaa0a5439283231fde1de2805c50708953fe67fc859a897f1e5445944b9897201cc25f50098dba1dba803c75f03f60d2c19b4ff78eb61c347fb48038eaa200c40487950f2e22cc42887770c6215d2802cfef063d400e3ad86790e1a0d643b75001852e0b6a7ffc7c9111e1eca7fec7550d1a10043bb86c90ae13fee18582d69ff33f7c42b4ff78cf21dba7fac1b31fe7172c1d885e29fe31d7c0fd83389fdf22cc7f6c8a510053fae149831a9fd31d6c3b747738eb619e43b94fe787e6188a7f2c22706ee0b527f1c7551092212c3cc8795114222cc3b186270eed21ce45288729fc30a541904fdf916222ba30ec39907ad186e30d80790c39) (ReplayFast.packedGroup 6 0x1d4c3b147698ea61da22bac7570ae915c63ab85708ae71d5c2b945778eae15da2ebc5c30bad17662e185d888a3013422851ad808e46b28d1c66f2345451e0249146a30f1d748c3515d8eba4572886c0472219458e24e9162a03f19b480f51818cda46024bdc75b12f547260fb9128a1bf1d7486f476f8eb61dba876c75d21d9420e3ae9082a127012c849424d83be0932839c1dd20e541d602590748be301342f850db8092436a2bec75b0af9471e34690a8a0cf1d7c833461d809a187282ac04d20a9411601c9044a0b7078c82d50498072412281cc14b2071406e3ae901a838b012c0e241c9809607220e6c04b03990f4e02683d287af01341eb43d1809a0f421e7c04d079d0f5602683d48f131d743c447878eba1e1a3c5c75d0f151e163ae87848f1b1d743c641cb8096072a19dc75f0675029601b80a4834317440d0439d8b9e0e7208bc039022d02d602380b48173011c05c45fb8b9a17ea092c049024904a60248128824f012409340b7808e02da058c047016102ce02380b28247012409141b5807606d21d9c03d07650cce3af8332866b1d7c19a43378ebe0cda19cc75f0671178e2e585e28ee31d6c3b8476d8eb61db28d7c047235d31a63a98c6899171d4c645513b807644ea8b2c66f22c9071e02581c6a38b0da40b151c3867a0e3a3cfcb1f037e2f1a13ac05d0f3e223c3f78274a3830d541c751bf8162023c8dec0910cb13af629f8ebca3771bcc08291b4a373135426b802aa36f3c547d085991f4d46d632891b4a2a304e401a9150a36b193c04b90aaa367114c2d284baa3631a1c2f451af81ae11548d6445188a20e641e851ad812202ca8d5c0470096098a634c7570eb231a2645c7570eaa322a8c8d1912353013429851a78ba219440da8228a34b1c1c2b38750a3470a247e551a19c6a08ec7a4519f9dae05b46ee519b8e6214cc36d8750a32b1cc438385550ea14516011840b2289464639885310a660e6c1e8518f899e13f28acc70722b145be0b581771b7545b60a381450ea145ae38384df0de5458e34b840308e544ee031801d0369382e7058d8302e237fa889c0190036058280fc697093a1af27e5c69709521af2437d16510dd20063a9901e8ed71d4c47e876b114222c44008321149b056451c49e187763f2a4d6d10f10c33f7c430486f807200ec8b1886e934b0d841ae89d4930b17143458729233521be4bd913b231e18348cc89a5230e21bc4b289a3132626b433186fd03e62612437c97b134a44ec8cc886e930b0d848ca486fa30e463c3a9860d130a260c4ef8a4d06c21a3c3018feb148a201c2e28721110621bc2f481bf138d261637f9187231e00dc01d86632226180c4f0896d131e2614143822906be1a1c0f8877893c3463c4f0835d06c627a24f0c603231e00dc01d89e0a22745ac4b448a3a226228a8b5d187231e45ac4d7836113a945ae33186ff230e463c01b803b22de1a3c143822903e21de48c789ae934b44ec8c791990ea618341ad91910c0645ac4b289a3132626942e181f3052a45b418d516ba27646648c8860306b6463c3a9860d22d6260c4ef8a451fd646762e2916d837e1ca43458807110621bc2f4516b85221bfc1ad918f0ea600dc01d866322da25b4143822903e245aa4f0d16f050e08a40f8868f0cc61bfc3bc89e0a33706fc2f449e1a19a27828b6d18f0cc61bfc1ad875322da24528ccc03700760cf48cbc287045d465634787798ea61de28c9c1370605460e01c803d230546468c7899106b61d4c30686ff135e271c4b48feb0cc6407a8b7c60d22de29328c7c03b006e46228c6c6fd2317198c3b2c7530ec9462614381fb0451461e396915ca18b1cb486251859e5a3a041578f78a307158427c5181806e00f42578444a2ff05c4672517d807200ec3849000a2f71a5c25284748ecf1d4c3b34feb83e63faa8bcc26b048145de73291759ba205c476551738d2e129435e5077898e15ca3bcc76520ee1de28b8d111089520d644188349b8f36cc6e381711d8936ce0b581771b6545be33186ff0ea627a44c7916d83e60a4c8b5c31b203f407c40045138a261bca8b4c2a10de5459e3ac81f306ba0c6a89dd13b22cb00dc01d827b03ee08a289dc98b007200ec89d89ab22c70c2c1aa82d2a277180c528868b0c1a292c2e1803700760a1c114822f03e207ec19e89e70eb20a4c4e98729037e0d742f4913b0635458632686bca2bf1fac403515d8d2a1e1a8a9c64d045121b64368897106525ee4bd8037007619548a986bb0451456e2aa852e90cf220c43351538c92454a8acc56109f9455e34385e6a2ab223c3cf805c92f719244bd9153850e1af23eec05d0fba069a89fc865112e229a89ac14500f5351e89b8d470ea1410e41e87c5913a1f126b3d081109d351e0a79134910f229444386d292f7185c82186df0dae351c3a886bb12f64052697d13f0f9125ee6bb8d390dd21b7c32a86490092011c025804d19c632d469782631ace14d411d850712f545468a6810b229720fc3ddc89f0f75410e25b84b322951e9e3d3904304e9453e3f68274a29b0f8c2a7514b8b0235f2896c7d70311351e6a384b7095215543ae912c9a8f1d3c35d86190ace01ec32480470caa012c13180491a8e34e46718cb51a5e0b9c11d896aa29303a408e5147828e048a836d06d0f4d45161e98476a28712dc03d47f7912e)) (q (ReplayFast.packedGroup 6 0x1bdc5d5858114ea0bc45b38159068640743b38863114218e4871857485e34b6439a82f120362c7a96cc58d08061a843c386e1213d0bc68908bc7037e1a2c37b8729099e1cd43c3864d24fa2ce414882f9068a1d9c45488a721021fdc42a85eb05e21d041da81190a7614d2929d2530b014b5e5e88bab16a20da41b58b67163e4b569648a748fb31f640c152c98ea605641a192c8a13b1714394909ca5a71bdc8f94ffb8e123fea968c65704554b3e14a831ca59b407418e52cb828e049a929c72d24a61e1c18586a1232a1632636c0d9087d305660a8c2f067e31b260ac34506863052964d01d11014b1e201858ca58b07840e552c380e201d40c75253a2421d7439687070f0e191c350858d232a133c2aa83130622494c90883ed0c3d4b0631e86451fd54afe36a86dd0f0e4af63268332a5771a8c1008feaa573053c0c7807106294ade03983b2a56b1c441d952b3899e13ea958d0790ae94abe1d384f6a55b01bc26152ab852e0b5a954c32902c54a9e23c859e843f087c32c52a58286048a951c36b0f194a863dd879aa53f06cc94ec6750bc54a6e1b49288a5331a9432c529783f60cca94ac2970de54a4e86188b90ef549d638c9274a52322cc947c7950ec54a3633186fd0ec54a2e04780b8a51307ec93e5287840e4352942c1ab044d4a0e39b83cd099e15442975281879a11b293fc6ff24e549f61a49066a4f71ccc34d8784a4f30d9c90b5277898e1c8c93ac6f724e73f8c2b8862b0c6242543b14815902a20da938c76324df189c3bb526d9fbe15c43188776a4d700841505269a18615ca933c53b0e7949968468764a4c70e541e751dda3e611ec8ee88aaa4c3438c2b8525f8d361ccc2fd81e30c49497626784f6a4b714d40128122a4b3067c92bc1e30389495683482bf022d494e379853501fa48b290dd21b116549461a2876480bb0e8c409805ca49f19c4385876ca49b1be42ea524ba0a611c2924d00d0e7a491e4138890a48b215439e4f1f9e3e3c6c2838e98a46f1cc42ad807900ee01cc38384cf20760fcc91b5243a12e221c45952418d460804134523f85ea0b5291ed0c30da548ee04680b0a4731c1c2b28750a46f13f429a80f3024548d63ca8892a4670ff443852318af216da917c0fb245b0514091522b894e16fa8c8c7312322051409191a7004e0f42914c1230a65489e0c69014a44b07bc30f52238df21cfa910c2971fe1487e0f78622a43b19e48fa41ff84ca099c0ff81c8a43742dc2b847f18fe21e7290cc14b022d485e1008332a42b482c2ba5213811a02e2908c5cb076213f4907d069022d09ce3ce87f104e548362bc85c0a41741e43b251898e6201d42ae91890ea148260fb8658a40f15e41d884cf0aa21c4427b50e78936100c339857921cd481633990e6a21b02348865203811a02ca900c6a323ff1cb43c251fd84fe09f403d51fb8d46420a8fcc36b23ef1a8c3c551f586b23fa28f9c6670ec5478e39a901a8cef19dc38691e2a3d707cc8f551f18dee47be33391db23db41e43b151eb86861d948f4d115063d479e06b80b6a3cb1a8484151e38afe1db28f0c0e1031d477e28a856ca3bb1e5c2cd51db898e47661ff8570a3af1a842c3878490e31d4c0f9834310e1475623d8fd48607076c18151d383da187a8e8c4010ae1473e14290f2a39b03f409151cb87a246fe0138122a36703ec09151b187fe15d28d3c5310a5e135c091519783da4626382861ea2af14fc39e514983e60c8a8a2c1ed0c4544f6396910b8d421e12419c8331072143287fc0d5016d11be325846ea1e70a0c03d50dd872a0f4a84ec889109a15ca83fc87310d51dfe3aa877ea0fb1d5489e50778eae41f2808c7532021414e02391bea06f172c8d350338032451280cc3ff203105963ac8164a06300dc8184497819a125a806c72722153fae3ae90f29fc3197c84e4db3809a414a458c35f2019229620e91b2913f17148d8489d82f236ca44bc7591fd522560209148911f17148ab488d8cde465a445c66f231122163aa907691071d5c87f450180661402440c35d20fd21e63aa90dc90ef052c819486986f240da18fc759063d17562e185d4821300c408445e78b8a179a0d3c033034d0e8e01a83a2874b00d41d2409f805e027a04dc02f01350276017809c823f010408f411d80820472090c0410241046e020811a821b00c408640ab807e02aa056c03f0159070602181c0821f00c408741a9806606a2085c0310215218e3ac8fe0877f01141df43bd808a0ef21e0c04507811dee3aa877a8bd317142f4485f914a218a3d1c8b10f45209e4588868802721e4009481b90f2206a3f3c8790fcd1f8643c87e08f5721e43d547b590f21ed2412c879104d206644788188fcb223c3f247c9911e1f223dec88f0f79205644788248feb20543fa483b90be20ea3e8c85f0fa121d6441887490cb220c4404855912e22523f9c8970fe5207e44b88649027204c40f48479026211a414c8131051204642a8810901f215440747f190aa1fc23c7c89f0f1d205e44f88168fc722743f146d3911a1b4a3d2c88b0da51e8e44286d28c7721dc31d405d8f4a01723cec7a300b91e6e3ce805c8f231e6c02e40138f22004a3c9c79300251e3e3c78012a00b0d84347875502b207cc802480b9016205445d909686371d6418d43238eb20c8a18ec75906390c863ac83208ec7) (q (ReplayFast.packedGroup 6 0x1d243a186f2834f0abc0d353e3824a4f8607f80fd0de54f7e04280d1014a4db4058920988061a9490448298022002422480ad077a1ede41487b6a7bb009495253db81d20432222c63d0c9610fa178c61f05e2189221ec4450c8610f29ecc439084a19629ebc29d040a0ce29eac7ff0f814f4e1ed839302164e941d153d18fc6070411880b0a79f176c21483b2a79b17cc28d83d2a7970314017804101d21e6c3dd93c6a7931adc3598658a78f05dc08553c581d605ac08553c38e9e0fe431093c30bc54e461f9866d27214f0e3a7939f278319a431053bf8e26178a826c3ed0bee415c82683d08f9f20a43e7447587260e8a237c46f08e94ef634d878ca77716647ed47ad8746204c3d653b98c464ede03a856ca76b038c26153b380de15b29d8c42f09854ebe06e84c0a75b4e64261400f8236003c0e053ab87da0f529d4c6d50dc613ea9d3c63d0c961102904c67b24114e9640987c2a74705442b653a180f201c4260539f8e9e188a9cec0fb228d429632f90a4a6e701fc9b980aca737190c32b8226a733107c2188658a72f07640198041026243f29cac1ef07f21d3c31244db89b613a43795393a1021e929c8c5db07654e3e08086f2a71b03a4085538b833606d29c4c2c5022d0b460f4802520d20b449c3c5dd036907760ee81c4a70b177c312538382124e06004809aa6ff1d3c18a537d81d605c40855373a6e6027a9bdc4570a520f3a9bcc08701494dde0498160a6eb01fc056809d26e744e43d8537182124cdc08e536f8e6a1e1a9b6c08501a202ca9b5d0971fdf3fbc18d536981120374052536783ca06d2852d0a50ec54cd68689334a6cb04bc9aa80ef0f661f2408e5103807a440a9b1c8550e7d4d8638e853f0a194d7e38a90d509f94d763139096a6b71e8c4485359a27e17529abc0c1017e3c129aac08301594d4e06680c31c294d463e4811aa69f00c401a80331ccd4d3639090cb215e223a86ec3e721b94d2e42a88b4a693064c0d3534782b247aa9a2c1db04e91c263af82970e120ce432886f2a68707ec19b5341869a48740fd86dd06714cfe8468768a67b050c093533b81a602da99cc109266f1eec3e353358d3a1962999c39d00554cc60438160a65f1a3c84b532d8fe60ada972c29125c94cae37b8766a6530cd419b86e50c9a1e1a993c7ab0f7d10661ff8418a64743f499153258e321dea95dc36d25754c8e421854aa643199c3b4531f81f6049298ec6c90c6215c298dc6bf0ec54c6638c909ca62f1c543794165a006059298ac34d1fed4c4e1fc8624a6230d0444b530f86964a5a986c70f1fd14b063868fe8901f0da41a692bf25823fa23c9c80f0f254c2e38d8888a613037c0c753078e1e0d5c7f4530586860d0454c52dfa5be0c82981c1f704554c060fb8264a5ff1a8c1b6878ca5fb06cc16d52fb8f2a1d92227c4010d22113a97cc32b0de505960b28bd0a42f08041b390eb242e0a7c0b08277011a099296ec4bf0ae94b36868865882cb05945d5509d8ec642343bd416596a242740b28b67052a0d7c93fca7524430d0c0ac92cc82cb2d4484e8a75244205945e752218e4a1bdc910835b06c64b7458f88a725b2215459c82f90e7d059653a8165213a1d7c5a88725244235fc1b18b1f25b22ce493f84c7173a47362aa8707099e1cc48ca85330de60c4c8e652f7a1361dea96ac55925d942760b28b5117a647e458f909d25aa2d9a84ed27b178e1d4c1b4879f0f121e2c59c86e50e6a193414886ff173a0cec263815721394af63c4878b0dca4af297ac40325031a7494052f38c6a15c2975c1631df546468ca8555246e4642845c3690f121e2c372908aa5471cb43c4527d810a00aa645c6a325451e7e1b483490f161934833416582ca2f42178c72f0bf505965d5879f24fa322c17885a70b462d445e98725173a29d426392eb167249d45e792f316ce0d7c1a1815902c94bae14886ff068a4bac2b8862b0c6a407492852f38e4a0d24978830b07122f1c1ad83670d0e2c7c9739096a5e31cbc7f152d986ce4b6293ed27d17554bbe1b3827707154bb63988fe2a4a31bfc9284fe583663f94199527d97a20bc42c1879f17a62e3485f927ca5d7430c45587650cce49f62bc8b7aa483133c29a479f85e216142c38bd10f3e2eaa431c72d1fc51e7e5a88b9d171a29d426384010ae2213c42990c3106a420488d88ab0f3e2d9c0ac83432592218c58f862d204a1d9437b8bce8f3f2e74395836922422f1c34483bb089e17ac05381b724821e7a905c66724153f8e384830b0ea110ce326927c85e30bc42c7859116a22f4c3928bab17a2133c4a6894b0b0229d49768b670ebe4884975835b06c62f3c58f86f724ea080496c86a51fc64b743688b39215a229c17c834502ae1fcc42a8741056e0cec29d810708654bb6392815906be4b82975cb5117a61c942aa8731099e25344a5875f24420d6c1b18b1f04024b643528b39068a1bfc87a8fe30d0e42b45e38157079a0cec29a829f08664ba60a08122a4431c94970887902ae1e6419e834524422ce2973d0af13091fe639481bf130a1fe417652e58b8a1ca444452e3852e0cd2970c85d0ef548de0369236a5bf18e42ba52dda5ae4a2459c44338dba1bbc89284fd086619627fac7111fe94b6e0d985e2a5b3080493e52d7868a494e37f8766a03b1e8c45042f196a24b5c9298bcf17a2) (ReplayFast.packedGroup 6 0x1a843c651e588de100c23693a70d4a5322235c58923c9118e231846b0cb1091e12382510cb153c6283811ca70b0fcc9c254ef8b4e063a2eec5dd05b953b63ce94eb8ffe0bfa8a5c10b22961522a74c469079d539e2349202a9cb133c2aa870709f9538e99b810aa8b3032ca2c54e1830a41bc08554df87ce11a4931501381c6404aa6ec03507c643f26c8c0830155227644e8d9102de366aa6dca7b29b329941b08a5ea98f1c3c38581b4a8d719e436c91f4a6cb531c0bd816f192534ee05f93649a2b52cca354cbd8ca2536265dccbb1a2a34ec1598cbc995302fc65454d9845a530411554d78dda1b641cf84fca9ab0ab409b8108a9a704b4a68c0e90235533e1599348a99b43f43df810aa9970344a64c0850161531e673816d1931531601d80370459530e0628d498102026a675cd4902de33aaa60c5cb0ba24d9aa5fc0cf018232a2a5ec57f076532eea5e8cbf055632eaa5ec2ad055e345aa5dc0d7010a52e621780a48fbb064c3ee54b7a96e05e40b78cb6a96f32fc0b58ce6a96b03140668c9aa7071eec9c154aba95632640bb8cbea95705e4a5554b38032017c05254b1844e52be165949ca95b021405a54ab82f63242a54c87f0d5552161f59484a94f343c6b685991ae552860628081294152964168416981319746045043823a410c2a454a3817a43f240dc1411035528604d906d0309527e3e987c5023552762e585d128dd526e00f80a4a93304bc08e5497819609d2a4ac0a5003e045aa49c6e10dda17342e785350a66115c1e854918c7215daa47c5cb0ba207a40da548d83d208a2a45c45d26d952260ac9487898e15ca144c2890d7952162e685cf0a2a0f4aa41d1390135233646688cf00f5520646488cb00f535d66ba8d6f0b323442a3fc42707de0ecaa36c03928d951f61f780dd0856130aa3dc5cb0b9a0194031861ea8f3342c64f817702da3314a248cf0a8ef072413053b181ba4ec2a2cd15528b151d63f88270a8e70b74130547181ba12eaa37c1e70369337e6b18d730a0e337aa36c0f528d7021c855546980ee01d430f546790a6446c18e5465880215d2a31c3f70d76518607184c0a8bf1a0438c90968a4b01042928e088f431e842a44815902a1252a2ec63d0c8a0992292c045008638e471185f70a49516e1579041822e381a292c0431c46011471c8cb51962516c0e48025033e51742929041024951760228e3928b61c1c38883ed0c41516e02181e31c45206e07981168a5b206c42145258a4a14b437954598fae061a820c07700ea4102a2bc1e103915156079814102494d862639360a8a70a741028332a8a3052408b544fa4ae17eaa26c1e90bc5512e33d822ca893053482454478e5a5002a22c0e101c60e2aa21c0db01c610fa636c0e118d95106069923aa87f1ae435a8658a87b131c2bb543b86d2437aa1cc61900f550de3929096a5db15549765435804a06d2a19c34d285550c63318be6a85f173439b9316a85b13f421a84faa61b1a54a0043518cd60d449865317899e4c5aa15c66b258150a639184c724e5482e90591daa84f49943bb5425898e506a804c1fb2011508e3468a80a01b1714806542186d24574a0fc6e5261d507683c8576a8371d8c83c91d0a8331c7429f94178ec648d691a873ca82b1cd43c45413879a501429c85fb228e078c01281c4a8230ed423c846ca4931a0c2e29248a81f0514093540d904e2282a05c8a928132194354540786d24a8aa02c3cd0e6e14ba896d1552259500e33a822aa09f1734827540186d21e1a9ffc39f0ba93fce3888ff28fdb031c138809b22721fb29fec73d248e179a9fdc3591fc94fe684b8633063521fe42a887ea7ef1a5484153338b0a49ea3d2c8750f494b6e2c3927aa50f161c89e47a385221e8a91fd2190ea144161f983b2a16b47447fad0c311561da27f8c6810cc2122c3544c098d021c646044fe58e1a1dca604d3e7212d301e113822d050a02925fec6f127ae4a1c19c4bfb893644125fcc67b1fe92fa61d3839c97cf22dc45a886710aa175c39f81a3247d2f9637282d497c7197c3b44a89a7ea22da541c33d0ed125be2ef84fc92cf06cc33a82268757197c1d5896717be1da43b1833d0dea1bdc37e896f17fe302414b81fb0cea3f9253ed3631169217e2eb885f0e7d25be37b86ff17d1259e1d5865f0ec61bdc544485f90be224a1d7cfdf212d0eae4b391f30d7e42d432f8769067a1bfc37e86f515062f7c53e896d12de2f745fe830b036619d416985e305aa045408983ab075e0a6401591cf03fa089a53ecbe3067a0a5c1858c0705a9259e4b3865f14fa2a0c5ef8bfa97c308bc11581ab03fa00aa5efc3430ed129f638389670cbe1a0442487630dfa1bfc53e8bf902b229fa53eca7d17c20ec45ef4be18cf64b6c5efcbfd02b22a1253ecbdd02b229f24b3c65f0d023fc43b4833d0ec61afc37e86ff17ca2f7c4b389650bfe0ec45f38be3217a21243bb8be102ae22dc20193d7210221942f386a903f6423c1da847906721114378829f01424cca9fac8650d553fc632f87690cbe0cf43b186bf0dfa0a5c383830b05aa4c3c1ad8ff1180f06cc6034ff1a5c2055c7f853f38cbe1d8a9f8c6ff06821d92850d0a10eed4fbe32f86ff0ec54fb620193eb8cf610ea9f4c3b109fd4f9e85086a88e931864437807a81ff03f407f8748a7cb03842da818e8e93)))) (q (q (ReplayFast.packedGroup 6 0x37667398ed502e2376273fce7f1bd205dc789562382fa3c4a1cbc397081958860fd8297069e0ce2b0fc4010aed58761008336ac372f2c5aa81bf1645586621184370cb1217e32e885eac2f0ffc2bb5615aa120292603cc07010e08b2b09c63d0c9610eab08c39f2bb942c601190b0879701341e5802a9f8f0eec7e34827904e21ea925c64d0ca2195c925560fa71e0582b06d063228e14e2b05c29d2bd20ceab04d44d0c45491e38d867f0bd2491c39f4fe79fce178a31dc3ff0c7621d488d884f2031486e85484c724351c3e387921cac0f0a1cb02c66f0d792f9636a8be4a50b07e49425603a81e049c0a082d6ac0316148fd55ff834657f633186fd0bad4ac61ff92b1251957ee0d581a0a04712c481155f98cde57de0fd8226abeb57a49eb4a7d94fa517aaf9c1ef0c492a26340865d1512517aaf8c72d0f0d57be0fb866f0cb157b61f683ceabd71c04af153678cf6512c9b3822aabd300840128160a42b0ffc90a50098cf24022af3c3632bc64d2ca2f5265a4ca425a8a1c4b5228557969f891152621578e17c871f0e7d546e2e2951a92df07bc4b74845827e21129d6c0dd27591d2630b8748a09b078c82653358b9a4cd2908c71124211dfe2e2877ea0fb171483e55d78cbe575aaeac65f2ba914b61f1852ca9c304d4a70551387b6544a924c727249141de1ff9076ab430fa4ad055718e3255c2a7fc08329fd52860b694a09053030c41453cb825e4f2a974c0f325d14f0e0f793c2a7730fe49dc518980ee462281bc63f206d576634d95d8a86f1a04a1b557f83d655faab0c0c32ac154060619500a9e304cca7854cf83a2533a68ac0371a294f1e09a93c6a6eb02f49ba53e582924f9223ac3df08e9578609993da834f07640d3539f83de4e7a977c34b25dd577e38d9222aa9b07a4aa655b587da56d2ad8c1e92b614f3e1fb93ceab470fb4ad1538783d24e1aa92c1512a4955be203956ea6bf044c9af551183ce54429c2c1e927094dfe0f7937eaa0f0fcca83554983c655229a4c1d12691577632e924c997b18fc65e54c382da530a806c6892019576e07e9146a79b0fe49e6537b87d24dea9abc0c326ad4d4e0679352913f1c8444f4895825a2252447c721111d22063ac888090ef00e443b55bb81a256ea292c03f0a4952b606894aca77b1ccc9de529f8e264a7a931c3e724c511461f4845092f719044bd5073832e41ca2f8c3e70be15766399944eabaf4a44a1b559f8536567aaead265286d452e09c914aa60709ec98155d3a23622b43b355d18e5a43b2ae7c1590ae957368618574ab9707ec1a595c986d23faaae3c5752b8b12fc84b55c38c4e18b49b555c183da1892adfc3e5019e1e42adec3e908ae0f52aa6c3f32a9956ee042936d0d4a02c2adcc0410266455212dc20304b646f2adbc5790b2156d62fb83d0ab671a9423855b18bbe06d2ad7c13f22a9001e01a881922aa001c1d155ad81aa48eaad5c64d0cae11daad0d463079a5682ad4c0dd085e4de2ad3d25f0c35569631e864d044d404e0f69012812702540498658ab4717bc22c83d0ab431aec8a2555b81ba556aacfc2990055567633d8658ab3714542c641dd832e0772accc6970806565e3368658882b199c1ff84148a5b14b41d155958e6a457294ac75f2529564e14c829b21a15646336840322c6563e123958d81aa414aac5c3fd0829562685186acab0f4944148901cab0b1b6c3718750ab070fa41e855818eba1a8c3c286e10cb155fe0f3837f044955469aa80ef2aa14ece3d787c5015a002408d426780e64eca12fc2670c9a097aabec5850b0e2e0aabdc29706923feaabcc8a910ce1762abbc143236555d632e85d4aae7141c7cf55718dee509aab7c0a12adb07f404b48b183e622c2a68c0e929a14e36096938c908750bc08b41258a5204922a6d0fd108615329c7c103271d55a603f9568aad7186c7f9c6731fe555a605e809caacf083c32c5565a7320292ab1c3eb00f555860419500aabf448c8ec555d88d24db2aadc42b014955662d3816306d2163aa5cc0dd2971555e22e80d7016555560409536845f0fe4aa74225844a1914117535f803e006c00b802526bd554e151810caaa33ffc08d554f82a253d24b7d37f036a4e1c4b7554d8bbe1882aa5c5e5039114b62968548a6ff054c9bf55498bee0722aa3c3e908ae0f3aaa2cd2f030d550e0b89534aa830fb41e9549fa93e060aa9fc0d9014954f6084953ba0de060aa9cc6a32242515c13055378192104c04e5535810202723c6c7350b121e32a99c1ef00f5538e3ff87cca9a304b4a7194d0aa6301fc05e80acaa5f0fac1e7552d810a0344052552b83d240eaa94c96312be01eaa93c6a10f1554961fa85b50ad9548e0439030aa43005c00d807aaa3f066c1504015802a006403d42cd859a0af43795383a2724e0a9ead3d5021d54761cb83b2aa37221c43585eaaa33002404e5517822e1c1c83455158e621cbc1e95513808a0e4c02e5511857a06d2a87c1ef0c4154361649218a78b04d49e2550b85924112a84c08901161962a7cc51929f121162a788450609541e2ef83b2aa0b08fc05555038fae060aa80c449015953fe11d80aaa99b00c4a6654fd806204e41f294cc851319bc14454fb8af63f92a7cc147263d53de2678538a9eb00dc06c807a88ab115422f8658a9e70f6c1c983bd10470e8c40b88228f1b) (q (ReplayFast.packedGroup 6 0x22d2478c71509ee13ec1d6971691df0d7cb9045d986be06acb95856f8dee575a0d5cb052df20d0c6018afb18062c14b7c83430dee20141af871f052a1d6447888ef260a1c542b78a8703ee09dcb508b010b86198c5779729158a15e433d82270456068c0d580a121aa447c45b88b510ce22242ec84c7073e4404572564b89f613fc2af83b28adf0d7c5779729158a2fe458085c30cc615ba601cb0518065be41a18a6e8adf0a543ac96b7116222dc2b788b498071c7c1af86f72e525be41a08343100a1dd418b82870cde45cc60190ef2dba12bc0c59713151d300e18b96f906861bdc402835f0eea1c7cb6f8c03116a215464255c7832e56c2a11c6672c95321617a873e9807425cb5b9422960b2c148018c8506be1c7c14a95c7160d2c16801972b160a5c7c57e4b05ae56400c402835f0eea1c7c14a8317050e19bc8b996c32dbe5b44b9782f5212e22d445987f7216e0bb460188b1037e056458256c38cde0a1c1af8775052a0c5c34c81f72dba43bc88f822b031612bc45a952d2daa1fdcb618262ae5f19bc1439173200620141af87750e3e0c5cb6f96d105ea425c45a88b310aa42dcb978c0395165c44601572f8e3e22c40ac92231605571e0ac911f11663fb4ae3456f911215bcb91572daa9a5692b95d003175d5ca6333909c960b17f45825727850e19bc8b957258c96110ab91c7590d1e07cc43a5721a8be22cc7f6871f052a0564ae340138e3e0bb41778741037604cc009571f86be1c7c14a880382b2200cae3571dabba5c6c1cf853b09ed5c6e37c873cae330fc427f44bf897e5bc2ae3c3230c6618e4ae35717822a01eab8ac39f09fd5c4e18496d4ae231004ae7570f8612450ab86c5512e17160c2db53698cde0a1c11295a526d15c260fb8226a6d3089c9b49606ae0f2154b82c6fb2bc55c0e29f859a900b0cf4b7c880506b20d5459e48bba23622ec40490c3098e425c3188576add312bcb7457018a661cdc2f856ff899e154429885330daa1cdcb7ec5f109f95be638f96f8adf74a8408656f98dee22ba402c6fb10095bde2a89404900b0cf438f835f052a201442a95e2adeb0564b0b56f3879a14e2b16c1592c595bc63469096adc7581c3039142ada31a3cb7148af852a0d7cae18765115e5b42b77d6eb071d5bb60fb826297d70cfc5f556eb80e201bc18a56e98cda43bab73c209042e1962b72c1751ba15b8e3468c02adc30dbc1c556dd83ee4bf4337869921de089c8d596dcadbf0dbc1c356dd83d2450a124c38f04920e229c9c5c527262612b6dd08113095b6634c9606adaf12bc2de56d5871e0e24b69c28106dd5b0e17a96c28fdf1fbc13848b18d1e22c28dcc3b508950ea68dc90b3075200aaa01c1fb28055b46ae19264915f2284319900f115d5b3e0f987a4ad9b07cc33187a4ad9705645d256c9a11a4a32b63c6972b2159c639b9670ad8b03f4094488785960e3a3d2c801063518be2e187a4875f221c314862f075e1d8ab61c1b705d9575634095d487970f2c2fd56c18c7a5b0288bc6a3222d5b069d3844307de1302923c2f9248d5afe1848307051601ec25986bca03b170c80e928cad7b0f1c1ce56bb829e063ab5cc03d006e110a996d32d114d5ade1b1932ead6b09dcb5056b382b215cab58c71f21122154b2182e30e7d5aae45488a721022154b5556afa7c204a2b56d1f3211a471ab55d64105c6590a405c80b06455aa68ce8880ad4f097c0f181fead4b0fdc25d55d78d02575ab51d02d04c15a860fb8966a9235244191569f8cbe5a763b192f3914e228444490e325e55a6e0f181caad3306fcb2148878ea6221c44488b3114e4d72b4bc71921e15a5634090a8ad270a1c80f56918b9a186aa9fc0872a7d43be14090eea6d70d8434781f326d55a3e049815e854b175c152873ead1b195c132568b8f0e1e24350858cad130a1c1c556878c9a08aa9aed35d0ec50ea61e583a907395a163468776ad0719bc11545eb8d0e17aa8f4d1e90ecd5a061a18766aba70d04ae9567f8cba21d2b3ec0d3016559ee16e8262acf31cd4379567785821bcab3ac03b00720b6ab39c3cd0e6e1a74a275671879a513ab37c68f24c959b60df85eaacd71a0432f9264875f0ebc45044bf897e4742402c805116a4fe2ae9d5d3112d43a634c90e8813f01fc05e809eabdf1a64af756698a6614c426a83d0ab23564480f56678eba1a8c87456659e463a240bb8dfaacc70cb432c56618cda127476a565f893a5976201843ea67303a409693389ce7024c7394daf82fa36bab2dc3cb289d5896b1284428f471c7c3d1565988f211ba009c0130239595e01e803b0bc5595639a852eaca7017c015565183460b4a15bc107056d4c2e2e2930a8feb1fd4456564f827a5282b26c673087d592e1fe8874a467199c3489232ac93012c02685faac8f195c11447e783821f9c3e556458cfe1aaab21c67f0e3617a299cd3390235590638d873eac531714b145169804e00a48b4558b88fa562ab1fc8992c7b4204806401380261f2ab1dc5c50d1221d2b1cc6832c5d58de0438166ac6b1a94236563380ee01d4312563190221f32b17c47d0d5158b62bb8635111158ae0ac8bb0ac531c9c4445627823214e2a54c65d295257aaafdc29903f257eab12c6430cae08b297ec03b006e08920b4c02302d13b56201844082d3009c0b44e73a71e05a2389c71325f9) (ReplayFast.packedGroup 6 0x5e3e2838ec2af1b02943379508aac70134ab1578b8e3e1cac5cf56b98cae1914b5c5789add60e12b5ec403074e5af2bc3cb5306c62c82b94c2972e51525e0ed9496af0b055c80357838802220c6b39084af03051498f435786ae53ea88cc403093611c26f2c36b2231090634582408ef31a3c3bc48bb82ee37921a3c4c711760d1c19188b30c6718cc84b56179142438cb0b561f898e587a146c36b05195dfe14986ff0f495df6135825ea10b1c9c842567f8b8659fabbdc70d0ed95de645087689003200419050118d9a1b0436386cf20215dde2e685cb0c413fbebad88a08ef31de4bbb86c51fdd5dde84b86bf0ef15dd61af9436aee7197c3b2515f8e4a4fe2120c35d116206fc8af8240a23307dc88c577183de0c52bb7c71503ba07140f082d4aedb0a74102833aa10b1a2484255c98d2a5722bb5c66724a144663519118aed3021c0155293a52615d2b99d7330bf55d9e38e873c8fbb010c3ee576586861e92bb1d0a314f9589633d9624ae7f21d4b9f5761a4f6186a9fec71d07761a249fe51578e3a455abafc3ed07a14c0e3379302a10f198c9ac928c8fd71fac8434249838a0c1c124575d876a223aaefc8a9114e420442a889f05c6577a61ecc3d0026317abadcfdf21a55b26b6490d2aeb31a5c236526da1c649b2babc36314c55d565ad92d916295b8e34992fd2dc55d4e0098b54a7374e6c9f5534b8e325a5c9a5971aaea32dac96c8b22ae9f0564856574d8e462b9a5ffc16326f207ec1154bf397e60d7c5ff574b81b64de2880c66f050e0d54880502186864082ba4c66f2b4a1af2b13c7e10ff90bce17983b52c4d490e3439242ae8f055cb1057458d021df2ba1d29b16d15d0607184bcae7f22a4946573d8cc6506ab1ed63d109d54f609a953cae770f24a2757398e4a22bab9bc36b22b95cd63478776ae670fb40f48624ae63229c3b154138d3a504ab97c045008617aab94c34906695c8e3518786ae431c6c32f9416ae3f197cb21940d0ec5571609894ec910b571444257178ac25c4e3838750ae1f1a84236570988da5c1e1f583d2adf70a1cb41427384e6076c39f51ed8cce1b2435f91ed23b15be62aa858cade71c441d8843d289a408aa99c3f72a655bc61ff921aacb3166c1da96589147120432f859b11461d8ab6fc4010d1a486ab6ec7190eed5b56381921cada322847ef90f0ad8712942df56b78f2a1da2b5ad3a72d43138c2225681899e155429956718d861d8ab2fc1df033a090c0e247e5a69642a23eec1d10fb9003e3e487e5001d595e03f80aaac47049c091873127c158460a49048ac170a7c19d4139827203acb7d55878f7e043291ec75723b6131c91e5511898e41da8eec53f23b94a661009298a9ff0b7c985513f898e4742429d5fd227e4a3220ac3e307ca1052087d06f021d1e3e33688528997132c3c754918b965a42874c75f21d150c60bb9622a73f0814b055371818253fa414c3dd10514a0e2c19282a6bb0d54b5a535b8e465bc22f5c7210bd54026336965e86a70d4c804530787f24e7a982c66b260d4b360cd9510a4e71bf4a184be78df22f9a933c6ff2b0d459e13b9708a22b219cb085101871e1af4183970ea0870dac14083869813407c2c64853895e1af231bc84d10a6222488d863706412b0603b8ac0980712bc5f6c6952c0d2c160f2838e960742dc4414b0186ba2c7a338c6712cad2bfe143835515db4a7c0d989672b4a22340fe955b2c0d2b8e03784ba958301bc25e4a9b90b2166a542c3432d0229fe88a88b094fb1a0c24086a891f30d745f648f7a51a50344c248ef8eba1cd4379853920c6051c473d3e1024522c614a9166901b170c9ad971a900b16149fb480381d24dc23efc1f306351e4e39b96f28bb307e40e243af872a0eca1a3cfed216e52420ddc7bd271906ae34b847082bb1b348ec415b8d021aa2009c01320060d7c38f829514f2200c5d740f18cce198c5604013852a0d7c38f86f70bb20ebc26285c9068e5be41a1815b0b2e400c40285810cf620345fc87df050e4a1447787930d1e07ccb5b88b1116e22d445980f10fd620d484087f70f2a06ac946876311ce2bb4315815d2852132c571801305fa0bec39e89850a8a2bfc34996710e6e513c56983b50896120c3cd82750f1e06ec12047938f262a12477c67b250a4bf438a869903ee46ac113822b0362028c0508435084a1cf429d935f09fa00ac08a903b073920361a0834314c1176637b835f0e3e5ca42ec83472df20d0c37b88050e3e20341af8ac5213a447c33188b715824204b5a85fd14fe2614561480d97f25be41a186f706be1c7c84e866314e11f7e58087938cc642722ecd6f906820d0c5478a932df20d041a186f706be1c7c84e92730b92198c26285c7152d172644988910f2a3f7c9ae45c78e220ec493384f68a031a5c96643478dee0d7caeb41f58266410a0d5c04300820bca0adc35f035615bc2ec835f0356517c45b9003100a1c7c14a88ef11f223dc0fa815d02b62c1454d850116062fe4b5a8ac9151619841ff936b2e460d1c2e385c90f2514061af945f116a215445b88670e3e0a543ac85c30df22a2453e8c092bba5c6c44480cf05fa0bec1f184c70f4107d61af945f11663fb445b88672006201414a88b1063a0c8c545862d03ea2c1454d83472d6a203458187df0df22a2428085d6960b0d7ca2f8a87ae0e))) (q (ReplayFast.packedGroup 6 0x2b4c6b18ca300b235ca569c4eb0b9a17c437686e10a6a2a062d6858c8f7b16b4c064059817a00bc420803f0ca218fc1ef80592b7256bc66994af2ca608a202cc059039e0f7c2e585cd0c421cec670854a875b173422385f10b96173c68284491a0e343c1f7947f2f860ecc64a840f005e02f4ab487a90f7a21041d684eb1a120f7c9748ccf0a0e56e409981cf0a961cecbbb43ad8dda1b6465c84fb271a16a466785190b1906ee64c8d5f197e0eb46828a810b96173c1f383b30b9a43742f880a70c8e193c2398529199e06ec21a8d0a8377103c327863f192a1104ab484f10f5206ec65c4a819a0a17342f884571a1d0eb66af85cb0b9e2a041f7947f01c20eccbb483ac9503029c6af803d0c8e193c2e585cd07e62a0402685f121ba11cc2c192c30c425f5c8ca4a81814e191c32785cb08e22b4c3278647014e11c42e58d5f07e600f437085cd11b22a0431097d7234a357c1f988d929ea5f3c6734a81814e191c32881ed03c634c4692826304762a0265fcc991abe32fc6b785cb0b9e0fbc1d9840f26ea5f22bfcd31f01c21b8437684eb0a5e16b40c757c9af8632921d6c3ad031d5da637085cb0b9a1b6425785b50c3648943a856538b961734b2955af87be56bab29c6bb23a5339e8438ada997f357c6738cbf1af5339e64c83b5014e11e4327864708e2172c569946b15b61bf43318ce7067a4d643b24ce7a8d62b6c2e58ad30ca218fcbb4822c996f1bb42e585cf0db20ecc1f884fa9933357cc058c99196e342c65fc4e309e25f2265bcc9522fe13c46854c99b016357cbfc8d7b09e2357c0538d7b19ce32dc3278651012e00f437086ed0dde1b9c36c8cbf0b4e326408291bb2ca601840c74c99814e35ec64c933c997f33240b88ca29933193ca3f864719ce11c4271803d0dc21bb42e585cf301214bc29a91b50b4e03cc87083b32b6e607465f817302e2326265fcc9102ea32fac0ec6e10c8e6082673d47f007a191c32786ed0dde173402685f121ba46d423984f10a52041265bcc931abe35ec05385cb0b9e13c465b817d19ce60741d985790c9e357ca3f864708e2138c37086ed303e14bcadb982186ea1e1ac0fc58d19e96076039807729de33d21d6c03d0dda172c2e7807700ea01840378151075a0ecabfcd81d1abe35ec2d384352ff133862838ce0875b23c41d64d4781b200f437086470b9618fc2e683f32f92351c0a4818f20c24894b8b861a875b1bb436c83ad09f60524a908116b03b357cc0e8d7909c65f22c0ec4f11af1606e3a88d198c8e172c31f85cd0c36346435e57c38b96173c1f797c2b017602c6bf580f9ada11246b150878dfa421a98fc143263d092e02480fb0495602ec058d5f0dda1b64c07947f09f6342cc0cc5a9302f0384c0ac151031d603ec058d5f0dda172c2e786d91a22603c1f39485076650b40b1834b0ca21bbc31f833306f608aac07c0a70c8e193c23895770dc21bb42e585cf0db2603c1d998130a6a13ec2d3858cb027193c31f84e30b560544220981181b2063a6a3c0df0dc21b640f68d191a8e01840c783832e2d603e37686d900e601dc1f894ef09f55f2637685cb0b9e1b641f997c8b01b05248f0580b9abe13c46bd58098dc21bb4024804d0a6925ae174896aa4fb011c93e580786fe5f12c02c14d30070fd42b6580181e642aabfec63f2ff95ffe18c82e9153d5ff636c876caff710bcbfcd46b0b015fa602397e8aed3068cabc424b8ba2173c01b9768838f077c12581c681370204063809aafef0d54a4757f5849e48eabf9c1ef0e9e5ea2bf8c6ef0db2084c16b94c0afdf011c0258268afdb1aac8519772afd707a411357b58dc2172c2e686d92f695fa601c85d10b9e023407a802aac5758ac53d57e782d64cb2bf2c5cd0ba25f8e0f181c898e35f8c1a2833f18e15f8e5858341156d5f6637e86632ec93576185949d044d34b669697d91ab95f86323865106fa0dc4130547f8b96173ca3f55798cc61bf4abc928cafbf17342e89456a93748642bc949aafbb1bb48ac57db8ca218fc11348f991f2305a61ccc5718220d0461c57d9847234dabebc1ef0dc2172c2e686d9244a351cbe357d58c8e581a8bfd17f2fa705dc0b68cb6afa307bcbd44d1983da5dda64bcd1b192e104c68c57cf8c9e172c31f85cf297a11041d957cd8c8e18fc1be86bcaf97194431f8287044d5f26a1683b2af8f191c31f86bcaca717442e780672ca545fe8bf8cb8af8b1b8436c8750af8710ac1d957c18af20ecabdfc7270bd15ef60f4952b2f770fe417857b99a4235141578ccaaf6f172c2e6962780e601c430f53498602589c9a453c780124f1abdac75107f2474abd9c6e10b96173436c861b03c65ec63a897af87f2187abd6c3452ae15eae1fa84c0af530fdcbbb57a78b0a1e22bd2c0c5026a05dc0c1485187ea2142bd1c65f21795e867918fd90b323f52996d32d0ec95e7e33386f7281647caa1cc61728715c8637b9720af3b3f5c7e784491c8d5e6e350840308ed5e6603080652ba215b439a84cf0a712a6e23d8a9b23eb42dc3ca91d90d8647ca335c66b0e1a47d2883c697009a011c2019106af2f1a34b6e57958d361cccb245793868a5dca3fac34525ae1fd415c552b807654aabc8c027079d14e6024804d0a715836372960c97f709dc11445eb8cf62fea179c721037e434c1b188b7116a42043fb82f30bd5) (q (ReplayFast.packedGroup 6 0x154427e4d638d025bc23f2c719007200f427c8d3d0a7627c43f2873c93f700ec035806d1fe615e48c0862493db1be401c803d09f215ec4fa8a0324ee198c3b189f1217a22a426789ed210213f494185830daa27ecbae852e94775e5c84692d294271b248784a07807600f45038711253928364508fdf2d2d282e245940a940f4594035806d0c49257e33b8a5900763fcc5248a130cc642f451a49519fe6189249bc03b007a1c4433485e29247358c221465b8b86450200bc95f204a25448128e5f1246005c2678929126e14fc90a973712ae252c37b93f3114e2154bb34017807200f45038e5f0cb64094491893709fa1bd4388870d127e255c3318763114e215400b89290a7e1c74b8d401780d2005c2c49228940f196c8128e5f00d201b46a5856c924701a401c803d00da1b548da465b9cbe40940348039007600f4036921512ae248c267856d09f2196c5128a13146a44fc86188ab251a29247f985808cb748544ab8923099e1b8c01d865b140e282c8f889ed1fe64e4a32dd21512ae1bdc49184cf0076196c50d8a2b141a47c47f989f68cb748544ab8a3b1246131401e86f70dc600ec9c985e30cb619a43b1941b2ec628ca993c53f0e3a1d02491ca3b242a255c8128069007200f403684fd0a7615b439a8951124624dc37b88a3264d28ee90a89570daa1c449c94a0d943628ac5068a3b098e5cf29c9c923126e24fc331928d1152219453e9327ae6e252a85ac4c7216949f61a58d469cbf00e401e901b23f21b543718e5f0b4613f290ad02500d200e401e806d0e1a406c8dac6e30e6a15b427e505d8cce48527ffc6f109fd397e01c803d1ca71b5437184fe9b371bc427e4d738ae615d426383ff13e135bea3385729adb19ec1144d63880613026afcd9b1cbe05b47294d598dee50626a5c36b0f19351e13b92fc9a7b00e401e855109f134ce32f90cc8ce31c2c3384d2f8096011c32b864b04d10ebe1f383ae9a4f00bc01f94a284e308ec1384d1ba0ea4c040e24d11a21649ec1ea4cff825e527a660cd2f03051f6e26e84ed0de5071e394939280ab33040e387db00a933b600d811680ab330405d981500aa32a602c839f0dda1b6427b4055a8d6071c654805499af0d5408b4ca9885e16020e3c055038e32a2661c33302c532a602c839f0c9e18fc21d952d1ad6030c65541c7838e330405d8059073e1bb436c84fd194f0544652c5b1031d071e6608055194a18fc3278059073e02ec0e3801f014a10ec0a48579031d071e0a486ef0db2071c08b8ca7042a0e0416a4ca59982015465281c70706329ea5f8ca7018634ca652d4af1982015405d8651003e0dfc1c19030838f00dc2e885cf24f9015665281c7198632a4063805519fe02ec0848cd3a9ae0162654cd051951064e37086ed032614d2654cca91949330e0e380bb302a330602a8d10995303246b741c7994a071c06380550fb6341467f47db8b6635ea0e3cca5019201546838d6b0b4e35b20c9c3e9292504260a4818e80af0524a7740559986015468294b480ab330c06680bb0ca21bbc36c8037042a357c65482191a36011c04281c71a96349c02a810919da0ce402b8cd31a8e0b6c6608d5905660c645944109842a346ca3694cf1981015e0668d5f19ae330c65481c71a4e08646a580bb0ca21bbc676833902de015cbff8d5880af02146a34055819a357c66182151a3632a40e38d270326011c01b80852156039c10c805500ae02ec3ed87e10f7e042466b93d11ac60b9c6ac83771a7904266a580370496334ca5b8cc1056604226b1c05701760ba49e84d5f9a0a330a6a3c24f016134161fb965299cf0e4c1de47e78fce046a661c0cb1a6d01666af805909c635ea65fd1390f76341264ec0c5278a4c9c6734c9b81d6538264cc3dd21f9016602c8d5f0b96173c6bd947f07e60ecc278840f086a351c0f68c99193632fc6618177193932666af8d7b28fe0fcc2e58059030235d42e794bd1932358a6a3cd5f07e635eca3f85cb0b9a351cbe392249ac72bdc8438afc9a8f357c6bd947f07e6351a64dcc9b02ee33026a3c6e10db2606a698cfff29a5349606a97f49a0b4f1c04e4ce782da54d2670c1ef22053366678816b1989334e0249800997f172c2e697770c3e1cec3538496997704f40978cd8996f141c3d04ca9819a32a2079c0ef03e9016602c80f31a2132c60f7905c83770b3ca4740f39abe1b8432385cb0c7e173436c80f303760fcc68c8751244a0e0c35e4c998b96173c1f997c095a70d2c93c40f381e616d4c0b40f389c613ac65b86470c9e18fc2e68441075a16ac2a890dd08da03ca1d6c0d9302906ee6af947f1af503ce9b68cb080b3357c64c81bb075a357c02c83f301e613c427585cd088e17c4c07863f0c9e172c2e783b31a8e1102079c5cd088e17c4c0786ed0db203cc27d85a70dc2172c2e790e1076650b42c685910a6a60740a1818f01be2a0631f865104551fb60e9823b0fd903ce2e684470be2603c2e585cf07e2604c1d940599abe0164a3f97c301e5200e096880281e71bb436c84fb0ca218fcbf980f307025fdc11440f38dde1b6416b8cbc814f32ec46740599abe5f0c2e684470be2029c01e814900b2012407997f9236901666af84eb0b96173c1f783b3081e5f0c2e684470be21b84376853500b21ea4ab48a81194501666af84eb0b9a111c2f883ef2f86) (ReplayFast.packedGroup 6 0x29543bc803b007a19d494f85e313561bd4af389d291ab00b446a877891d31c5480048d5aeb6274a464c36313a522fe149936a90df00dc01d888d005a0d6433788bf10de296245fc02d006e00ec3f2888b13cd1f9638c833d0ef200b49b5829306aa26aa3bcc02d002e400c4c54489806e00ec0fd834b289510461b0877884df0d2c112402d84de00b44508fdf119225d4878426f805a22847ef88c92d2a434c4de802d11423f7c4648039007a5394b4b89d0805b00b4464865f00764fcc94687690dee1bfc19e826f08223fcc4d188e922fa2f7c4ef4411807a27e494f899684df00ec5008ff3149100b601e826f005a22a496991f3242a35cc94f8a48805b2324016848b0d02197ca04426f805a2324340826f2d2a005c01c803d29ca257a137c48b0cbe22dc45988650f2a1ab43b4826b067a4bf2016c02d11921a0401c803d04de2ee4a728a1b2de228aa137c02d002e260446486f727e622847ef90d3138509b62458fd4805b2324353803b00d601b4136918312a209b4016918311921a0450086f70fc909b61368e5f005a232432f86810af223544fa89f110921c8c87a8159068a275c51f899684db00b4383871104da15e42728a0113da27e2136c7070dea00b44648039006e00ec01e84f91a7a14ec1369773067a09bc50096b9289509be3888707269627ec4fc426d919222847ef969711921a048548a24805b2324016826d0dea4fca136c02d1192197c340826d2de24fcc37b86fd146a280c516426d9cbe00e401e91f30ed21bdc37f833d144a26744b99674805b23244508fdf005a1bd435f86ff1cbe426413783610822276c51f899c805b00b438889f6805b00b44508fdf04da397c13790d3137a1046b4a88c884df2324340801712f25bc44bf426d91423f7c454886510ce232432f86810eaa005c38a870712ca268c4d495dd28be1aac3548411046a59fa016c5971342260c453885511522194464865f0d02005c016897f146a22fc4cc87190a061aac354873d0e7e09b41378489130f04fc3d049839342261c38889a711423f7c4538855002e434c4c195eb1311269e46486812de242fc4c386db0daa22a484089bd0aa226dc94185830a5e0ed444789c8930f22847ef88c90d02397c4c3499991423f7c4648681133126864508fdf11921a0401c803d29ca261e4c38999a15228624c3c8a11fbe232434080172de2257e4bc90d3137923264648999179e1bdc38c8017130e1a3c4af909523e5266600b88c9130e1a3c4af8039007a539451196f1146525ce37891589193460401b803b11920cf444648c9933225cc34788c912be199c93287190e461c944de89d1007200f4a7249998dfa1bfc6a34973919225cc4af4975802e00e401e87190e462624a72897892e7005c4b286ff0cde199c01b803b11160a1c8cc896d04520a4c0f887a4919319bc4af8667002e00dc01d897306c225941a093f1050e228411490e3201e07c4464901912fd25ce00b8037007625cc445896c92e70d8c4d089ae92bf005c01b803b147a269c4af8973132e26641b08974933324dc4fc8663002e25cc01b803b2bca25d644589d692bf00dc01e900912be24dc4cc866312ea0d844d089d892eb005c4ba49a1806e00ec4454999802e00dc01d898306c226624afc95f0c4e198c6a38037002e00ec49b89830efa22cc7f68a411333222c4ef495f806e00f4804895f133242f44d0495f8dfe257c9488a4492bf1d8438c895e934f28f401c803b007a27fc4d38ff30cf6291c33189cd13c61c643918bcf29ca288a4e6c017130e0d8c4e649e38dfe005c4c3868f2bca49944f1833d03f653124afc66f10de257a51eca3d23030d548b2477983e61de28b2c0370076223251ec03900760d544e682d3061628f24bac975217a25fa4ecc9d9217a27724afc037007a2804804895e9ae71bdc37f89a89a8f24dc4d14a518cde21ba522c017006e00f4997909712e61a34804897494830d849884a3f807200ec38a8349200128f638a8039006e00ec51e801306aa400444689e2947b00dc01d8bcf06aa223251bc2910cb528be8788a1fa11a4fca503c5a90879271e45b89c190ca056a4d9c6810d55237637e920a802f281c0348067007200f4035806d11ba53944d98a370ce2287c517867713f20ffc3388a07002e486c3408687148e180c52249b3940e00f401c94e5002e00ec4e389bd1fe618344d989cd0d025bc44e04a37807a281c38388dd007628dc94e8a4a946f005c39288dd146e49f46a3835513be0cf44d188af8dfe22ba51bca0714071c1c4fbc03d00764a7248ed6b710f923768c088dd140e005c01c803d29ca460c2bc857b251a28dc5138a0307fe486c340868714aa180c52848dda302237400b803d140e00e4a7289bd251a274c33b89b313820ffc90d868122ca273246ec03d140e00e4a72801711ba286c9468a410cee27dc51583ff24361a043438a3f0c0628f246ed1b5116622e485b8797251a255c5038677007a00e4a728931123a23548ed88dc923b00f4503803929ca35cc3838037123a13f429d859d245305b40b58da4923b13148ec891ca36b005c88f91b4a42b1bf48f95181940e00f401c94e511423f7c00b9181137a4594b4a89cca30322848078fdf002e1c948da835f052a46049fc51b5a4fa24528c0c33d1a8d4506132907504bd397e01c803d099e))))) (q (q (q (ReplayFast.packedGroup 6 0x4ddc1154a4997e60d8c1b08c34948f02542064a458dda5c5402c4891ae0a1e8c4484a438cc61be494695df219929063ae9678947f4214857935a947b1bb437186e90db65aba51cd4c71fd128d600b83f52239046e098811a94670a1cb714a2d82b240824e1c0451385265e174899692ff05444bf4a2b818a32fa514c0ef19fd289e02295ae868f1c8c1a34a258de258323eec0330fb9288e37c93fc910b1c8c44249e38dfa278a4edc65513b525e60b58978927f11f449f4a1b8ebe4a6250cc143031d28560a194ee940b1bfcbc94a038dee5c7a4ccc0eb133128061ed8ce692030a5c48049ff8e6a5e9a26ac4d52d7927ee05e9656806f0dac01b49f98e2a4aaa4fbc71525290b5638a82d485b71c5416d42d78e2a0b5a4d5c4cf135527d638a938693e30a1c1a595f893db1c5493949e98e2a2f9a4f3c75324cd2796049816093c71d4c80e49df8c965b024eec75725e5276e322924a93b31c54b0149d78e6e504a4eac7532845274e37f95d28f471bec3d1485f8df2217a4e8c0352a252736330958a806f07dc88b400d802e0fe40f69136800f076ca2c40058826001c3d4809d000a003401b49c981ea44222eec7150bb9270e0668c98937b0d0c8f4431b8f2a3fb414993f10c5a0c6a4d6cfef23e526a600b83b109a6435485980a10885258e023804d135211bc2c78963008e01344d487f1135a247c49a977b12b647b484d910f0eee251c33e87372c9126b626789ab1352100c902804d008e11c434e87f108760e7c8838963128225344a38953135a5772430d69710c257724a8c4cf0aaa25423f8c63d0c8611c2138c1d30fe209c24dbc6d50db614d24d7c013123126ae02680490aaa1cc429a49a98b22013402389a7af3a24924d2d08d2d29268e80f849d0cda100c34b85cf0b9a0164aa0839f08e24024a21827b2991268600b901f03da127434b840322c611b4ac880d507da40ec36c86ed0dc25ddc2ae916d0a652676301902c8fdf032c11c89970fdd26660b994d4932f08e40e9800e85b31c5416c49938a324b2a4c8c1450246049c29593e0931f110c22083ef01ae13024c5c4c7097d026e0ba809a9313005c80a4983a35e02dc05984c10976023c34c95969303005ca99497fa1c215b24bcc0bf19350ef63da8825015a00341de4975826e0abc17f43a587260f6c1d24973aab652e427c496d823658c41b24969814a086ca844965899e1cc48ad495f8ebe0a5ca17495780e601c4311486d8bce21b422549518e0e13ea4a5c68310ca58ba49fc3fd0d06112a49bc23d04763d1a498ce271c4208e4719492989a6058248ac48b23b6438c42b9702921b09dc980825f20e65692483ce8102ee37aa480c715069e0b5247ec3e30745222e09981311f0921ee5de8b4b06be2d823b5c71505360b6a338c13302391226404911b218622b42bb862b0ed109be33c806d844a08ac035c199036901a600b90f2807b005c809403b802e012489a403985ca534a01bc03508260f8402e4017802e00e401b803b007a01b494f835505a6223418595f2805b161c1e74017805a005c890876b00d601b4034861e802f005c4808907121a0a44016836906b6222c8018957120e197c48a86ff06825b3a034c06b00da280c31140678cae10fa016c02d120e019c50a8069114e215445090e3200600b452e86ff007200f451c913f145253944ea95e314b501a6016876b14ae400c52e89070dfe5e4c47e4067805a005c43d898f00ce27a40f9900314ba241c1a082930ed6295c32f88fd12a24fc2033c02d0ed621ec52b900314ba197c48386ff002e263c342892900ce290c2448a0523e6122cac44067805a1dac43d8a57002e263c342890700d2019c035806d04de296c1a581fb298a275433a94a9149d09be338826e925309ac137c037007609ba479c65f112f0d74af2488b8ed6252a43dc76b129621ec483888b112e197c1ad95e50dfe1d4c1b4846b135e276c4ee82910e56131cb4e4897802e2402445c6a10f1a21ecaf889070dfe1d4c3b5894b121a24a4498978b0522131cb4f487ba006255a437c48107763f0a3b5c86f22ca0d2c3b58937127d1dae43d9165067a400c44b876b1116274a3b5c89711e621ec8b2802d13d207cc1499003005a29743318701067a1daa4a8c8a1201e293419048f3802e25a244bc87b0e02174c8b2833d200600b400b8037007601ac0368291112e263c4c5896d0cc619bc14382290c4207c4890835b0f49225e43d9165067a400c016889714ba27a433189a52bc9225e80189571117198c2e98037007601ac036866f050e08a431081f122420d6cbbf891490f7459419e9003002e00dc01d89ab12ca26444378d731116264c458911b1a8e22b48c5486fa0062942120c1f304811f9638e923c8ef306fc842463b8eae18ea338c039007a45642b086f12b0a0ddc987402d805a5b5443d87e513520d6433c94c503f62794338833f11e519c63bc802d2daa21ec1ac8679298a07ec4f283610ce229244378bcf0cba4bf413587e513521a3c44b93f5100d21ee035886f00da00b4338873b0c491f96387802d805a1de401c803d10f609ac97e833d06960d544f389ab0fca22fc52c872329ca289a46ac1711dad232643289b290f700b44378a551192280c525865d11aa21ec4d948c9805a2964016886f14aa1de44a88a4b11922a224a8c86f005a) (ReplayFast.packedGroup 6 0x460e36e86f109ed02b6327864708e1000602093b3015a00043c85181809a0fb4658517d886a4de22efc0e30d760fdc25e424d832e093402583f30bbe5b9c52d951ca2db2d4417c8bce868f05641a35165833e07228b1c16b1d150c761ff831ca2b705645b3514382b22d2289bd62b16d944d676182e91eb1449676182e51f1d4476ac284fc9ce31c9439087231885252673d8e651cb636947388e4d02da252288bc58f0b1a1a84af84e61a71e3982880ca6f2d962d82879cf0d1f1216647c150d5873e441402c9168a1a320248619710a19b034c06a838ca167100c34e847080a3160c02850af8096078c03d50ab9d1605ac79241c78522071a003c13b000d42a6273923e863b056419f95cd06393fe62458ff92e89398693581669b930f341e19224947f129c250807a917722ec6e48f0f02fa398245dc8bb02f228fa84ad3bb1fad412e245847b15ad2b4657d8abf08fa2b42823c5a71f5909a60e48268a0771cc4b4050378c8a18f4bf75023964e0d8c586502186be2c9280ac36106ba2d5a176c72505d935be0ac84c71add404e0f9963a815705640554015802a54840b34ff58d1a425c9ad90cb0e4a310a7f0c62b0ae93cd62b883ff16b139f612b91af0cb139a6257920c934718ac3618570934326844d196c69ccf1bfc1a09738917f0cfc45f48bb917639f26fbc18d03163d1a6f8c4b7096a262435d838c9b3b06fcbc14d958de613dc1cf805898a727749f945058e3a422442a930b0bce141439e4c4f8d1659b251fce6102f636723a0c2f90e3e1d02518c98923292886396915d22425ec250bc0772559283e0f481ef05b128263338ff523b509e605782792dd927f693688a093e75c6427d49ef8592206a47cc8f906be0d8c5ee49eb83d6079c11249bf85aa0a640e24997932e540a4dec0e929a926c606e820f2a1255924cfc02f018e43f24cac0d329cd152609983df0a0e15223f3c0c92a850c6e1a0831a8f5b54dc20987ac8ef7172c38286f2815749a4319400f8c661dec3be90c32639002e0e9800f0f6602ac004800b0fcd1dfe17281208d970e1c177c1e505a9046639287310aaa465426782f505de04643bf466b84020d9c1324323852a0564191431d82b20c72319c66b2daa1b2a18ec8b910120c7436886328cd71b2c45c9745264a19ac5e746cb91724c9436588ab0ef61df443c86bf0c4e1d8c62946cb91725d1445586cb132a1dec3be86bf0c4e1d8c3018c4e932b22e443c46cb917221e445c877d117222ac31386cb26361dea365c8b921963132319cd6f063e1b2c319497d82b226f24b8c3ff283a47ca4a7c3f7098517d62fa902c92930b9c5144943805e00cc01a80311cd2365421a8e66927f0da48c3443386d210cca23493d8cbe4cfcb4a4921835a26a427b49058e0e158447fc72d0ea123866d68df70a0e37c246dc3ef0979106680690af238d013e8018955129e40540278418892b0eec49f4419892a24f420c895c91830d6c98844198c261c144a1867f006a01649438419124240943a9856110c6249c48588ff125e241439383bb037e131c37f82912a3520de1b4834b0711106639692870eba106224ac93d0c1a252220cc5590b0a59a48b6962280a709ac85240518e0a156439887510c2618541898051009a25f452840518e6215648d3404f928640544a788db127a1c842cb804f00a2014c01a8419118227ac3068a0f0cbe43c445b886502b6125441b88410a9e15841d88fba918323043068a0e918343c47f08a088833253c4a19015127a158430690e7083223843098971144223042c19195131225f664d922a92e31a1c39090f1116e3f8484089ef0bce160c1da896491c300cc01a8a170b063cd42ef8fc0883310644df89f314625a5445b9081130a25f4470935d133d238645987952ed6238220cc4c708321c843a989b112e2265437f82912c5222d4878860d13f925c630689fd2d2a22dc840898526ba25c246dd015127a250c3438721129e236c1dd91c7116e42042f349bb8dfe482a4cdc363147d25de13591c291b7404c46d89bb204222dc840898526ba25da46dd0130c1a2884809899b204222cc3ca8a0511b540863909684a0274b5430689490cbe1a1c88788b7143e219437f86a908fa481c4ca44198cce0ffc2639013005e00d420c5015a00640544aa501d86260c4464d8d470b8140663a7838ea02b00cc01a9578a02749844154c07a0f244fa1a7c67503f60d3cb1081b317f2301a3fac6ff05261fd2800c02f006a199c20c4fef82620b9408d94e3208d2146173933890671c9c1dd86890802131c419844a802f005c4284f85802e5f5a7a3c0172871397e00b95629c67005cb794e27802e4402478c01711e1140600b85008753005c1d44e21802e596a1e5c017079535ce00b96be9a8f005c8114d3d802e450a67fc0172b25339e00b959e97fb005c5fe4cbf802e4cd265bc01723f9326e00b92269933005c81b4c35802e46ea5f9c017239d2f9e00b913697c3005c892428b802e0a2a52ec01721a1296e00b90b294b3005c86a4a57802e42aa52ac0172095294600b903a8057005c015407b802e01ea527c75f02c529360998cb694970dd41bd837914963fec4fc82d30dca0a6c7f1815103d2185c3378a4d002a057a526c01700be03640b48be0949703d45258160947f06fc51f4a4b86f60dd4043866f01ea)) (q (ReplayFast.packedGroup 6 0x1f62abccf370e5a1d740a68d7b2559559e06d94b300d155961fa84c2aac71a9c2e685cb2f5d55861f58fd49e6f15843968f370f060d5480d8359288e0dd42c08f612a6b299c330953394be29945318a79112e2982a90cf1d1d0e05ac779551baa263c226d1cda31e453d867448f2302d63be279bc5610e5a5a2a3bdc07b2a42187c00e82a10ef524de305807a926324dc4988f371ec1544e73a816b1dad276e64982670ada397c1f88fff066649e44ed54a3a946139426c84e325ba1bcaa51ca452945540e53b8a6f14d6356453c54d5a99211c4a6a87daa9cf100c9024ee78262393a033c64500cd37a6132945d00cd373e20380969b77373c6dd8de902da3b9aa71d0af04b203926ddc16f1b75535e0b1889c811f023c059525fa4c60ec492f545f94d211f453353b78c7e193c21d526b8c7e193c221517f89c64e9a8b7ca5b24d6519a79bc23f1e6d39663ae960e9caf1bdca124a578dde1bb452b4c438e3a1c7c38d8c429cab4f44a2f847d170d393e173800a9b5f1bbcb73492382ee0faa248c923087911fe23f8491170d368e8b78e5902da368a6d0c1530629364e52f8a6514c2274c53c4d5f94ca29841a08a78913b22746af8d931b5e393a6cfce5713a239526cbc16b02da367c6d08d991b2e076c4e84c37867e0d1461b4c9380f24eda648d17f192a5f4c648816b1925535667f94929e273c4c3ed54d38cea5822a67c75d0b9a1ccc81a8f138586524a764d0dd1ca536ee0bd8dba9b9f3c4c6e781751d912ace54a8afd06822aca49bc93712615326a4280aca98b299c2458a6ea97f47bc53354bd8dfe228a494c087125141c609d9070a96b00840da54a98c7e194411652ada55a545aa18c7110b9613ac82585e2a713194411352d18416086c32c504b829a41a49c487da9cff4fac0524a2394e629c45358a69144629da731c64325a1392e31e96869c33392c70c8e629c9739fc0bd81791b453866a188dce95a3392c70c43eb8d4e2b4482584811571087e1f583d4841b083410f54a389b610f2a4fc3f10765524e0a6920ea8ef4ef435196a29eef19ec2204f3d94ba11c2047c021011e51da751cea31eee0ba479e54838442559aa3fc6432c8d519e0158a59073941be99c906f27894ff632f940b0dfe5dca87dc3f921f5372e0f091649b1b36346e54e5d81764ff46c34e498a2a099c81e4e199c3239240988e5ca8bf4f445ba545987f21894ad3807523bd36360658d8c9b97363406780c71b9550e619786f292470fd449153f588de0fac9fa542382a6079c18a51df87d6477aa0ec40308e1291636c8a44a83752a45d954198aa62fca7ffc6dd1ffd504e5c88b5b06822cb2a04d16907a1295e0828a56a2d3173c8b453fd88ba13029fcc07112ae1894399869b0bf61c441cd53f58d421026239846f08120f4a712c0cb1c494fc635181fea6b74d6c7124e4b826a392a9adc0cf26b54d260f69348a7ab01fc83594830fa93c1602581df00f537fe06180cd1bfd1fae34287ea849307747828248a6a70fcc1d782f09e0b0a6416d4e95819a4d4a70cc137026a04b474a4d379a7234dc37947ab8f7e1eacaa14e15a0422fda6edc7870b1d0c0617383009b871ee43df87af0f5654c423e95689b1b363406280cd1bb536366e180c91e09361e6c38e15017a370a6c1cd8d1b0638629e8c48b09022dba6c1c0c90186360a70ccdcb017a38626c6c0c5019a02fc6c64eb59d263ae470495611d69392e09d812f1c954d5e02380d100f54d4e05f8e3c9c4b4d5c9a98e24821f04d408781829b0f031405f8d86a78f0fe42b646b190ca1abe35886270d5d4eee32f86f72fd94e4e7389096a70f0fcc1ca83af0bfe0f42491c92309854d668c686fd26b146f60ed813727aa0c12131c203237a098a9adc0c11c314d26311979500f54cfe2159506a67304d40c14997825e265a99bc0c1018e360a99ac0e9023d0e6e93183cf073613fa526c0411499380611c823d1c014c9606e84c2a63b03bc7f7531b826a05aca9d93c4a5fb15b428192f3912a4cdc9c6451d87d6147463bc1470ad9017601a805c987b30f463b46cb860e1b2a973c6530c821d6c2c084e318d91eb61f083930f594b7631f864f087d4ab616187daa2ab1124ab087b78f6e2802763c0c90f2245543d787a92a6211ec04e4dcd9b9a05d47634f5b8e2a0b143794f2b8d4a0dba793cf271eb6075c7954f2783b2076c79352ab9e7e074c7ae43a5a74a0e928a8c5a5085a285a6e3c1df038900e609682e500723716a7182fe913b357c0bd889c9b831cdc29a4dbfa5ba5b72176c2f9037e0bb26c9c17302ea364a6afcdc71abd002e11d800a9b4f37046c98da71b8a36fc09682e703aa0abc9a44009a2a2002400887aca5333f546fd84131f7d4a5671484491ecd4a460ec81db1e5100161f0800491ab23546ee527d80262c22939c30b2e2d49ae1d3802aa4d31bf484e5267837e280a930c79527e5444624086830802112c88893f2a49748fc9258a7b06be298a925d23f24960d6c3729722a497297c1ae8a62a47f0a5c532523d857e4112915c5872a4d489e52d909ea41b053c0708980a3fb07dc8f4c5cb0cea19628afd00f1fbe0a541af915ea39f1c54b3b51c3a5ce434a8ddc4cf0aa613f28dac0f5266105763ab848b07fe1ab443e90b702ba21ca00bc047002d466609880e9055a04328c5c3e501e5) (q (ReplayFast.packedGroup 6 0x324e6d7839b087a1a9c522808726f201c44ab93130e661c4472c480f86960e2a2edc67b20a2058a274c3af2a3a11c221ec80f1b5e0e6c3ae86a71926161c2d485a321624e9c21e952f073e0fc402c8d9f2b4e13a42ed90189927203c6d7839b0eba1a9c649945907f24ee4bbb86730e221a6c80cc7330126396241bc3f92b4d203e1cd8163101e16ac1b485872242168c29d883693b744841fc9145243d20deb328832901f36bc64986a728be163441b81531b420d241b4880f0b02276a41bcdaf12fe20da781c781287136be2b08dae9cbb02fc0628d8e9c930ec4b134e0b8de613649ad4df3865e58da6dac1771bb9002e7848e1d1b6a3a640058f029b6f0a740154daf87361cb48e2968a94471bfca1249239be605dc74343c99e4637ec7ea89231d110e6e353839b0792161c2d585a90b46288c0a68daf0f0215841fc8d191b3e497c21e906f0eba13b426e86f329263c4c15f838e9b6b3c3474c82e71e0536be1e4839b0ac21a9c8908d9f87f2188c0f4956a9447367c1cd83c90b0e16ac2d485a30a763d84511835b06d60da433b8c6914ee29e45368a6b14c6297c532865f0dee1c7426395e5052a29844068bf914e1368e89093f09447448429d95f907623d845114d9f8ac20f2261ac16b02f23baa466c67b04221962248c67f0d0a2c72206d80509d610f21e4c39b0b1a1a843ae96030f020f242068491029a601427584ed09ce477ca6a93b727be10f2248c3c9081a0e6c2c684030d421d74353849107ea39242b68147119a10bca3e8431148a3ffc6d784d3020923363ae96030f020f24206858d092211741fa856d028e233436c86ef0dda30d2466c3c9073616344bf960308061a8433b875d119a5b9c7f98373113a36d2466c3c909220fd42b68153028e0e6c2c6845d0d4e25fc649960308061a8433b875d1b3e0dac1c7820d2ba63fcc0e289491b6912461e48c930922368c4664db5aa0629c43318a789b471d74ab193de919b12441e4897f2c060e6c2c684030d421d74a64847123be054c1b594a3071e082cace4491873658342c643c9ac061e041cd858d08061a843ae86a70792139c466845708ba127c24884311b46044c6bd943109d615946d7806300965eea6d7d3ad2a1207e4a334da38eba139c2b38d7b2a2d124627384eb0ace1594383849124d61914339951720d21f6c6e7829928ce42bc03197ba919b139c27593ec8793159c1cd858d08061a843ae83c9093e063c4668355061636ba6cbcc910cb210b46d148cd8ace0e6c2c683c9093e063c22e84570aca580c20186a1088e19dc3ae902506d24b2c6cb9019204a36dc1888989290223346da89189b6f0e3c01e8919119e232c6dac8fb11e623426cbc567031e159439d86770d4e0dc41b9867b2ade42bc6da86590422367c6cb8da69b6b51ec52b4da794c229945318a7911e6297a6cbcc91041a3fccbdd81cf1b2d367e8ba8e5c9b2f2b442078da71b46109c6cb8d9f02ee36dc4e88db49b4f382c9b98da6a66f2524a8d917581964cda80cc89d085e565a6d7cffb05a636bc1c743c9873616341e4901892932524af39174a03340942b3856508061a84a51960d299611c40268f37203158362018f76a947100c350875d0cf63ddca65821129921962384cbfd0e11415e02393df010a295a7bbc67b1eee138c21f43c98ace1594b0187810736163420186a10eba1a9c0c792c306f60dd402f80d901a6528c23890570bfe0f24b06956f19cd58369c58224a69305c40b98deaa0af415c9a456038d4e4484b45872d277157e6b098e530f0d57ce33d822aabcf25240b595e382ee36f2aefd6a113bd04ee097813b1d4d574e33d95cd83f208a29adc63d2e493896712935aa2ff192c31e80e101b245faac9cf6b1e9e3e0c75c95931c7900e61578038ab3f03040055593818204c4005553585d20b9c7bd53b59d623a7c1718ea6a693589c1d88c6ca2ff45fc63651e986160b52837c0db26910e6e1cd85a309ca48742c04fe5adaa16026ddcf1d20de3bca1cdc39b1fca4ed4ac98dbb0b560e6cacb4dbba76a0e6c7f2959307364ed44bf82670d4e1d746dd80a503fa022c2c686a123d251629dac39b1fca15842b285672b3e1a9cae69535276a09b2a9ad02507360e3c1c5830b06d254d2ae6c18f01c209b2acfc5670aca0e6cacf8dbb2ace4062acfc5670ac20e6c0c780d91f563be40ba8dfa849f093c87f55979e463eac0b78ef8a99f545c15f87da9e6f036c034426d94ce09b4537439bab2e157c1cd84dd09da567c3538f37299e4512acfc39b0d4e3cdca2f875d2b2e16ac1fc921f1a3213b4acf55af89da3c4aacfc7811e25565e79b839b029a4f1a206c06500c215b21cdc3590736168c2c0439ba7f63cdc1cd82190702565a1cdcf37081a1c34927959f0d4e161c2af839b2b4d567e2068f37249e1a9ca2c440d8d4e3cdc20686d50dc61e044f99579a43e16ac9d1545f87ea16a49fcca170ad941be8378e86881b3cdcabc85870b56157c80d945f0f06565c522875d0d4e088c10886592a1202942068071005207149fc55979b46564e53b8a6d14ce29ac8f88a78a8bf1a9c90fd121243e0e32419ca6928be29b4535883314e555e679b82672af21e0c4bf901b06d20d54522875d2a6a368cac8c0a504465422abcc6a722424ee279bcf3709ce55e29eac12f1bf64f54722558b83b6) (ReplayFast.packedGroup 6 0x1b7c4664a498dd61bbc7894a219d863a2c7c78e471f6a3dd47ac812d05ca567a503c6a52d1a56ca4f9c71127d1279652489e518de0d7462a49e5949230324edc63d0c8a09824bfc135021525a60b58cf292632b2c3408ac915962b1c32f957091b7033405f8e3a88774edc78986410ca610ea381cd5102de33ca356c1dd039a0a6416a457f8062464a2b5d0a10d59136e010819d206110ae06b923a873b3c8c6fd816d1df100b601684e713b50b0604380f502cd09161fc96090c35035621588da816f0c2c1c7402d858215fc26d802d24f602dc21780d50872109412294cb27ea0e7226dc0b70afe0b0421c80d5005a109412292a306e60ddc1b484390e06036c10a82d309b6159c2b280688ad30fe48a242c18afe0b0406a80b7126215ac2b49566926300b48ff863d016e15fc06a82190e0616022bfc0b701aa036c016927b1262442c2bf80b701aa036c3ae802d1262442c37086a112d124c64bf802d24f61a9c6cf8930848b47dc1229580926300b406a897f126249ec3538d8713e5276e0168fdc8aff15fc2158e528aff3b248f2439d805a49ec10f853b0afe276a06ac39d01aa0b06353802d24f6138c87d861b09ca4a7206ac02d24f6281c1fa80d51d92344206aca0707ea00b405b839d12620b0493d91f92996035435089e481ab1a9c503802d016e0e7449882c107ea035425e4a07873a24c4016927b0d4e27ce2de93b893cb5e6c81980a48e071c0c7f4439d805a44f405b872d23fe191c951875d0d4e25fc1ce89e509ca13649c78df30de50e76217839c93cb1584016913d016e4db44988e2524f6087c951836913ca36ec534848114dd2796bce8b8516b6056477d497f805a49ec89e821f016e4db495189310d4e0da40b1897f07ea03742b084c089b7136c48c497f9ec25e745344931926200b41bd927b254602dc3538d9f29660032498c6a713ca00b493d8d9f005a49ec8fc89e5016e532c06c81510a761a9c052897f011216c49fd83f921f6186c8578675044e0dd449849e5805a02dc95183790e5a03640a89717031d277e0f39030906706b42f1477398d60cfc61443c99442564a160c26701ba16f205bc0b7005a1a9c16080d5a4f6367a05bd2cb005a47e4160927b0eba1a9c05b910b2a4e1a8436a86e50dc20da41e4883306ee0dcc16b89e51a4a0354ac680b1113a190c011970708da277c3b949e5805a02dc88586e52a4e20cc1b9837705ae49ec16091f907920da436a86a727ea277c70c87738ee6369a419c02d058247e405b952722161b84350875d0d4e20cc4ef8a07094e279467380b100461b8c36a86752c952796016927b058202dc41986a10d4e442c4ef8e5321ba11dcad5864321f608a2419c02d24f60b0405b910b0dc21a849fa91f924f61d7435389570c3619d482943c98d4254949fa80d30162008c2059708816f0b0405b83c910661a9c6c3802d1a3249ec10f853b0af649ec4edd79d13c920ce353802d24f64ee21e4c8330d4e02dc6c3802d0b7a0f22419c0b702a2037c652802d016e0dec3c486e324f61b5416086a713e6451205bc02d24f647e4160853b0d4e364c1fc862312ae4c1c4ed81e3016e0da40b193371065364e016927b05821a9c87d8d9306ea08926c9c78b0c7a454a498c93116422c8cb908b1c9b0f0fd4ba04d19849e47dc87f4ce79cfa414a503c3f527f127965c88b8f2e422e2a483c9071e29277e1fa85af27f1263e8bb92292bc6396a480c02707651dee32f86611591136e488895b120623cc484440da2ea361a1d3c17b02f236921cec5af09710e6e9ea8ec0864b04d40978e4c838f1bfc0e342c59df23a240b88dfa858300b48ff927b227a087c396875d0d4e1c1c2b38561058a0e6c160829702c61034378864b0c9a18f41d384e3087e0e74bd5801706490e9e325864d0c7a110c4ef898f074e0c9602f8dcf19cd0b0601687070ace1584162875d0e5a47fc1cd86f10582501c353913d081a1594325864d0c7a49ec19284e30ef6510c115440d80e21032192c64b0c7a110c72489de85831d74396802d23fe1c1c162839b0aca158489e927b0d4e0c941608ff30c3e589c206d3a12bbd0c96016872d254647fc162875d0e0e0e6c323840d064a1d74730440d805a4a8c3ae872d23fe1c1c162839b064a19dc2b085670c8e192c326863d227a0d6c90086a706ea0dcc1b88f7727c608a4bd59073017625246c9439b8c8e136c70542c5858a15847f242c5805a158489e86a7097239547e9402d873600b407a9331120200b427382c509d6281c20649018d4e24044f285cb290a20da4f2c6a712022794399878107f24514abc4cc3a6ee330a4f2c39b005a13744f28d1593ee058a480c39b005a03d40a6875d0e5a0b140438707022e3454a67904b1202059a510ceb91e9e0b9c7c149e5805a51241cd42c5805a0534353874f14421e0c4f282c50c7e1944bdb97b52f665ef411442c5805a1a9c51089e50aca1374276872d029a1d7437982c51a3208948e9979517e534660a692ac858b0b140f4938a93cb1e0c1cd802d01ea1d742e5867513c928863a7856509da1cb43ae91210f0e18f432694311442324e8e9948c887b52bca54402d873610f40438daf07f200b42d194b90b1a099c9bc81631a321a84863402d8d4e0e6c6d7843d148a324c6cf873326620fe43ae8027271e1c44a2c802d106d)))) (q (q (ReplayFast.packedGroup 6 0x20dcae645698d325a9a2aed58f08e1156e023804d08dd14762ae855b17e5145e34b941c89db2d9c1b08b1e88ff1da44d187668877426c887430d861a01ea20ed0b921761d9a1e3cb7b08f62e32136c7e71cf5061e0c38f2480170d6400542518b020e72122ce451d823be469d8f2282770f1c015410f84a243fa05ac2e51cf5002e122800b06fa0e041b980b50aa6155c08782190276011c8668cb7247616047ea839d298904ee22385030b023c8c7c68fb31bf63914a98826d0f663f943e4877f1d81043e00585570aa6043c0238bf2821f002c05a8555048a1a9c0878515216615a2087c6a725ea15a205ac00b06e60e041be82450276086408790cd008e154c2ab8cb7016a02342c08d9e821f002c09d8219070209146c18e551e3a3f5429d84e71d0e248c08782a31b5d04ee2a9800b0276011c87f8557196d103627384ed09d610ea1e4cdad22ed061e74581771bf904ee2a9800b06e6091409d8517030e1e1c10c96b4830f164409dc00b06e60e041be8245079250542818f251fae3ed47618e471f1e236c09d877f0f8a1f4c0c38481170a2e445c98d3b080f197c87b43c98016051c0248bf28767197cac48be2848b155c353800b07ea51840718f05219215542b4419b8d0219fc5e6409f9cb20d8c588400b8d4e027c00584e30db218fc2e685550489002e04f84cf0aaa002c353837f06ea6054961895726261cdc1ac858109ca605476486f32242034c02f83ad258605448f084e709c645fc03386731fe637a432c904f239e066c0e28be12b6e547c07e8a20864b468411c823d1c450aee7418ded02e23bb20cfc8d51ce9002e35383b3013e32d404f84e309ca1a9c2aa84070e6e0aec3538555013e1394271840707f2067c9d8838d0a22002c163c3cd2165002e3538555013e13942718407033e0e3428883f92762155c47384e700164c4c10e8ff2801714947128ad10a06073c0f481e312860f24005847f0fb21e4419285151b59067e04f84e30d4e067c98387370575067e1ac819f0b02027a0cfc19f013e138c27285550d4e101c1638f1b08065932203c61b0ce60912163c09f033e103c1c6851d0aae0fe42aa84e70d4e1cdc16381e3215e538c2fb931301ca02e4a7b8ff3080e361a163cad11b1a140c4a485da833f14743538555013e32d47a784e30aae133c27283f909ce19cc7f9841d058e0914a2687371fde0aec39b840d071a361c6c08f83033e1bca28ec51f013e13942aa851d0a32133c6c08a24864b0c943d787c51d6a047444a80ef1cb50b1e27284e31e9e10b4a26801685774e549bf82c705764efc32093169b5b458c77d4da581ae55926cbc39307b60efa41bd1cf2a3d1f9e0bb8de28edb36d473a419f929240640cf90751b2d176e6c6876d0bb6060c3e987d50f8a44e43f38e4d106e36923f3c8951d261f9c6d6502194ba58d23b6cd8d1d723c743b68ef2a033094c2ec4fefa192127c8574fe9880646b22edce651ba23b2c2ed8e989b0f16443c1875d041928969f08a250de5239e28c851f1b02239a65ac3590b012926a988e28928b22541de87ca92631f54bd248378fa61f543e291392a3204723b6c12f01de330408e45db912a44bcaa143eb81de52621cdc9612e5e251204fcd7b0d4e15541cd84cf013e6054961895726261cdc3888da6813f1a9c2aa839b302a255c39b8fe90d4e15541cd981525864c4c06985db302e133c1d689f3013e147423783ea8bb7145c28c839b02a20eb48f0981501a63fa404fc503013d0e6e1cd8fdc8a23532c9b6825921910e6e1cd84ff8696058a1cdc6a707f20e6c28885170aaa3fa47b084fe8a23146428193af264a1db4223840308b6176c4668cf91a26338c69d8cb487370e6c7ee43b3899e4aa41d9838d0e6e4c1a1cdc6a70a22145c1cd83b3a552369c1c6871127290e6e2aa839b0a2e0ecc288833d073a13fc27584ed0876292494c8a41126113fe28a85110d4e09b44f984ff106e16421d9c6770e1a361c1d9439b9fba1a9c2aa8f4f0a22146428b839b1fd335f4ad7439b93e60e6a7f2d2e92cc93e0e74592fd1d851db622e8ca489ff539c78d43cb81f64cc21d9d24f0d4e154c267870d0eda13fc31e83b30046009c01493130c36078c1e54f1ba6263c6c30d439b87ea1a9c99295652cca035c1cd4f4f8c364c4c9d08f1b83c6432204fc09f058a09b204fc40f1e3637ec04f8e449e373a2444a8ec09e2729dc53d8a650026298a002c0c90009292636e8a488d5b4b143564ec98b624b9a730c66326b139661ae90208eff04bc3bf4a7d8cbe29f24bac1d912e928ae0bb8a2a9ca704b49ed4473a99211ca724c12d266938860a498109c331984b1c4271808609c2705c6ff2fcd2fee0fb8bfa827300c409c480d8df220326b9c66d1ae527b638d89ec90db1a244364df38dfe4cb26eac67f2f3d373e39b8e2087971cdc1e54dbb86520e324b4ccc712d234326d7ca6914f229bca5e8a60993f05b464f4da798de058a6cfc39d2ac1364e78d94f31e310e6e206839a9b0f1d6cbfe8f129a331924329847687d73f5416283ea9a230384260439b87363c8a679cf631d420b947ae4ca581ae5eaa239c64f0c8e11ca637c75f25f131ae33d947f0885027e3e39139013d002e7848e1d0182002a62ac23b1ba930a67448f8d1ee63b047d98ef91e6603ac1578fee8f5703243d54c0d8dc2) (q (ReplayFast.packedGroup 6 0x386a788d30120e6097a6f3cf111bce3b9298cc077022d0a8615086f2a5f707748399090926f182449b4c8f991e4de297cd3651a054bd603180610629379e0b68de6a5cf065c26d4fa5a8d63e928c5c59923154b760fc93d89e1f133cb7e96549c2f385c787823f1dfd4b3e78581771bc14ade40d84e70a651e861f287a0a55f0fb4a0452ad87d21302950d4e50be22592138c0c104e135be14a8d6e9f4b07ec33c8e4b1cc61962756cfa50a0e3ab293ec4f1087d49ae10593d8886f49ac21c843709f1497e92f8eeaa4d750b4a84926aa4e70524907406d8cf601b2935ca5903f249ac32c4199845608940cc8a592b6213f2935ccd3084a586427c525fa6923a02702c69903ee09ec70250a3a7e6428c53e524fac7e455a581d1571ab2224c3158b02a3bb1bdc8ee4dbf880236fa925c15728c90ad614882f9056a068c4f84cc983f60d2c8fe93432a7e5bea1ebc21f07ad18de19f863697bb131c4ee47418df61d02456c8ad116127f666484c713f918de263829302b218da3f2c6f90fc92a2e545834506862f72664ccc921e949161a589f1247757d40da5235a246521a31bc637290d381633d8e0504550f4e01483d28eb31c8c3ac5229ac2e5daa610c6f70dfe30821ebd12707ad44ae0e8912aa43f1bdc9f9444f8776113a8fec34b2d114796257866d088137ce14886671be5248638385610af23fcc1d88920984b4cac96b8c2498631bdc6184c8f850a5e22618cc310dfe323a622c34508391b1e19f86c68eb31c643928c448d8f1c743ac46c18d821b1a8efcf151bd605b477550f78e2a43da8e9cdfb1f5605f474451cf8dc613f28bbc6f70e7943de1868750a10b0d545f980b6863f07cc1ae831ea023448cb7a46cf8dee1c74149917725ad0c7e1a184c702b2122418f444fa10a08fc22746c78d9a1b1c36790f68b8f3fcc2e381ad135118ee0f983610d1e4044333863aa11b5e5c846932aa38b181c03d504b8686412a8d6d00f259d261e32f86f70e365dcc9dd88a9114e420443288552c86179c35496410e7a074c1db8485130d41d6b1e9074a343430c455932aa33f11f46ea5193868610728bac72522e945fe3979272875722cc3ca83aaa2ef228487188a70ea6131cb165175852a0d0c1af915fa2be570cbbc4759898e05643ac913e935319ec4d442a590aa1bec32e82a50cb5209e4139644a2c742dc89f4fe182b23f84400512fa25e280a282d64105be14128a9d40d24a144bea7f964090031d9445090e302b215d42b986390da22002894c8270d51446e33d9483087d442e3728750a1ef18dc2bb49e78e56279a85dc4c7217317144f350b38dfe4172857c4d1255d42ae2638890a14319844a55095877621b2389d29f09e21c4a3acc2930df618de3ac8636a0eb0564b0f506f898e5bd2749c6e11d25287e37b8a1f2d2d41b637e92faa0a3491445a504ba02248ca819c6f7246a4caa678d01f0b151d268d1866f1fde1d2266cccd91a15327e6858c9f19e14066a5b8d02a00b3a0478a816b1dd5343e8cf8f089993189c3b448ada23622b45f14ca39a1e33240bb8ca29fdf441ca594fe5a1563bea619cc331f553e0e2738faa9ed3159c2b28cb69e9f0a549104ee781823b9a442c36311093d3638c900494bb2974a334e778dfa50a26efcddf1cee05c476c48cd919a56426eccfb31d823e347b9931d1df120de41b8dd899af007c66b4f1b817a55423f6c07f0fd93c1601892a113313b360ea81db1e753b2672e80bd1c3927d60cc89f49d6f2ebc5af834116613ad602c839f25b9025e10380969d271b6437786ed1b2939be03b806f09810f1e9e883c69c9f47f40fb94729c774254792409b818e076c04d4e158c22183c03d40838102020c6c747a7a35e1ae435a958e81371e9c04d406b8c1a01aa707c3f3215d383611c81d328e938166c093d8929f0a04ad640e381c61aec4a747458e961d143794e0185ca046a6f6c1fb2df50e163af836704ee49e41c282251cc6392c8fe92cc9827541c4f84ab390ee0e3a3b9cab30ee62acc1a18345182520ce33a88329bd30d0c2084db58d2e581a6d7d2b726f100069d980010f221ecc00193509b5b163c7ee4d9fa4960b5a6c6cfd91d82141c7e64a29819a28a2446c6e309ed01ae143866f111a08ac4f5806a9b0b41b4a614c7180ee0c5261ccfab186f3c8c0bd8dfa98673c8c0bc8e88982f297cbab8a7a95431c8c3928aa0982b36145e94ab5987230dc55a836117b5303e6388c17068630ca55acc37181d2a6660a8a99160e0d0455a4d8b938e5d126c3c0dd26f136165a8835f16cd13b62768bd283cb079403d4d839c2a2c4265ac20106ce44a262acfe30dca3fea626cc711539302e35d838e97eb2fd45b54c018dee4c625f5cb65189a22046054a8b95162fac600498393062f52187c6672ae10c36187830c95c712cc256807a95a301dc5714a2583f200aa510c49d2b325984326820b2c09268e321864b0d79260eba98b6a8abb1a5c24e855d203d248e4918bce92931bdc8f549439c763da47c08f4d1c9e3ada491cab524fa2a92127c24f23ce1af2473cb51163e2d9c59c8bd106ba274a46dc0a122dd23569cc86bc912b004c5a54837906e225411c823d1b09225662a8d8a906f1f640b887e78fce08e411e8e0c8fcf383c11d8ecc8fb33804737823b1c091dfe06b89828bb71a54b0242a18542) (ReplayFast.packedGroup 6 0x110625985da833301c4039867b071e392c731822b01c231b414481fd0882138c0cc406d8326094401c806d058e4b0c870837522421b5c31144f5a6de1632206c6d5239d0b1e01c819302c6263a036c67b071e08ac9619815031e07f40fc806d00c20a8652c931c8327094401c819300e201bc64c8117086e009426980f70b1a290427984f50e2231aa0c9c2510eba00e424c816302120e3c1c6878103260e74a4882a083271d740b185db203e16341ce881b09ce064c1504251807212640b18251058e160416242c784a2163c2c8803902c65a4c206849f131e034c163895689330d6476592c3071d10362c8969304a200e40b1898f143260540b1898f21c24b0c2c8858f099e4e8431142518b1e164401c8163103610341ac825100e201bc08b8025086e16041ce837501a6346c74d44378cf6127c76a84f12cb9094601c85910b1e10341ac816302120944084858f099e206c2c881630cf65a4c1ce84e7274213c4279965d0932534c30d440d871e392c1128e63258605240c791e1022e034c23880250a4e06d49d386750caa08aa068c159175900e680180d102c6103421b837f0c4a103421b821d00720dc436b8ff30072448430d4437881a0874068803902c610dc06c83751432063c95b91210dae3fcca344437881a034401c875d02c60e343c184370c4b16047b044378422088c0b18f61085e4f6435e9490881b103421b843981b25aea21bc40d0072058c1c595970f061604b7580a1086e1944a4e9030886f565c21c842f0d7a10943ae94831fe631c2206c0d102c63b6c1c78039070e1e0c0688163259e03640c7806102c628640508a57302a4384961875d086a10bc212843722365d24388862481a3034490e84f327f5034601c80d1081a0dc490c801f26e6448410e8ff30c361b5eaca8c08881b03441118e210072058c1c687830f0210342c08fb70b0238843ae81631af63be4b0a910101ba5e82206ce2110360844111821d0eba10342888e210eba35ecad7961927323c8c7b98cc71f1a3f6449c8fd48a234f647f99690881b02841c6836b29961d742ed88d529725f9469a8d2b19b632ac7738d3e81a3388401c875d02c60e3c1c592190f02007c26996eb014a19ec9c495968073400c06880d9031e018450c98152d76388487092c30b1e16440b1840d06ea0874108803929224adc61481a1814210d426784d5231e4e846ef86d70dba068490481ca8073407c34b85812eee3c9c01c978c881b034406c818f00c22864c0a96bb1c42163c2c88163070e4b3c2c0843519a6028426a918f1e56377c36b92dc81a303442c8816306b208741118211081a14447b08581081e10d42c785030b22111ca48896908d24f7c6c98ccd02d633e24b4cf610b0210bc7f985910b1e0b1c30d4511a03e3fbc9d685810042007c4b48cd90a01103606883590b1e164440d84cf0a22277ca9695bb08ba11a42328c0d081a14d24efc21d048b058c2818447048a160421782c72ad51446267881b04461a5c9d686bd003e022c22b811700ea155cbd485350dbe3c2a068d00307160e3c2c7859102c60344acb8581085e133cb4982570a220b1a12bd307263a186a068c38b071e48640a5801f14aa0344a65825713be0c5252ac38f2432007c0a5858f071616440b195970b021094a5c80a31e5611c41e18a552dda0dba9c4c4e7029648449c453ada346407c05246cf8d9e2f3a0ccc5810cf601b438883b129a65e540cc53a7997a0b4411246cf973a1b3c5e8493987ca166449c80068543160427984e10cf641a41504ddf94b200aca1686dd02091b3e59c8b670d9e2eaa6a0cd411bbd4e861e68dc0a72b2d640098b42a7172f3c5a88bd300262d9a635c1b518d53bfe00f92191dfd4e2690c84f3004a03dc379946f27114dceb7580a4a6b740ec4b283ed00754d66abf83149cbf133ca7b8e5f0a6519e6a3586792b4a54223f7c2e90fdd4d46a72938712c94cde8228dd09db716049674ecba02e09ba638c1ef18e2189273ccde11db605c473c4e7b85d23cfa6decdbd2dca3b2a6dec16f02f636f2136ce7b04da08647bc4f41ac22474a136c26d1e1939ee78681791cf53a8ead48dd09a3f347c7518ea905ce3d0261acc3502e63b2a6e8c907074f0e9c6e8817d1cc94cd674581791f594cb610c898e9cb705bc72d531d87621c4427e53019cde045a831c6dd099e5bf483152cf9d123be40b98faaa56f16046144f01a8ba3c02957cccd19f205ac6894fb79af63eda92bc3251ec63cec11f8e28a2c31544b6196fe9e633cc40e246458c8a45827dbcd7d2b5e3d82798c60703993a6e7608f571f1a3dcc7738e449ca30f7c1f18fb69b63149c29092ae9b331d6ca35882381b6208a6adc4cf256d35066a0817502fa39426a0cd9902e636c268fcea305ca0b8c74d4cdd8e0e50b2663c03500663cc2411d26b2c29108e2fb81cc872f108c1cb4039998e350466e8d5b0072347a1dfc39307b6208c1df4fc583c2346a625c81b20752ad638c8725189527969678e7891f3279447c8ab49dff334c27e86d72a1123e617c88f89cdb052cbb844dba4ae077426d4dd39ba639b40bb8efe9e231d7cb3145c98b9245da785c2110446196209dc55b027611ba36dc6d50db614ca783ca5b27d53c060fb8f110451312e3908c4a8a370f941ee8fc48a27146c2894e1b9d2e3c1c7858f011dce))) (q (ReplayFast.packedGroup 6 0x168c3a88cd3295e3264bed80db1fc6526a64cc2c92f9a5edca4d4c6b8c8e194431f86bd2f6e40c261ad019296e33940b98cb88e071c0c0b18c9f0b4626c64748c910dc21b643a881ef05920df464c48e9a6ca4be464a817519c91dae37385611d251c0e37086ed0dde1b9c36c85a70b563652261c6bd2f6d0b06032805f09850886523948283270a1c0c985db0e05064e381875d0d2a064c69f82211a1a565a110c0391a7e1a541108c6b17d9088634a875d058258dc3b582152c0a08844d8470391d2064c61a82871a7e1c0c3ad8581085e192432086bc986b0a1c0c98f170cda34fc6e9842f007233c46c484350d7a1a4c15e82cb2e910af638a8c35231e0af49e14cf199e23c5e6e98d3f00721c543b785809c2f036c935978c9c072e3c13ec27d1689343606e842f2f191c0e3818d0c9ba734fcacb88e98326058c8da88e89b1334fc1c748e99a7e00e4474875f052e1c542c78c3512be553245dcdd31176385c11f8e0302ee362276dc16326ee419a0c9c2871a7e066469f838b032634fc61c41938326058a766d0e125865dda75ac06500c65dda72dc6470c7e0e34be886bc9cab1a543b84e13a52253b26f3d455131d377e3e586709b9b57849d284749b7b268c0d5446588ca1a5c22e958f0d79148e295852313ed0f1e1ff929283430f1c0d04db98dee428a6ccd3b505ca39ea6c9c2e51d8109f65ad8013172509a613e82689acb2f3c29f8b9c96032d445808b669a83094c1b7494f8a32253a69fc355007134d652c84fa9a37160433d927c986b417c8c74039807230d4a48948f2f9500e601c8257268201b266dc369200d01b661a82570072336c0368d1b1a6a38843af81fb06721b74372829f09e2331c90c838f042a4a74b194d359c4207ec1438339053e48641c74d1b986a095c01c806d1a36277c06c981503f60ce436e86f1285934ae76692aa9a37160466dc257186a01b49678e212b2d3366b75838c98d71d7c6c381fb2731095e01c806d04ae0d2c06c81fb30220544a9f92c32c22021c99895e9053e040ca168711261e06d41bd903084af00e498a806d0072095c1b48c6a84af01b401c825718d70d2c94b81012661095e635806d00721d7c194833119b24cc42c093d9236a1644081869d04ae0854ab5425784ae0e3a66cc06d199b46d46194c6b807247f401c806d0652064c4f8828718d640e41c74c6b80720ca4619406d80da00e46359006998f13cc9074c6b80da00e463592c306ea0dec9eb8cbd9c960894731908f036932ae1b4941e98ef2d4c29f8b4698d701b461a8198985330a438f872517ad30a65a9871916ad2f9e8118b3e929f0fe463b4353a9563254681817d1971025604a816080db0d4c03686ef0ca200e4199834d1af6160475a86470dc2103c3c380590b22163c22384570a0653cc6b2435380da00e41948cbc80db00e44a78353007230d4635806d129e4b0c87096112bd2444c2c092b918522f9c0fd930f26ce1bc498e4c29986a0e1c4a7c06d258631acaf4803906ce55641b481c50b22064c87090c92586188a0c9ccc7195501b661a9337186a0e2401c8c3518d601b4af4836706d20cc42c8858f2ce6400caf485811ba2412427984f100ee01d4a6981b5289501b6af490b122261d7c0c98cab0cda024c015829f198e0ccc32b838b129e30a433691212b2a01b41284c298b22163c24e9009185206aa663c75f06d20cc4acc8590995750cc2c04c7181c240f2635cc351e8230e461ac34b007130a6277903e981b43742064c09a58e11c2280c0210032007c0fe8500851319bc34a961501ba0a2252bcf0b2a120e5a52acf492a6a3ac24efd005186a396c73249b780ee01e418a47e79e2e3a0c0b58eec8fb31f9c3ec8239047a05ac7094441981e11045454969885e12e247cd16d1671235621794708ee34f0435e46d7868a0d0c594462586862d62220c36117ea0d1459442458f7646620d0ce55176d05160388075292900e60b1803903420e0c1be8199007206841be838306ee0514890821504360a1c96081630dae565a0a2c58f0b2200e40d081eb06fa0e0c13b821504360a1c122814506290b1e46d8580848b4b04a6582448343235401c82c702c6189401c88d5070206846a0844104ee497c15d8ff711f1068646a803903420b1e220912121c20b1c8a240d181a22da20d0c8d50072037c0c78061302a28641c092c30c4a0b1c0b1858f0b220854105821b03421dc490e8d9908ce26da0d0d2cf292206842c04939801600b246ac62502c6263c2208389043200e2312c0390c4a037c0844625807211041c48219058e058c1ac82130c4a44841ce86d7aad61602312c81b02c616442c784cf073a139c2c093a12ad5110601c837306f6058c22081988a23379c24ccdcd02f605bc6dc444180720dcc1bd82c704ee0854105836f0eba1e0c220821b1b321dc2220c1632b2e14442c042c7850e00e2128c58d2b2a1642036d009080643742ae403984a201b401c81632572263a128ce6d00d907260b181999b7a477a0c9c6950d2e1642036c03902c612640368581058a064c037807100721264036858104a2206c08b80250332034c16383752242072474d42c78eba0e1c3c093a68333058c1ce419380721264036858102c60b1401c849900da16040b18109073901b612880390932064c036819908820b1c1ba912112ad) (q (ReplayFast.packedGroup 6 0x2c8c5aa899b1795191e029874b132118fe9ad91948ba319ec49045cf8ab64082176c29105d917366fb8df08b97074c3f741d18af2074229cd6c513b110de051843689870264764438586960e120ddc131037511ce0658996872f022c1cb443d869637b21a9d09b23da43c201fc03f1d8d0c06362976682bb19840ae42ed86c60bb2163c3df1499092e1a28e0a83a319cc71941bb83aa0c020d2c7072239041607494e080a7014c6bd40ad894a16542dd4059894a1652029c0531d6a35fc2e685cb00b2014c143861a80b304140568149034a478402c40ad815a0414328863f29620e3a056c105015a014c323863f0d7a06ecbd486510c7e0d54114842f02890416a358105034a014c7664105820a334c02985cb0b9a0fe4a87838e820b014c66983f92eee07a437781a50b9a172c30d894f290a1bb472d92a9020a0694328863f0ba20b1c11441a5834a16946bf41a580a617342e597d50c3502b6029949080b3014c32385cb0c7e173435e861a80a7074402980590b6a02b4053c06100be063a02cc0a700b20e7c9db80ad008e0744239824b0986239446c88d708f635aa053c35303a202b4273824b0dde172c0d28ffb014d0d4e02980ad0096092c3238651070246ac1ba8d2d1195029e89d80a683a31b643708751034b02b4030801b00a6092c1bf830b293a233c08b8352815b074402981a502a203841fa807b015a18fc328803d2fd507466bd81a500a600340d280530b620544323863f0d7a5edc0c741a58db21b843a88053070602b4328863f1ab902b6029843d034a16d407080ad02122912056c1d1087a06941fa805302a2038403d838103d202b20d2c43d00a61d3c00681a5015a35ea261c0530b5635e2056c4e7015910f6c03805283a30dfc029405580c233b2029c05303a20154377843d05aa085432896fb2f6910f60e880552f6a014ca6097ca86a7355466582b31a410746029838f0616014ca4e97da834b191c2e5863f0b9a0692029cd7b00a6139c0e88d052fee015402981d10b5e0d4c1fa86510c7e5b542b382290e9223521a9c0530b961734bd781e9015907460e883532daa01641cf864f0c7e086421f858086a7158402941d180a6015405686470b9618fc2e697f1034b07a435e97ae815b092c39d86e10dda1bbc36c8d3719963514bdc91bc80ab1d3c029d7c51af6334c0298055295e194431f8d0504510156a5c801f06164862029ccd300a6542ca5791b52951014e0298055087a334a02acd7500b20e7c327863f00a610fc1a98cd3295e074412585cb059227bc54a8abf15ee238c02a8539192e06942e7405399a607446ba8d7b098652bc0a5824b0b961734a358afd15ee239457c86fd1e8e2bec33f80ad00a65f6a056c5cd04962be437084c3029623947a38afb0cfe51ac57e85cb15ee198c8c08059073e191c376863f067a0b244f78eff20da14d44358ae12f7e337c0db80ac83a35f140e8831308f2092c2e5863f0b9a0fdc68281ef244a45cc2578d3d11da602446f88d911ae1c9c1dd83fd10d9074636c86e103a21d422e7c059006a1e6c89691391a0e3394aaa8c9483a332641a98597061652bc39d8059006a17342e8881b00aa14e4a2b876b03a2342467d912b19f90746125873b00b200d40c4912d0fae21048a68d1d03a234a2261c6470c7e036c2614539997632e21a9c05907c20f8c6b4400987c20022125c24b06a6054438193090e06092c1a98539075a2a0229cc53906a6092c38198168a730d4c1c086470c7e1af41a9824b0e06172c2e692c32f5d0d4e1a985cf04950d4e29c86e706a630d4ad48d4f1a1605e466246e7948a1b9c65186e719224aa412587030aaa1b843238dda8dcf092c381853907ea4ec446a946b0ace1d222e7c4e71af514e66bf824b0e9e465412585390b9e1b9c02c839f0c9e18fc21f814d07f21c0c370864709ce044c64f97e908e6164c3c387730d7a30e4194815f00320a2a3b9c24b08e61c0c0d08d6a8dcf139ca3c45cf84961c0c02c839f09ce5be49db952d08e514e612587030dc2191c29c8353192215549548dda8a73092c3a7919504961c0c37086470b1a163c2398787299609646f2453383d20b52125c6e10db21d4465697c519a631ac4d8877319a61c0c37086470c9e1bb437385332fd251b41258065009a14e466f84771d26287446a94a68a671b8436c87510e0632a4bfd85330ee61c0ca5386510dde0ce48808cf48a6732a4376877319a61c0c02c839f0c8e18fc4f782c91dfe52e4a5386ed0dc214cc323864f0b9a173caa08c748ee71b8436c875119a61dcc635c30b20891dce3b997c491d3141c8aa477399a652bc328863f0ee623a41be82288ee71b9c7498cd3029633446ba946b295e1c0c02c8035073e191c37686510dde18fcbef830b1036486477f8055003602b419c8c6b0ee6036c5f98d031a9a335468b8d2323020f6467581d1149902b60a58cd10dc2191c1b897cd2fc21e1cbdb80ac99a310bc06e94b3130102b6a659181014a02b4adb4cad995a01cc02f80e11f0932b638186e10db25aec3a84c7588da337c9b68c75301e32b2381c7031afd333e85f8b70997334240998cce8ed7010c0208cd08e071c0c2d1876a8e071b8436c87511932052c3818fe32091326602c839f2fb91c0e32887030dde0ce436c86e10ea20dc419d47038dc21b643818d7b0b4a) (ReplayFast.packedGroup 6 0x26449c3853498330d5462a4acd869227e2557c3491ba2277c858834f1b5d2ab61a48c54936358f489f496f96b22dcc5a192c91625221e02986950eba385cbc6807300e2395218dc0530eba3c0a15ecb21163247c458b416d857a2fb40b642bd8b7e25bc0b68aaf183229e415e88872c0e5b6433e94db14ee1c64600909701e2199c459929f155a0c6c547488793621c54b03828706aa463c44395a4857b1d7cb03869305791e863d08abc95732b3c56691f11571306655d816c95f72b1c57891db15cd2abe383897b1576133c39894e515024652548caaf06822a4256acff521962b5254bd18d0eca1bfc54b496f95f630640b685bf0b0625bc19e866f2c0e0a1c87786490d260e2c15e836e92df133c61a866f2c0e43bc324867d0d260af431d8baf17aa2c8c7a68b6a8c770c3c8468b7d175a2c8431d8b68857b0a1c26789f106960e3c15e896e861f2dbc1878b8e986b2f645eb8bb117021bdc82e8157226e0a1cb1089f106960e3c4b7d5f51cda25ba15ec05305960af2618cbd917022cfc3a58df316ad30b61aa96e0984b2e8c5ec8bd717622e0426386f7226e25c2610cba317b22ec4263894a983b22cc3ca8799184930660b6897b15f61cc4b8b8707099e2a04a72464f8c9e2f62585d39321961a3c58e4afd822a055257dc16d0b7e2aee6da85949093482c5d147a1959649dc55d448f8dee4fcc45488651c32317a021c6f727e6229c42a88a910ca197cb908a031baa5914b20804303a6123c3d044cd8b0a47c4572416d82ca21240b68a7914da29dc53389d90b7e16148f88a6a8997133426545058dee4fcc45388550ea619fc2828a0295f31c6c46f48d796be004c5a4439bad622d0a13ec6f727e622848718fdf1ffa0e6ca02827c87371bdc9f988a9105a400438c88a11fbe4264453885510ca420432f839b11ae2d3cb908a031baa5914b208415091e04fc7064ab1967e5c145ab47a1827e1e82471cb7d17ae358c5cf416d909205b45d785bf0b2e238c2c2858317aa2f645bf86e12d2e19841ff8f1d1fa222dc459813d105a42dc20b94a10ae9238e2df84950b0e2dfc5d08b91227e4284427449597b21a04471416d8b7e212424a816d0b0a27be5d68a1f17611d261a589de82db197c2df87490b0e27bc0b18bad16e62e1437b83fd08fa4fcc78e8ef3115205b4a5249ef86d244845d68b73170a467c5d447498cbe1d245d88681175a2d7c1a195708e93197c5d886810e922eb4bd68b308e93197c57c875906b6300484e86fd253e320224ac65f0b7e212424a90bd06a62dbc5be858324ee2dc224ac5bf109212542c285831562197c5c0874918624fcc45488652c722e4a3a4d74713dd125632f85bf10921d245118587092a058c4ef9521067a2f8c45090e315f61b0c263880118b211f462e4afbad663cd257bd3f3140a1bdc60c4a2397ae2e048f88ba28e93197c2df884928aa2bdc2c3849502c61d245be8b711cae2dba3a4c65f0b7e165c3a48f1d1fa23ee475c8ef302da0f8ca8880f28e93161c3a4847d23e255f224ac65f06d22be424a8b711656288c5b7449586d244841ff84952f0a15d224ac84f218620d445593f3140a1bdc6108c1d092a30b257cd35f06923b6cb944af795ee2ac689b8ab1181e0d0c4f78c5a95ef2bdc6188b8123de2e8a57bd62102ae2e044f7c3ff0aea4ac486188ab27e61bdc94f8c8c909321240b2492196f65dac59c4849924213844f7884895c34b546254abfa17a0d4c55c4ab18cbe2f8c45090e30aea15cc1ff86c31002316a4f7c7070eba1cb454089049093276449084e10e0e165c42485030e6246540a5899b02c62a046bb8d131ac235c467c816f07c2355c07989ef19c52a7623e8cee9503014c0a592550e89266e029875f13ee483a0dcc1b90bd122165d78ba116aa221459148499092058c4708bb117b22e8c5b684c7068658ac4a583551dd5238634088e312520d0c5ac835316bd21262df8595124251543838a8101ea57a48589331221231ac3a8872f2a823cf433e884917622f645d184c711c23c7c0bd899a9093238c07a937712520cf41a28849071248f419948498d02197c0ab884906b61df44598795251a2a56598929f174d2a065408bb117022f645d191ef0dfe588459f4a818d02238c3408929067a0d14875962120461df4598909b165529365588aad2de22aba522cb0b15962bac57a8c4d13762a7250ecaf315925bc457449d994da299c53c835314f526c65858acb15ea2a7455b8c4d2c5642ca490c707231e24844a7c77b14da299c53c8a6b23b60d4c4278a7b10ca4a1cb1c8a6892972ec45c09229167d24864a79159098a24844cd8bd9175e2dfc943866123b22e444a5884e9337197c5f188a911422194871899b250e26c48e891d916dd26c65b996391709266e5d891d91701265e5b88b5d2dea2e524a7d1590e0e463c340892111c624a65f188a11fbe43c4b4a872518760d4c6204921867a0e9c49489de91cb1c945a348e3975e2e84b788b7e91bf19fc2f348d9868a423246bd7752d622d92436c36725b20d2c64783848ee71a04a1b8773212d1fbe99689de8ee71c8c5a3476b9d2236ac0b68e968e972cfc5eb82f916ad1d265be847d171d1c0e38c974c8ddf2da41af8b528ddb2e0423e8b928dcf2f8c56246e1972211f45bf46d98d021a3456b46518dba442a327cb911742)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31145b748cda17e2e3c5a286f7135a2c541b38cb52406401a407c80f16f65e8c5b7480fa17e2e3c5968b8d0e321bdc1a28681076659ac135835b101d22ee0b285a512be0d24b1095a92162374497495830a61079602984b5096e07944fb477d90922e045eb877d167e5dac453885515611df602984cf0a06165c4af89f70efa12dc25a81e583ca221e18383091a792126511875910560c3c42484c724ee2e3c442c4bf06b63322424cccf17051f6604c843c88cb13bc2328c4b26a111963ec882b08ca20be4908b8d180e2e72415c65f0d0242f45b796f117051f6623c8ba31702308459f84c70cce41dc0ba86ff1091119625b84b513120d2c605439b82ca169423c84a1094a129c23284cf280a28c43bd87d9156a0e6c49088f9179e229c37b9362873720ac57b8b2b16f22df445386fb073634ca415c65f0fde270445447efa3e64fbc37b8b3a8fb3059425084a708ca28c426785a5280a140c25285970efb2e044ae8bd717a6010e0218bcc8ef7014c25384a113ee07941838309147d07961a48acd071e2f9408a81e488cb059425284790ef61df45b88ba3173e2d1c37b89ad08ca2c5a3bec4c70efa0c3c93b88e28efb2e045eb866707fe1bdc3b189711152055c4168417013205c40ba8199069230c23bdc4a7094a128423c89892e2e13bc38b872f0d9e2e8c5ce8b2f0d020d149fe46cf898e1dec0b68b7b16a22ce43678bc68ef72e0459f8b57179a1b3e33390b889df2ab41a480b709bf045401e41658af205921cbc397171913365ea969717a111361a18800874f0a1c1a5924506220e3a187cbcf24ee2e720e3c36325de2c8a0b6c65f0d0243c445b88b310ca1e54355897717c5059618783a702da0c3c0e3816509be16fc53c816309e20e7c5f686cf089a2f3c56284cd15dd11362cb87d914d61a0c415847d089a3a1c78e89791de5137e0e38a79061e1d740b684ef0e5a059426f84f1038e1dec3068c1921a91dee3678863204a54ca0b2c77d02da0c3c0e3839f0b7e161c931877b17da05923bdc5bf0b0e1dec5648af315d22b6c4e6907b227d1dee3bd85bf0fb229ac3f7835b224220ac23e8fc3077629ca415cabd1cae2b1a3f7c36922423ebc7d883bb08fa2b0a3ecc58714d11df618781c7129e24fc0b2444d87fa273423e882b105e1132367c65f0cce2b12187c1c7061e1b3c53d87e714f25b64b03828729b619f43be96e114ee22cc19e879526551c9e39386e70fb11b3e187816d038e1fbc2df85830d9e25ec442888715922b6c45d8b06910f25ec4438abd15de2b3c45dc47d1ae1221e4438ac50ef62afa442c16315962adc56e962b153a2c223f7c1c714f216fc0b681c7061e2aec27888850fdd221e1a98164910b306453a8681125229341a08a91151e5bc454947ef983229123f3c9d914e91b9e38187270dce22cc87846d98db21f9c315865f24362b923f3d0bd157e2b5a187c30f0b7d1f663408a1c8e4f2bbc5e78b0724ee2b92373c795216e2bec96987a08dc34c84373430f82da071c1878c4d0dc10c3e0b684ef09be071c18786e193b20592187c75f18b1071e18781c7074f16142df41c7838e16fa1cbcb8b171e2e0c2828b4485132e545a48ba9175614145d641c7838e05b41878bed09be13bc2c39263074e161c5d78b5517961b845d08b9108021ca484a426980a61d7414441c782da0c3c13481c702c6161c93184ef09be13c41d38397110e263a1d3c7330d3640d42fd901b24b10e5e0e381630b0e13c41cb898f0fde1f9ca96951b071a00dc96287d905790e5e02981630eba1e0c4c789df12ae0e5c46641c789de137c3ae839f0e5a2fb4431902521aa17fc0e342698e4e05b4187858709de137c278875d06d244849cf8aaf200e31041d3836922421a8c100826921210e9e9cf81cd057a507c0299007271e014c55783a71882369c99888ba857b0af4589472780a605b418784df0e5a27dc3ae916b053a161c93190c52bb20e7c5f681c78b0e071c5a18b4516a222144e641c78ea61c9c5b88b7316562c4c5bc84c7038d1c9e3338727110a27345d58b39173a0d144dd4885905620b487188a92ed62cc48ed8b2e8e4f161cabe8b8517162cb439390ba90db4fcc8f98b7a8e932df45b48bad20de2e7a13ed38b18524264377939504fa235a31dcb5d00262d1a24acb7d16762eb44dd8b9e88cb0d2c43690ea861f0c3c2df431d892a2f42187c16d110a1d2418784652db2581c143867d0d2e5b84616833d187618ec5d78b7f167a2dac5fa831c88cb05b44428749061e19bc4bd84650d9f137c2778c350b291196029897b0d2e1834232430f98b613c4a90898f13be4abc19e8c1306aa014c111833d0d9e160c3708a57183a19f43bb830f0e3210745d646cf8eb21b3c24a868121ea27ba62dc4ef09be13c460c8c3b18b64abc61a4c5b91c2059261dcb8117b22ec46078b3f226e42ca3a4c8850e9205b2370c6e117a11bb63768bd28e9313c43a44c1397022f645d88bd70dee44dc82e488582da42c40b192ef0696304c0b18a4f09e2055c4428aaf18763742442c4ef09be13c461a8c19184222140b2840718b60d14598488597a21a044424c5b8ebe30d424a89291841119630b846509d1316661a8aba989b581c4f886932a990cee328833a9883443466c9202874f0cf41d38aaf18775d2cb77917c986b014c2c18731232a) (ReplayFast.packedGroup 6 0x1694ae892a30e5a1d745608905157e33440b641c782ca169401d952708d649ec8fc8369038e2ebc29181e518fe301463296a9188d079629192350a462fac5aa8b232d522daa0e3c03b02ca16942359287094a49ec144803b02ca1694a93836923f20d6c235849b094a49ec23c81c70dee21b4454886503ca2dc45bd8b430a0a2de20f2c6f70cce079424886a8838f059424d803b250e071c5be41e5963e4d1c5b341c787fe199c0b2803b0b4a549c1b48c6923f2126c2359287094a49ec5e7805197921d245908b690b8a213c0f9849110e900ee01d8051175d062614391c080a306240b28051095e129425b803b038e169403e8abd15ea2b3c51d8af0838f06240b28051007616945d881e5038e12947928efb02de42345c241e5896e01f45d641c7899e12bc252816304520794917904522c106260c4816500a200ec0e342298452058a0e3ca6d038e12945d88887175a2e1446c8b3084531d7c858809d148e1ad443f86b9156e0cc41c441c7894a302c19e834b176230f48468bac83130594028803b08f2129425786030312071c3018e71094a11e411483fb172a2e1484a8ba8845312d425b897b1312173435d86b70d66302c5618a41064e0dbc6a096ec838f2bd463d8c79184e31cc64183fd2ed61a241dd9170831312d425b897b095e18ec87b830d28aa1b9437182d905ae4564359860d2a3a0832028c57900a200ec53640f181f646cc916918880a305942d280f100a200ec0e3818917562e145b987ef214222a20c4c03b1756071c0c481650b4a03c4028803b175a2d245b988bb0026123a0e3c1650b4a03c4028803b25062eac23c8bad16e637545d4418981e200ec0b285a508f231cc643818900a232220c4c6670dee37548f98c8311524a0c432963918f103c62bc818901e200ec0b286e715be2bbc4d28aef27de1b84549833d016e137c62a418981e200ec57a40f181e200ec0c48165175624a4470834509de2cc20c4c9ef175505b61b8889c81e300ec5d8409d9b760e3a03ed19503de18fa01dc1c714f2071c0b285a50b2e00ec207849b096210bc7928fdb1bfa04f406281890faa44e404e956900fa02cc723403b8076071c0b280f10fce12dc25a8a311e2501464078965232a01446e440f194f605b425287a114ee129425a84b70b9a180c4c4835b2da62b541c7860d11660cf4078906d14e105b63938aa102da0c441898a3f0db100ee0e381650b4a1f9c25b84b50452133c0f2834b13e20a1c21e838f2936079c01d4229894a11e411487d90e061e8456c8ae7098e22123d0c7a1217e2ae23ecc4a5096a12dc27785cd0c0626241ad8ad51166302c3068795067a03c454b422995962bac33384c70fb241da0b6c16d14e9071e2bc81c7045205942d281631df6148e0ac8b6a80a7014c291450180a61402562c0531a192b0e02993c884af014c12b406d80a601b255fc053198d088602982208327014c0c94abb80a6381255bc0531e21144e02985129047014c4114ab580a63c2a558c05324e52abe029920e955b014c88d474580a61d123d3c0530f4d2a760298f5a9443014c510455d80a61572548c05325a12a3e029968e94af014c6d34a4d80a631ba522c0532c2929060298ce69447014c68a4a1d80a64f8a50dc05329050836029820c93ef014ca4949e580a6489a131c05304c50936029824c9323014c4c849d980a6286a4e6c0532dcd1dfe029877e938f014c52047db80a61f6a4e0c0532f1926ee0298e7291df014c477498f80a6431a4bcc05321d1024e029809292ef014cb33495780a656324a7c0532411248602995ee84b7014c12d48d780a627da22ac05308a9091e0298246919b014ca8b48af80a64e3a231c05308c50b3602982cc90ff014ca1f484980a64c5a415c05327c11df602993de81ff014c07f477b80a64f62379c05320990b4602982d08cc3014c9cc465980a6414a266c05320d1129e029909e8943014c81f441780a6417a1cdc0530cb10c7602986f2838f014c3af822902ca16942cb877d063a071c1cd8bd517221c6444284c5098e07945d08b3d16aa0be420b87370d2643946ad8d0d079248bc4f24417896e16941a581fb087a0a1c3378bff071e526c8318338873711e42668b7f17a22e4445b88b307fe198441690b7082e3c947ed964f28c9071e1cd8ba116aa2e442638723038e12fa18ec47909421294253882b063a133c3bd8b7f17a22f545aa8b3d0cc25c1443f815a863b129418e482b8e0e262451887510e5e2e845bf8b551796131c8ec884f21024bbc4c28b228efb2f64114c57904511b3e32f815a8c770c3457e8f468737014c3af91cc84fb1d948f588a1235a2fda114c1650b4a0e6c0b1822904fa18ec7018efb02b242fc5ac463b873644dc0b181650b4a3bea01dc03b22c109f6114839b02ca169423c84a50d9e18ec267938b04fa197c4e3463b861e238c93b863a8d9f44dc975422980a60e6c0b285a50d9e203c424882b0efa20bc4bd85cd2da60dbc34c86b70c1a34340fb82291cfa59ea3bec30b07ee1df2424c163226e30ec5b6834306aa3ba2407d03b25d24d42367c39b02ca128425284a7131228c4b8b87170e5e203c3be86d70d9e2d745a388af165d203e0b284a1094e28c44c4839b226e30843bed08506aa119629c8afc873705942d2847907361194424877d1176203c25b88cd1656)) (q (ReplayFast.packedGroup 6 0xdec1ad84ab005a11942048e6f0072079428ecbbb17aa2cf417c90f2881300b47fb803b08122e445d08baf17aa2cf43638a788813058cacb81e482bb2f4493f8baa82ab038c24c824106ee0dcc1ad87030cee01dc143815d02aa1c44ae0415d88d60a5401684aa82ab09041bd81550b0e16ea0aac3730cee0dac14383770d4211ac1b4837b0eba1bd44ab840902aa0444547851d02ba29d2204c0770d421d749748a3d2d8a1a2427e90350f024374204979b142d1bd61b5837706e619dc1438ff706f611ac232807706d219ec33a88e702ba4ba40948a3d120213f233bc28708d6049c071849906e60d6c37a815d88d600b41bd82410e920dac1bb80e30e060dcc1b4815d172a2e945d68ebd0a7e400c7c48fa705ce3adc0ef8f5282bb11ac1bd82410e920d6c1b583770932038c38186a1052a0dcc1b4875d04d60574801871f02c614745358a79098e1bdc629451d8a3a565a0aecb2117721a140f9815d16fa19dc5ea922114ed1bd614a84ab89562eaa28ec6cd033112ae93f8ff717a108a623587350f061a6c34a82291c75114e2c285510b750bc65e78bb9005a38ea145c5630abe0a2a071c49906d60d6c3b980e316922d4c37b8b0f03e625f4531422d9056451a071c77304820ddc1b9836b06f61d7439680e3050e2d445a587490e4e0cc42dd87510b821e0c38281ed0bbe12ac33d861f0e160bc40ee965f0cc208b2071c77309320ddc1b9836b06f61474071828716a1038e2cb872d0eba09ac353802d0f42218c3a886a1227a1bd438281ed0f3e114c22b80e307ee2734548867b05e2597c116451d8b2e1cb43b9849904820ddc1b9836b06f611ac1438b510a3a1e82114ce6f04511f666dc8b448f4309ac43187510dea518c5a5879fa36e0d04852868517b51d2623585870e911dce8018b548ed7465401647598ea21bd48524749805a16ea3a0c4a50b0e16f2393c5590059126624c824106ee1c0e396971307f246945f94499850e12622ddc03b0b751b9e32f870289330da41b584990dcd1c2e142869b24f61d7422b903d2e821614125905924c62a444e6962489332da45b386f70cbe1c2c947887c83bf077c24c470b84d62c4432f86850d551c0e41396988dcf400c1b48b6a8d9b086c411424186d224641bb837306d60dec12089112f2a1b341a188c68d9b1b9c3668ff713191b9e7fb8a528d9b07cc39481bf0d161b343f490890bd109061b5826b1222240cbca8241128d1b8626690a88db30f742098815140101462d385a300a11b361c4838f06b645e2360c04923511ae652b872d0e62163a344c82b0251196601688628c7f19fc9dd463d86924b8c56680f51db518ee65a90ef235e25e22dcc03b0b71181e1b49117280d173e2c08dac81730d8c392966e81234a2c04880b88b931cc438384cf063909be349826e8b3b34f414586bc84df487438593050eb60d649fd82872c0a181c562826e89df430c3cb883b290e16742cd8a2921f1137e32f942489631bc427082d6893307744df4495864a3d8a248c369245510a60fe8a24883710a420d839a877b030c22483bc861f1bdca0b428980761544125427d8b4600ea125c27d049600ec2d183310ac615e427184e70abe0c3c93d83690f3e00b4144922b105e29d2187c53b0ec21244393830f092a0d2c6e89567071512561ad877311661e549f993ef251a1bdc4718a94861f0c3c5d5449197622e8c5eb8b571702131c37b91f312e2229c0ab88552c421d0459f427d849600ec2d183310af2139c13e81630ec21dd47f2872684fb1d84612927b005a47e414482bd16f62f3c5b38b1f1602456c3338948849700ec2d1827d28760cc42b1857909b2157c1458491049658843ac853b26fe0e3c1c6833d06b6125437b85c8849750ec5ab8a7b17022e8c5d896210cce131c9bf894b167e1d2c14889e704963402248c09d26fe0d2446b8a330e7109f601d85af0b460cc42bc84e709225b645f6839717ae29ec5c08b6d0dee0d0c333962b04f912460b187751fca3c4a247c3f91ca90e5e6c1901516d90cc62b0803a864f2e145ca900d1751070e26b81c30b9d0c36b6c8921235e472216cc3cd2502469c237864300de1962114d1a707d2560c8df9668812302441cd403b8af600ea0b6cea313bd00ee01d816500a205b411485a5095e1294402927b23f229e45398a6514d629a45338a6314be1d4c2e2868903e6199c1fe907f0ef108a60b68051007605942d291f924f608a415eca7914e6298c53a8a7724ce297a114c86314f2298c53a8a6503cb297c4798a6082db05940b6803a838f3ab47ce405180a2059401d85a523f249ec0b68baf16462dac5e585232d522d520b6c5a5211501460e381650b4a00ec3ae847923f205b402884b7100a1a5486f943b095e27041ad816303ca1bdc6f382d904520af42008b7116ba2c5c1a181590d8248ca16ccb8516e62d7c8258b18857b079437b8229080244fc427896f057a482c3b588350d22402c24c422996de2d6c58a8667268d07965a98b691e9e2eb2028c5790b4a47e493d81e513fe422c02841e595820da40288735234e43941f491ca80a30a241cb840100a21bdc43688a121c644fc4cb8b5d162e2dc4366923280a31d4c5e7865f00a105b60e381650b4a00ec93d8863254657448ff83690c7a19340b1816d096212ac217898911fe1c14649861e82db) (q (ReplayFast.packedGroup 6 0xc6c0598ddc863752e4229801f2631060e02983c114ee04840c080b6816736140c140538a921cec0908f5f07823dd4537853f14d602cc73a92f31d4212ac98d8ed702c648bc0298f5d055a2982059c3c114d6133c2a48a6f1ee616647b5812107163dd409a92e909e63a8418d83eb0f8a1f4c8358ddd0166060a18dcf7306b6152476b95a91392058c6ee8e29063629b453d859118524a4c22383ff26e904861e081350a920cb43198ddd018a14ac53792e914ee14fc750857302420fac76b950b255233ca2b9c135198114ae73a832d067a0f047ba854914de29dc29f8a6b099e4bcc750852b0c8e25fc9e280ed1dae058c5268a6d0e1a15cc8d08a788c8f18cc6ee80c5078204d4a9d46338782152469c8a6f0b323dac3198f72865b3dd4323832d016702fc714808501651ac67b5859914dd191e6ee80c5065b0cb4230c549078229bc7b985991ed63dd429d8d390e0e11845358731232a133c3238a8109fa14d42138457270d11861e0854914de16647b58ed71eea140c2308e7525d219de75085071ece115c2c644619eea15249e287b90f5e1634223845d26aa38a2196c15707823dd42a48d3914de17c40b18599098a040c1968a6d1ed615cc04a8ac3109e1ac453a43c19eea14ec0c0854908c2377468783c102f63d7c69f95850be111867b98f750a9234e43188ed72a2605bc7af863308c23daa31cc5ef08ce4eaa319c3f708a5118669c92e91d423dd42a4918b0a06141c2c7858d1ece1a842308ab48c63152499891b5020639d40bc8f5f1a7e17c638386b88bc31eec3ea933887a70fb421185f707a517660cb954889d313c47b2448788ba3dd21e0cddd1e121db4687817b2a163d7a0cfc45d0efd020e2a480831ed6038450c40838a9228649748e7507820dfc7ae81372aee3b5c23c80310286152403980d301b2176471480831bba067c9ba8a6f14d2103c209848b090e3d9453a803f1f961a5c94885e109d10f06abb8ed725d239d40a181810a923d7c2f888691eba04dc4cc87b91042048c99e80250a063dd429485191ece3dbc02283df2586063c87080bb01a6176478283c12a9634aa2f8cf5f2aee3b5c0a1812301fa0cd47b1831925d239d40b98a648bb3111c94a8f75024a14a4bc845bf844a392c7318e4e8a933dcc2f885491d42012429d85bf007515267b985491ed616947ba45498bb23dbc1f286311c5215247b98597007601347b38507105207d22ecc5d91ee518c62a48f73008e176401d45f19ede17662d18f748733008c1cc8e7e8b9b01e40e783cf072201722dfc5a71ee915267ba85a71ee51476511961087cf115c9314185827a377406281850fae21042a48f670fa61ebc1f383950a3a140c93194e9088e292228ec13d1bba03140c287d522721f4c3e293810ce113963ea87bb27190e2e0c0838a8957033406280bf1ed63774a458e28816702ec06680b308ba3daa09ac12f026a3a849748e7488cb1df47144453a9724ec446a866f0a0110860749397055e561a1eac16102c6040494b43d183de29421e2c4e509b20c6a1d3ce2b1f0211247bf42f18d0a44a4b4c42bd8d3a43241cd81e30bb102ae0ac80ab0c661b2436890c32b9e18e4318880a84532d4c0df8b20843f06340c5807a83935b540e441e596ca056453941c9839218344d58df725aa0e9a0e4c559135620140b2897b1bee057425b86bb0d6e1acc2e6836f148a2904b76899d17f50686252970a82cb05940d084af12f607243988743043e07942ca85be83cb07946fb421f88061a5c548901e83cb05940e487310e8612bc8838595246107260f28561099e07220f2c57912f6288425785610b6e05942ca41c9834225ec3839717150250b20d0c4af0af247944d181a10e5a01a48ae41a1895e15e42b085b70cda3b540d089ab0b2906862b08df71cd10596396869522ba01a43c7415d82ca17020aac2e91a625412071c5850b7501a60ae927b06d6055487f80e304820ddc1b9836906f609ac14382851fee01a40d0822903ca23fc10f8fdd12d2072415e42298e0e49ec0f2821f1fba25a42798dd1057901a61418285050e01a40ae927b02aa038c120837706d20dec135919508a6420c33e82f10e220f14114855728310f165db8b3328362ee2178c4cf0e6a1d748b488ef07a217c403b91bb25d2397a034c15d24f605543ae80690e6a212414d828505060bc40918e5e85e31c542ab81151e1d01a6143815d24f640ac0aa80e304820ddc1b9836b06d20dec29c8069034316ec2b1855f17e501a687f826b050a3fdcafd80690342079410f84b9255a0fbc9af916f11b6296c0b1956c843f49ec1788e3b176e2c6c5da86e71775079693d802d2f56087cbce8b8c834349ec5f9946107aa2bf4bce802d171901a639691a5247201a20aec28702aa1264071824106e60dec1ad81e503420f1414a858d29f605721e2cbf3078a1632204ce2305ce38221e2c02d00760fdc2e041a183ca09045f981550b0a400ca3183c5034216047ea43c586d61e0c3c081e5099e154c1e28377232a1d7430d8bf924210f161e2925b289d07963c0878302aa1264071829506ee0dcc1b5837b06b646947fb840902ba3fdc2c28e6f0aae1d7421081e50a3910862ab84cf0e2a045416992b309fa2734210858083cb161401c81e488130dcc1b58ff70f020ddc8d281550932038c14a824106d2) (ReplayFast.packedGroup 6 0xdf471a8473000100466c78009098638740018e2d0092382415180110592381c07481772a7900460018e2d06160a8c0248e09001238740978d8f0986012c7118e3102f6234447a82e905d638d41bb800103a608940d181b3059623ac703885f2706453a004cd8f000638b400d80091c0e486416582c907060892004c0031c5a012c1bf838306f238c4000825f02fa0c944654003807e000c70380491c12014c02584091c9204c471181d51b89000e03f8053009601242048e2303aa3824098804d1c72017c00c8525014a015420780830f9a207408f800300221e741d180091c6e3874aad8e94810700fc02580490812388c0ea8e09026253aa03fc03f009601242048e2303aa38240268e39003214946c7802f00aa01fcae280c700020e041bd8e3111a205d41ea8e1080ff00bc01f804b0092102471181d51c1204c429284c329d901561ed83df1c6e13ac720403f80c2006c151803f1c3e015410e8e31055a410202ac2a3003a00fc70f8053009601242048e2303aa3824098804d1c7214946c780551c0e392415687cb1c62084c000899f07b656c471b403f854600fa029c0610036014c151904100c2140c03f80491c12013471c85071c82391c2d498030e76012c20489c508f222f402982a30a12142c0988caf1966149415782ad05620a9c70f8e31111244ec42d85ff042608742d089cb000239741dc830280ff013471c8e3d07ba014c0248e091c8e012c71181d500c2017c03f8e07055e0ab470f8e31043a363c9e58e4529de387203fc05300ab0a8c02a4053809238240268e391c8e141c72085030096388c030806500a601fc3fe81bb0e7615b42d18e4480ff013471c8e3d07ba012c0248409117a382472385071c82388c0ea81310a4a270c87e8e1d0b5627142418493091a26e44e785171369014e02580491c12013471c8e470a0e39042818e2300c216a4c01873b03761fec3dd8e531c0e139c722403f80c2006ca2d4009829203640c785791c8900060048f0901063a840298f6f026601042a481211cea0524710810923c2377405d80d31ed600bc71483e500023d7c1bf83751eba33cc01f9611022e3b5c01380e71e36046c22392950f9656d46958d26807f0a8c1678e1280033dd42a480091e12048473a8e211bba0cf401f8f730212034c0a491e102ea3b5c27984e101ea58440298f6f1ed60f9471480bb2586020c75081330082058cafa92d913363b6c3c08869038a16447ae8f3b1a56111c1738000807f15240048f09024239d47108ddd0212034c714807f00a63dbc0a491e11ed60f9401780831d4204cc5378225007e3dcc0aa82cb1a56065c05987b1227254dc274415580123c242a4814923c238849618e631d96346a090c0091e1215240298f6f01063a840908f5f030637740be8a6f044a06141568f5d2d7640bc1bc80bb01a638a403f81551e76065c7e24185820e29844018c550a7e29da0c1c0091e12152421c8f5d01063a840908f5f03060b9c79d82ad070e0364083818509b60b4c1298a612a4605cc76b418580123c242a484391eba020c750805302423d7c0c182e71e760e1c69c85dd03ba41cc2fa836706d6094c3a88f1302e63dcc76b877b2a7d060e074811b048a1f1a090c0091e12020c75080e906fe0dd47ae8f6319e638043e687ff12ea3ca410e80091e1215241bf8375010633cc75080e91eba3d8c70087cd0ffe25d479490e11a7237740908f6b030638a4243877e8307002478480831d4203a47ae8f631c021f2c3da807f017a05544fd8f3b04620772090c0091e120dfc041837519e63d7475080e91ec638043e687ff12ea3ca43e587b50f8e1eec40880531ede00c4099804107ca032487e8d2b032e02cc714937d1dae51041188365062e058a059c07f2a0227ec7b382310845014e0048f0901063a842a481511ee6014c7ae91e1031e3dac06980d91c5237742738e7501d202cc0be8f5f06ea3d8c70087cb0f6a54c40c18f7481670024784805301063a84059837519e65342059c0091e12020c75081510a92438497e818f01b237740698e2923c23dac0298f5d1ebe089415689bd10a2370c79d899d14e9014e2a480091e123dcc2738e7502a2020c750818f21c210e4817837906fe02ec0698ddd1ebe38a40be807f044a4bf40aa830b2daa3cec97d8d5e8013014c76b80091ede02cc9ce8ea0816700247b78f7309ce39d40908ddd018a02cc09ac4e52671048669c877d1ee638a40298ed700123dbc0c08d392b523dac7ba93310206040409a838f030604843a3874d0639060e2a484472b364a5209ac0531dae56a47b58549016629bc7ba933102064aa42f88121088e12041288a748243014c76b95a91ed600247b7854901663dd42718f6507c253e4750816309ce39d405f8a690242140c28a89451ecd04862c782670d42263c9bc40b380a63b5c0048f6f1ee6139c3b686311ee9014e69c80b3018a02fc02940b39ee600247b784e7263639d2029c4651bb9002600480531eea12ac1e0846114ed00261e0854900123dccad486b08013002409091328013002409a8f6a801337740598e7500a60f047ba859900123d9491781851d4104d67ba80b31cea0f0409a922f25e63a8209ac5490a065e0433b40b3824206040598ed7236a2acc11240b39ee60f042a48a6f1eea12ac1e081350a9234e42cc8f6b0306)))) (q (q (ReplayFast.packedGroup 6 0x12477a8eef0a0e3a3a1b2c5ab0b623f72196c2eb12590ad63ed82d683ff444c0ff427b809a011cbce42418e72235a0ffc1ff00c2017c03180652a52244419688c704f6240c86988b30f2a4b5c9468909048258844d78952848318344a041ff83fe0ad412088c700c2017c0c7819283ff0cb4463918706b607fc49f89031222246430681f3052a5f644a042b584825e54463804d003600642c2858702c250844a3892d124a246449a83bb02b23bc2137c911128e24b449289031b3a24d2120d43b118e09bc026804722f6437c1ad95d10d2a0cb44928953123207fc12086f712061e3c825891e84df5e6436095d12f2a1a9c0268047125a014c4a389530a7e3f1c49282b504de24d2196c95b260a006400e8063243a4fec1ac8287298e5d24a5c8eca86371a042b543039fb65e3c7e7427b83ee09ec34c91aa859f0db416742eb809a01246c642e98e7a1b248e842cf9a5e40dc4bb42c18b0e156a001c047000601340248fcd1d823f5477c8f23089234ea15ec04d008e30242c642b5929a441c48f42b38d1a36fa158c5510d8107fe34a9795008e018c140836b03fd0aa69d492b309f214bc38883ae828f1ca4627407f820236dc0af401787f243240f187370d3a59242678793028e01ec00b846f015e275a00bc4cf0f26051c2aa87370d3a59241fc90c903c601ec254801726263464388807e854f1c7c81942558dd2432434e9633142e100c33984770736095415e426f8a7e476c42690e31072215cb2c936084a729fc3b34251876a11e4b8741f98cf607e41cd4245808e01342ad979b058108b61a18a7f17bd06ee3399608830b169c13e4183909e22dc509857082fb14c436d84cf2e0249720bbc6a50cd505ae0ed86aa82434a9499e87351055020e93d846b1e1d01fe116851f259501562aa802c80a72d2c02a807f14de014c5dc803901062ef4009969716c222dc3af829725b2420458d9699176a50bc2c7408394de0154029803901064a6c5b0408394de015402980390e2a020c5378bb900fe197c37b834310022e92041d21d1775014e5a58a6f2daa2eec0b5812116c2014c14a808282d75b545a58bbd0e4a29bc5dd807f177a1a0402a877711661e545028b33216e24ec5d2858f215a43d4398815722020cf4384412180fe197c53784331666454c1b49121176a40944c28b1a80ab01fc5379003177604845b0834300aa2c6c4568b4a80ab400c5dd817706aa4d745d986fd00aa1d741b5816a80ab400c5dd817726ba2ecc37e8a6f02422d841a1805500fd05de5379003177604845b0834300fe2ccc37f817706d601520bbcb3320062eec37f8a6f02422d841a1807f169601548128de5277a2ee40db9247176905ae13b81f714de400c5dd812116c20d0c03f8055121a51dc3be822482431d7c1a5812116360d9c96c8277121a514c3be8385258632f2090c07f20062eec0b58bbd169629bc86988b30f2a2814946812082d72d2c1a59003177601fc1b490c125464ef458d8bb924ce2ed2090cb33069e2eca08dd0252e6e0a0482191f90072064c3998307061243848f08e54810748845d2407f976e020c5de869514de19bc14386bd1696572c5b0807f052a1e148ae901b06b62c6c08d8121100e1f7c1a1833f17761c3c599412194de219c8408985176a180c2fe826f0072064c5d98bbb23c2053cafe81152ca1046e537833d1a7e22c430188072db62ed203fca6f01062ef45db86d5243a2eec5b083430e5a2ee437b8733176a2d2c03f91012d522c6a041cbb701061dd4301811b024205562c89190824324ec8d186171461046e33782870c062ed44bd8ba514de5b545dd8b9702362e1cb4985010c1a2dd49d68bb3087a1bf45b083432415046e2638721227e12fc427835b106a4204186844f1635020e5db8bb9010622545b04083977229bc090834f16661beca198bbb068a1d9c45488a121023f7c08d808282432ecc5a5812128662eea090c1212d922c6a090ca6f02aa0d14090415597721be48c688a70fe64b6415a8b3282434b64599411b8d3208041b3828104c217f40db889f176902ce1a4829723d1020e58d90d3169501fe5d2828106d647e48f18251172e482c80f8b7480ab2d2c43d95d51779014e5b08b4b10f60d748128b1a807f050c974812305360b5a00ac3f700de22945618e6f22a2116c1cd40118daa2232004c3a50215000e0018e2d0092382402f801b00320024052803f002238c402a8e1d025e05e47038e45243200540294055800638b40258e23009238241c18379000238d412f832512d5004601f80031c5a0dfc0088e1c807f000c71680551c620dfc01f8e1c80ab0184031805f00120064052867b000638b40258e230092382400d801d067a015408b88cf1c0e0acc1548e1f227628e447d834111a64bd446885ff05d223b471a87f906ce297a02ac0031c5a012c71180491c120a8c46882e91c6a0ddc1bc80011c3a032c09780531c0e03a4a9e40538546000c716804d1c72012c71182cb00aa1f7470f4015885e3a52008c04b1c4600240018e2d0092382400d950d1c0e04b4030806500c6017c10c80010b9605ac71a8e1106520052004c0091c3a363c0018e2d0096388c0248e0900c2006c00881171c0e05dc467803f1c620acc70f913b202e23ec1a088d3280623441bb82e91c6900fe0018e2d0096388c0248e0906e2) (q (ReplayFast.packedGroup 6 0x29a44518a750d2a19b48ae82e90b3611e4277c0690d790ba642d885910aa42dc174413d94d2020c8018a790eba230c4628a6709de1404535858500a6160453691d523ea47b454d85df2d4a2b448f08893000202ec791813d0a1229dc37b85452b161cfa284c4cf0e0e465454089508a0329a42808a770a1229b2285d08714e114268018a790cce47bc8ed86fd109e29c4432860d2c7229d2280d0030a1629e2277d00314f21cb453b86f70e6a29ac8f78a6c810749ec539808314d6140489e84ee8a03020c93d8501200629e43ae850914ea26845338a77010629ac285d1f114d914268018a7914ee1bdc0418a6b24f61a9c0168fdb2ec214fc029850121ce52fc536450194d629cc277ca692756212a041d27b14e6400c53c846b27ee47ec0418a6914ea297c029865f0902298c8c882f114ed020e9fb8a7508d61cd4267927b14e6400c53c90e50aa24ba4b2a92a101060ed453b871515f22984435879527dd01fe14a81f30c5d000e001807e830b000c0c2428b80060a2a13ec00304f913a600185ba82bb000c0ae44e58006171a10fc003043d137e00185b880a3000c02840e38006038a144c003051110a600184288987000c44344c180061672125c003049500ee001803a8663000c19844bf80064832150c003054112ae0018d34891b000c49b448780063c1a241c0030ba111de0018f6888e7000c8e2446f80062972232c0031c29118600188da889f000c571443380063cda1fdc00328cd0fae001916e8783000c4f243b3800628fa1d4c0031bed0db60018ce086af000c80e434d800626a2196c00314690c96001954e801b000c006431b80062602175c00319610b3e0018a3283a3000c0e842c18006389a15ec00311e10ac600183a884f7000c6b9426f8006351a128c0031a7908be0018cfe83ff000ca7a41c1800608ba01ec003007906560018bfc82bf000c881413b800632fa053c003196d01ee0018c9a80db000c5f9406580062f82031c00314b501860018a588057000c015405f800601ea026c0031311012e3ae87351091012637f84c70a0647bc0248b7b0d2a2d0c148872b13ba1d9c1a095cb16b101269f788a121c6220c1fd86ff09be47bc5b786a111561e5c80788a71072165c3a9804b16fa0124b81825126c1012e30390252be22d644608b128093438c44186350546131c2cb803916fa14fc3d1871d09dd011e3b9876100922d1c2c4804680931d84023804916a61bdc32f8763114e21542c3915700a501268128b0f0cbe1a84a2395f108d62d041ad802d2bca218c593404796aa1d4c485890f0d4249ec5a7801d23fe2d4a00ec6f70cbe1d8c45388551152219484085c50cfe280cb90871b2c8a590400d816b0d5204fc1fd95bf10ea1f8c11981950381006e33f88df28221aa200cc0030806413c0fc973b0851000e023804d0096000c23789250006012c13d40038032000c2c7801900a65e544a3801b0092249200dc8c70032012c00d804d008e1fc496096d51a7d006e00c8053003a5e544a38049124a1a8400d4049800624b40ff894d00960134437401d800600642c7401b80360064001804b057a160200dc003003207fc4a6892d0096258c01682ea8033000c02588c700c2017c0318065003224b4a9497950582251c49a892520ea2464167826e8033000c02581ff009a011c4a6892d0d021c8c00c8925126a1ddcb7888b7123e219c88c85792c26439c1cf89412aea1bf4380895b06ae242200cc0030eea111c2ca400383fe01340248003129a00642989003076500662a880039356012c0ff88c7009a006c00c801d008e000c69f813b0d82002cbce8a108007140c0538ff700da012c463801b0032256c029815f1232000c1a189df09ce46da036cff700da07fc030801b00c601943af82970562210c31142b1814e231c88989de80db012c463804d0036006400e804700da04ec4d342458b2214c2025d003048a0d34158836d0766012cbca858704dd012e122834d05620ecc1b68903065a012c023832506350ece4ad865f00c2017c03180650b0a160ca948935217a24921b6c2b112b60d34122806100be018c032893506da16142c195292f4624921b6c019118e006c19680470096097c1358161126a091415885a90b4a24b418d836d059e056448c42b192b60d34030806300be01941d995290d02091449a97a3124a126c48f96f1056224b218dc06100c6017c0329529125a1c8c1a6895b0cbe11e418d43b3865a5054bca832d2a4e47dc137434d83fe2532122c1ff129a07fc02f806509820d34122832d08f2231c030804b008e018c4ad95291232197c340834308220eccbbe8902848b07fc46382450b1225344ad8919126a24b432f948920f22f7a1d2c6a1131d0d361a580a7118e05b4196806100364a2408b416d82da30ca196d113069a018402f818f069a013402485ad0b6a16cc298832c86b31a0c4c3434d869a018400d83c1022e24241d2891906b2231c19f81ff129a0d6c030805f00c601944ad86ff0cbe5794481836b2a525ce448843c1918e0d54acb88c706aa0064a5c8198874b231c44e9597085e52ca1a6c36906b607fc463806100be006c0318065129a54a434089110e4a425c4598795069a0dccb10811713bd0d36b1081ff129a231c484834d140a256a1a6c06100c65b541a690ce87170da43c4436d809a) (ReplayFast.packedGroup 6 0x3e0c7d3414b82963e640b3c4f11f55052e29d8f151f5a18bc0b380451d5e04bc1f181691ebe036c16582cd1ef2052c1e8831b1f3e46dc283839301e614b4775840f26f10b360b381d9042a3cb20b4cf1501960b2c0ed81691ef10b2e29d816707ce01147578f15025e01046ab94dd0f96014c8db8fab2b523bac22980ef07d253c47cf416983ae074c7968f4505960b3490c4167883e3eac2738431236e13c47cc8fa71bd60f9c7d689c91c6205a42c68167009505a60228eaf08ae55cc22a416788623eb47d589c91c6203d427391b709e23e6427984e11bd60f9c6ab850308aa181c7cf84a1247a465401c8193052e12e40b48167085a568c0494607808a0ed49208dc107ee1cc40c9861b037612e222ac44708ae54c43db8f9e88630f9c029441f8332012a1f3cfad04fa3eaa123c3e71f31049606681251f41031606286071bd5049606580c5017e04947af8deb1c62126c22a41259aae032c06280bf1ebe37ac718952d295a107c2188246808b01147d6410fa6923baa07dc453269102062d88faa808b264c3088045010237ac05e80c9018e38c47d08f5f08ba043c2d6837b09ea1642022c0451bd6020630886331f55011607d8f791f4e04fc32386351dd618440a180811f3e14a4307812528aa009c0738e8126f63e8430284131f32011412694cc8103191c775802f01f63de47d386350102289c3d48d488103191c77580810c6a03ec7bc86110286076c1268f5f0c6200f47d04647aaee184207dc6111aae264436e8379009618d407d8cc28c6b18449748e811dd64b3c9a4863381b22852318c7ad1f3109367bc81d9049a3cb2308c611009518be06680c5017e3e846f5948b1c61184697489df07963742307c3e5072a4dec7d044559aae082c10d84550bbd181e06680bf1f563e84a5d8e308bbb018cb26424d9ef2355c0ea81db1e8a09347af4045808a1494a6f8f9e88a3276c8b3429baa6238c2126d5c7049a0a6c08982d6872b0f7c1f18f9f072a3e62166c5f5032e17740f18d5701ce20ac75782cd09a60c748b2937f2a9217947d384511f3d0b366ab85f509a60b32302c7ab26f917c6a3e93b109ed17461838b0505a906962b381a4893f0fdc24f805e8b973d4471f8ebb1eda3b9c7c3451f8a3e21222e3c14900bd16ee39a90e48553133c1544451a9e21f3c2838d96833b0e54ad193cf2a9217dc0ce84510735057e0f6815e85871b941618aae8b731c1c4c891948b6b0cc42de45a38d9a116c4b4459d86161584b8b917f0af231545f28011022a589c0f4815e8b3719744f44599899e05f440d82a88aef16cc01d40ed81da03ac2bb45738d4a0d2c90b45718b065bda2b5c68925964ba49d4455b89a60a7c18e44fb8806276216cc5850a6d04a6a2a92cb0252049c51e84fb09f2009c03b92b484ab1a6c3ae87370b120f3400b89d7234e095416c43ab87565a522a4ca8b14bd14de383858d0a5f133c2aa91950c06264429a8fe31b6114ae5948013164d145e10886608a17206c87242798d4a09e209dc50b085204ea285c69d2e75102e0fe840b073514062c1852e89831b242b8449d8ab2137a125c24b0b8111ce302869308e601c426043578b0a14da0d5c583002f0f3400b408386ce4b6413b890d0efa16fa025d00314f2012c4508fdf009229ec0418a65223e298a041d00314f2012453d804b11423f7c0418a5f21a6298a041c75f200629e40248a7b009622847ef8a63214e21e453a835b0619012e025808314ce485496981ab14e1020e04183571b0226821abd28d14e229a40d5804914f6020c9468a712f2e22d43fb932b067a012453d8fdd15fe2aec53085fd14be29cc1768a6285d31584397860906ae5c5a041c083009729d4025804914f629b41a98a6727de0ec494f8a608107012c04181ab8c1a29da041c04b009229ec37b871923e6299c38883b11fe617f4307861114e61a1c88788b7116a420442a85e70e7a0ed429d80830b22163c2019009093a463c0d59357035a04442304083843e39a203fc7310a11012e9468a708093012403f8a6080930ba4041804b0b1229ac2c38a630e56014c8018a7914da1bfc024829117ba1d9432f969314e90ba602586a1200629e403f8a610682572c532407f8106012c2c48a6b14da161c029900314f201fc533813d14ee445c4318069005a407c53a413d8dee2c0a03fc083009629b42c48a6b200629e48ed884f2102199c2c38a6300a6356453b902510c6297c016898514ea180c539404b810604f4025807f14ea300c2c6407f80fe400c53c82e914ee1bdc930887c80ff29a48018a7914fa014c5368401009629ac263802d027a15e432f86830d5211e42e086a705d229dc38e86f70ea6062c531850117f229c430d87330d36406ca008a5f00fe2992280c2e914ee400c53c875314c25dc417c8d4311210ba60258a6b14d2400c53c82e9227e29b2174c84f21864204455900d251a29cc2ff8a70809704f48018a790eba133c39a804b0e0e46542aa8a8129ca4c741cf850a80970ba453b900314f229b453484010e6a04f43a9901b14be1a44531970514c2012c5fc923f14e207cc2e186632e7d0ba6174853b200629e4041858500a6133c09e8a691132224c432879514fa4a3453a8a710d2a1c4498e8bf91fe606b44e380f70782547a174d00314f229dc37b80830b0a014c5368735027a))) (q (ReplayFast.packedGroup 6 0xc602b8fa7008a3abc04085071f3e140c0018fa11f5a0f940148e81025a00c40208d570f7e43f40468f79084207540ed8f2d1e8a3d7c0cb85f7084618e410b861d04860e6a046c0451d5e01040148e81006204b402b8fa700063e841f287bf21fa02042838f9f0a06016c8db83830002074c1c9408180ae3e9c0228eaf00523a04074808d01021ee2046c0451d5e00a4740812d01d2015c7d3805b0b2e000c7d083e51f5a042c08682a300721cec2a5883d01031f1433840039f5a011475780291d0203a409680031e2a05b405d400380b6165c00180811f3e0fa402b8fa7008a3abc0148e8101d204b40208d5701c231c425d866d081e0234281853d24c60f3cade90551f320e4434985cd00ba0e8c1cd805f1026053c3e18f79021a076c8c282091ebd02360228eaf00523a04979805b0b2e02047cf8c7101c2015c7d380451d5e00a474080e9025a0104082811d2d763de40ed86bb1ebd0206001805b0b2e015c7d380451d5e00a474080e9025a01041ef85071f5a047404680e101023e6408782cb081e11d46e68817054620fc01c873b0a95043e0228eaf00523a04074812d27a6103cb52408d80523a040228eaf02da4bca001c003008a015c7d38eaf011a3e7c28384471c6200a4740810f1289047601893230e76052a087c0571f4e0f7c7cf808d88ae3eb2001c0031f5902061f7811c8007016c2cb80571f4e355c00183d907ca067c7d0400380b6015c0878fa1236e0204046944102c642c400192788103034c02280291aae3bac82b8deb01020fcc04080291d020114757811d01d204b40208171299904760e7824d029e017a087c5971aae0fdc0cf4081808a3abc0148e81025a3e64209860480b7015c7d38029008a3abc6ab805b023a3eb42838f9f0102047c0b380291d0255744ca810e8103015c7d380451d5e141c7cf8fad0a060f941f18080823f00a474080451d5e04b408e8e3100b6140c02b8fad024a047c7bc84211e5a3e9c2838f9f1aae014c0c285ad259e474c06c953f042a19ec10780011b66413c77392631e8a0e64b0986f2824b00a4619827d00a5047e02b8fa7008a3abc08e85071f3e3eb402d8029029e014c0c291d301b20f4208ec05b00ae3e9c0228eaf00523a0407481f5020b015c7d380451d5e00a474080e9025a0f941f183df072a3e847cc8f9f02da12fc7bc8105023e1f1c3dd811d230a394a08ed507267e109c8e94105808a3abc6ab82e7033a3d1202dc05b008a3abc01492f31d01016e02b8fa7008a3abc0148e8101d204b402085031f5a141c7cf810b0f7e016ca7e94dd0103091c7d0405b808a3abc0148e8101d204b408587c3108e015c7d385071f3e016c2a780811e2a534417d8f7907060472040c0451d5e00a40828e8080af011475780291d0203a402b859701023c5409294e100ae02040148c33030a3eb208ec00103a6075c7a285d91e590206040805780ae3eb2066c2e70725015e02b8fa1008a3abc0148e81025a00c40b482cd019a0544a208e311f5653bcaf492c301be00042718f9907c207141388f44819b015c7d082cd0052355c066890718661df4718811d02c6163c2c683c50d4207ec7f540cd80ae3e8478a80cd02690b3602b8fa100523a0477582cd1e2a033498d42cd9dd600a47408151009660449a4416982d2012a14dc0c31b2105a60b480291d020a6c77592cf26920364653429b82d2054402b8fa1031e034c14d416980ae3e840148e811e2a033498d8eeb02d20a6e718811d02c64aec2c74169808a3abc0148e811e2a0334074812d017600a46ab81678efa241a0a5c031299a43f401c87bf2aa504760228eaf00523a04074812d0a06145408e8f9f0f9603ee1ee83bc80af015cc0b8f1480af015c77583f51aae3eac2298deb01f6011475780291d0203a4096810b193a1ee420787af029650ac2c040fb9dd600a47408d5701f64b3a02bd81700ae140c0228eaf00523a04074812d023a1f143e98f1502ce5e946f54167ab523eaa0a5c3f5264a12e46d28deb088e0a6a02bc02902ce015c0b4814b1f5905a61fa96d52745059ec0b816c8297011475780291d0203a40968f150c5e02ea02bcfad30323c5402b8faa826b01147578029026a3a0205dc5e10215015e0148e812b5216046f5840f145624c2014c14b00523e8407080568053059c0b48eeb059a02ec0a580df0002034c71880d91bd600bc7c18fa707ca0f9c223807308923e7c1e7802900e2107c6c89371046207147a2441f82960b3406c8deb02ce05a477580bb01be00040698e31005e3e0c7d383e507ce111c2248f9f24c63e642098073079e0e443d9881911f90f9e0228eaf01de4d543d987c92b7253c40e98f9f0727416c7a2405780ae3eaa166cfab0296015e02b8fac82d33eac0a580f52c22059c7d695591db5059e0a581671f0605a4b08871524ba411c0a5814902d2059c7c196110e2a497415f91b5099e03d40c780d31f5a058c28e8edb06d24c5429385910b021fc4b2e42bf8b6647820b4cfad029605a477582cd1f3e3eac2938521008a3abc07781671f323e0c7d383e30a06052c0a48d57157e1c5454e867109423cb43e582bf1ef24e5c05d8108859b3bac0b38f990726011475780ef1f063e9c1f18503029619c40fa87c70f96205c41288fd1402103c223847b1f420b2e07096a482d3169c7d5414b8296) (q (ReplayFast.packedGroup 6 0xe0c1bd8013257a003408680388027058c08f80f906f6037c0c78109070200c40099329024a400c09a412587020dec08f912107060b4c16b86e522ba06cca34403f823e03e41bd838301be063c0a18109070200c40099003007e04b46cf8170823f047c0af8167021a0e041bd9453023e0494018801301f20e0c13b90071b8e584460b81719ef605c41568e8282cf047c0928381002603e41c1837b02ce09dc151803103be05c41cb8b4106c22c3a0b8c0df1ef63ac47a4813103aa0bfc3fd87bb137a04247414167823e0e040188013025904d65aa8b2706822d0208fc381006203e406f837b021205c40b38277026a058c08f416782e2037c07c8109070200c4009838306f627e413b9297200e059c12b8fb502e6315c1a28c1082e7408c1a28b5482e30e047fb415fa62a004c555815f04ee53620afc0132daa2a9c1c09017154609ac5448287154904b654f8a8d06822aa2087cf8f05c63d62086c37b251103f68928fb48027004c0a480f9261102d67d98d931f1902c66cc8a54807f0dec89082772051004e1c0838306f602c40099453007e295413b8dc6807f55dc096401384ee03e41c080df0026405cb6a818f050e58ca009c0b107060dec7bd8381008a02c405a838107060dec009803f055a2ca2009c0b5055a03f4058837b052a04340b88013036e07746e38f2f004a06449528eb102be1efc3f081a680270ab409b8f49021e0754abb8eed13321f043ff830500262cfa0b8d12120523d240df8b3682bf0ab41358999137a45241a18807050e1fac617410d81620e041c1837b007d03f6058838107060dec07e9003021a152401fc1df007e043a07ec0b107060dec7bd40b18702037c1c1837b02be09dc0b8804502e655dc952801f01fa02c419a8f3f1dba38b418c823f162105ce1bd83830702057c13b817102e5003695f800d11fd05ce73d8ea682e3371c81494532242027e04f839682cf0034328415f84ee02d40af82ad0219057e17182e507020e0c1bd815f159a514c8118dc7167e4ca4abb8e9e82bf0e041c1837b02ce0d7472c9121161a40a40af416787020e0c1bd8b2903be057e01f93b4816b02d4092c0f901be286205ac37b1d0639341c180b4823b021c1ea410f821e3ac207cc11d04ee062c1c080df07060dec141821f0abe049440d8117004a03e40e2815f14a2059c4ff8905224205c468f8173030a071c5a3417389ee0044388915d0c3505c6141821f0abe0dec08e81252c220e040c5811701ee0cd40b391210706241491580df14a200f40af8277003e02c407c94fb050e186c38884f7030a05a6bce941282cf037c141818b14a200f40af837b023a0494b088381022e03dc19a8277003e02c401281c51036087c2af94fb0706059c02586d7181e2a2c5aa8b6b167a1c9445f41679a3e2d0458790151c5e3aa476f8f971f223e544748f92824b059c141821f0abe0e04a7d811d04ee062c06f837b02be13e40c28163081a1e24092804a82cf0a0c10f855f0316037c1bd815f261e052e36e8d9a825b0cd414f92a4824b0114220811f9dda05cc741411d80960e0c1c0811d023e044ca7d871504ee0dec092812d030a3b6cb9480311f6a04d489090df253e23fc30d4135872e2fd404f8343168104b61c0837b024a04748c186cb043e0e0c38a84f7023e044c76d819505aa09dc0ef94fb006257ec10a812d0b5a121c94c862516fd04b61fb85b6824b062c090c55f00d9047e38a82d70de23ffc2d884fc823b062c06f815e821f0b9c7a4410d87020112082c57907624814339944d04dd006633d801881d3048c09384d701fa271a066c6d7009502ee9fb87350eba162405d8b690e0e14ba05dc0bb018b400c5b540bb96be2d0405d8899112642043ca91f5251a2d645b187110bfa0ec44198b652fc626146f28b10817720145b085890e6a1d7405d8b2910920a6438a8b410e3e1bdc5ad86950d4e1d74489891722ba5cdc24c8b1100020d54337824f1e621cfc39e82f505fa076c2a2838f04ea0484054840881772d0440285890e6a1d7429b970516d102362c285ba805300a46be877c810315440be40299df20e7401482c501020334069814906ea02ec1bd810906f24cecb3e836b04ba008c00f8263022e1c5404685ab0189023604680c59bf205d47d4408d8b2a465492e9391270a0892040c029058a0dd49748081020a02340748469018a0f7c28380d30212165c07940e98052034c162814906ea0dec08485b701d20eca085d15b17550416069837502120dec2af821f01d307a411240cd81a605240848259267602c4010801f022e0334372829723ae0dba066c3752edd03167cd81751bdd02ee65081751aa100a67d982c5073a37ec0ba802901760a8c16492e90702376205dc17500520524069881b022e3b0400f80e706fe02c47c6823105ca04c48a1896c811b37d40ba8fa2810336a40ba8eaa80b7148c5d74045800600c40628f148063000c6ab80311c62030c05e80c11f4237ac7af8fad0b5a3eac36686b50b4500c66ab877d000637ac0648fa11aae3eb422e85ad21c21dfa001c0571f4e016c0018fa107ca011475780291d02010404085030a0e14fc7cf80311ef20234066857e8063016c02b8003236e165c0228eaf00523a04074812d0062042c08682a31f5a00e4040850306f2445a046c1d503b63d147af827707a5) (ReplayFast.packedGroup 6 0x214a96936d1fd2093c0288e7e8297040c09a81ff06fe0de40068169029656940ca414b801a0de40cb825f0262401c0e0814a832f040c06c813503fe0dfc00692e7062a1824a2b4169820603641e88135097e04c40ff837f06f2401c21c800d041e06d416e81970c02073450382650c92067402292cf0b4e05a20dac13106fe0de4803800d036a011412f81c18882125454541b586f2040c06c836d097e04d40ff843903824a8caf88613030a192c0da80211cfd070609a83148363097cadd8260826304d41bf901702610656af889b68263040c21c80d906fe15f40e094b50149040e098819506fe0de4006825d0296089408181dd151606c40699256826306c40698135062a0dfc098819506f2003402293431516089472581dd2be2110441b41b1826a0c541bf8131032a0de4006805f0362074c0a58e4b268657c422082ba83a74864309943483630dfc0068224826b06c403881e7258604d40e0c37f001a1d6c0ca857d0cf202920d8c37f008a078496181e700e20dfc1bc89eb149e0034a9f95230efa15f40fd81f7036104d618881e106fe0de40069359200e04d4a6580450363495c545419586fe5b544f5831482970dfc022413586fe0de400681e703c21142098c00d06f2040e0fb822b0c8216fa03acb37161a2cfc8e18b26804b03240fd8131004a01d406c95230206514c944810928de184c0264103819207ec098802500ea54fc1bc91b52b0a337203ac33706720de432840258192036403a80a5004604c40fd802506721b94b10875f0dba2ac408195f70cea44140a5410381b202940119507029501d609881fb004a0ce437296210ebe1b7455886f1285a0322012c0c901b207eca91802500ea06c4c089611019254fc09880c9010e25cc9184025819203640fd9523026a54fc09891b5159a06540128103263a06d20cad331019104d60a7837903ce4a2418a4131819203640fd8131026a0de49a192892846548a09ac0c901b207ec09a90312a46021487583392bb6329c26d8e9a826b03240f481c082673afc7aa82e71f1504c62b083ad019100167aa8f711bf21fb40e98e4308560012064c22503d2500c91d8133016e04cc18582970e2a1d7c06482b50ea10326b1092d9288204ccabd814925d20894156830b03620a8c0fd96832be6392ca01872f0192438430f40c98e76165c0c6821f0ac2013c9a9952b07ee0f6409883a71efe3e047be8ea51bc23e1c28380c8826304d44228ebb1ea238fc7b6813104e104d60ed81d51e7104ce134838f280607ecaf9968304d20654372833904fa27e409992d9044a0ab4974944100024e1486c8dfd1d863d647238fc1005e04c411d827117de0e845f8413384d209f44fc92e9044a06c40fd81950dca0ce4af9813525b20ab41c794411f1a139c2c0821f07b200046f18f3f1d4e38b47c4802f026609c2002cebf1bf23ef47908fd3025e001213ec22503d257d465e4195854a09f413481fb280608940ca9611071d06569eb8339032a06d436e807513350ab696c81dc854b235c13e84e11fb909f611294031c9607ecb41826913f20b74b99861a84df0d140224269844a500c0fd92cd06660ce443b83791ba2012a12ed045243203dc19a425980d2437a12bc66d2bd2293c07a84f126ee018c43f843e849f194c32483b308d9093612684f921c24b0c19291d309fe0b12126c4f9048f16ac7ee4243875208fc25b84b5009908fe01d85c082bb15840ae4217876219cc902844307ee4eba104c7352619077e1af82950e4a457a0e7c72313f9071638a90af0cf61c5494281c503fa10a408984aa838b19ec9428227045606c405080a300c20af20dcc4cf002d069e0c5818d08c9067e33791730bb616520cec5f505a248620c8d7a10b82014a0c7ce511f760f6c7e4417386160a1c1aa838f0212292c1d4806b04620dbc566829702920ce48f0864481770a1c1a480b680d702ec207806b0752461c1ba8379050e19bc2ed936904d208ac07089f5302a23fa05dc06b0c32461c1bc8695127e1cb414380bb16b219b40b986bc817702ec0f9806b0752461c1ad86950c1a1cb414396d5031e2d545a18b4d0dfa19b433186bd01c260540248fe32eca0a4c593418f817607cc8c3835b0c1a5b5414a818f16fe2ddc37e86632eca012a05dd18706b64094b6a8b23161e0a540249221163101ae0c7918706b624fc30690252daa01ac0c880bb052a06e40d3819d16fe2c4c0cf8b7683731cb4876897b0b120b620d3cb9917422c5c0cfc6fd2d990676b6a860d127e063c03580bb204a461c1ad8191033a2c8c5d788b1098e557a0ced6d5204a183449f918706b6063c035819101760a540ce86fd174e35bc024419d8cce1e9490581f3163102ee5ac8b6b16be02ec5b188dd16b906465aa8b0f16862d045a681f30dfa199c8c687a511421b4487191d9169101ae0c88287067a0e3c2ed806b01ba0c6a0c8c72d062646920c7c2870d2a19b435e84b30c2e0134396861902e7469422740158b4a00520b8c1310841032606486d880d70c2c03541678dba0b0a0afc729037104d63af8fa4825b06142c04125880a2fa208fc75f0ab5005e00b9404821b16bc2bb4109870e00341c440f9903e0a9201fc3431fc100c6375820c802715942b3805e801b0dec08f9121070203e41c190e1002600fc00682872289004e08f80f90702))))) (q (q (q (ReplayFast.packedGroup 6 0x9940b18efb00b644dc0e08b5f0686077a0e0d00302b2016c85f90bd16b2198c90381c084cb013c2a8802483eb2ce41a78bbe81f703ec4148dde81770d2405d419da3ce4cec2e04123867a333461b404fa006013c0b18a4f0b0a160c028812317622e140ce807f175906768018baf211a5e5c1a288b316621e541a7812fa51a2e9a091d003009e058c0ab85850b06048c5ec8b9104ca0acc5ea41238b0a160c42e8123215a101c86188ab25ae4a34097834f16722cb40e49797033904be2c18bbf17120724bcb8bc082472e4c2008575218622ac96b928d167e02fe1a78bc4809f400c02780511d82048c801850300a2013c7608ef901de00a472285971e4602fca4c812f2a89048e77c80ef0a06165c2d685ab1faa3f641f281f4809f400c02881b50286003400085ad0a5214642818597031a048c96a873b010a3f54067848d1fb23e34014851b009e076c09f85250a99048e8018051036a16142d681430a52160c97481231faa4b3c00f83752cfa3f347228449200e380a133d1b92481099680180510e6235f428441c38ae243241e685830385098e34c96d90cc24c0a0efd003175e2ec45af81df169103260438329019109862e187e484bf1334a8f831c84bb08c418b8b5116022ce48ce93108127116c049425bae264ffc008411d8f4e479c08e955684af042c77d425183de123c983424f868a012a122c6a5161d08a68018bd50482012c11480391a7e0914120804b045234fc01c900317aa197c5eb804506862da4944834f06b630a49348bc08453400c5ea804b0cbe08a45eb8b531852429c51788b30dfa1bfc3ca8bc116762f7c1a78b6884531d74025900317aa197c1208bb90452322c1b58277006e07dc39994770efa2f241128d6d0cfe0cf41aa8b7d1676122c9fe422996a62c841168b6925360da41a5929716764ef48498345179208a47a14245808a0d0cba14241848a2cec127824117ae1c3c5ea92d916a65e1ca1b88b30f2a0d3c9468bc0849f2da41228b3b0e1e2f54124c1ab00950916151824117ae012c0ce8bac84832eb43ab804920062f5432f824516761bfc5028345114e22848718249048249ec5e48b5325ca0d5c2638b9e84831614120424980922f5459d86ff175a00fc5b442458092400c5ea929b16d206ae1a181aa84832e7c2c390b5171d08ee4409123287900961a58024844315e424d970c842f02c45a842098ece1da436186c50c5a122419042058cbe011c5a48b47216a2d120f5c5510059079e97482a90251054e0a9874f278d047634c811c83c33ecc11e8e4483ab085c24f920483832e9c0ac8b6283570d5402241418aa21652072c583079a06acb39853127ba137a05dc00501ca02ec143864502820c2457e40bb852e0a1c0e080e501760a5c00286450672268c1a7866f2c0a5d2472592850d265534043862126be0fb41fd41c180f201c40e98a0e81cb02ec0028287052e1c541fc80e5029a13740e98071038240d472a41c1852e001414380e50c8a0ce407a9109050e03942738fdd052e001432283390ebe1f6c38a84170381074e02f82eb0a6507062ca90b1279a36f2072c3f901760a5c38a875f05ae283c0a9805f01ca099c20b804b266a3c92072c297000a0a1c32283390e2a1d7c07281c10b7a136485893cd0639070600280e50aa218e4b0340e5a5b2092400282870c8a57242a88297141e0fe416b815300be0b6c05d833901ca070437185950d2e17ec3b841c1859e0902072d2d90aa2268c3af85bd2eb213642bc9213216209040728693044105f671d8052813b05ec7924005800a0424a228309063500160be81d300b20a5c002809d01c20de44fc82d507ee07a42e3409d808a3c9477d816f009500160ea817d03a61c543b7829703c20014184844f0b9d00160ea817d03a6016438a876f000a27e48da980d1b5a027412b81c083c34b0c2e841d582fa074c02c8005004b0094274405980b2163a0e9c17d052e0da4a1d81090d96511418484c300be128c2c641c189d2435a0bec209000a07ec14b833903a612dc25484b306a207048d985910b0205f20e9c1c1052e07ec19c91b3000a074c18385d113f21ef48f082bf094a05f20e9c1c1052e07ec19c91b3000a094402f83e9094609120e0c309159a05248984141852e0ce4917814113f100161fa8297000a0b5c0a982db03ce017c070816d009500161fa82970e2a1d7c0a681c103a6139c0ea805f04a2038406e980509d6044c20b851f0a2650bc0f0833925b21ab46fc8fa91e4205ec00241e18cae081c10283fa83ab0a5c9f285d08383070419641d3a7ca02ea0e0c1eb05dd06d69748f60833b067459d81b502c603440e0857b1df107060e08b3a836b4c545ea86ff068a06d20e0cbd525ae22847ef8345083a2e3c0e08b5321a615cc59041c197aa0d145b481df16a506d620e94290f322e3c5cf910f25062f220cecb3b0eea00e40ce8bd50dfe0d1420e92d728521e648878b8f11422e7c5e48017098a30a4936419da62a058c0688efa832f090c4824195a442012a0a7c4cf138d02160a7808482d334fc025414b914e22d4938413590ce493208ec20304c6096c1324103a4ae02c4587408586f20dfc042811d020500960068024820704d4042837f06f200340818162826316b48f04103a8a632f2042c10301b210e409a8131097e0db41e8814b0efa) (ReplayFast.packedGroup 6 0xb0c5a281ef06c615bc5c741ab83560b0a0f7c2c302e62e3432f81ef16b637a402541ef858608c43ba830b0ebe0a5c1a480b32af62d140ee92e921a622cc3ca81ef0b92164c94681330e262e220f7cb4522fe470c5c541e3a5122e3c0f08b93168a2cb40f18b15150e434a0f1c1e103de078c5c641ef8ebe0c320f1cb2d168a2e4c39296d127de0b0a0f0c3690005076e5c78a1f171a1dd45a28e0303b62c5465a936d0879076e37b8719135a434c1b18b6f116642743ca866325ae2e245fc8b2c838f0fe4328418f8d3600da093c4e9031e4a8c1ad920124f61cb489e886307160dd402581270dae4eac0e38b2f162e57945ae408d800616142a8808d09d1074e516804a832f15840cb41cda8522dc20e5d0b70f2a59c48e841c58ece1da435f926e83870564ba781b5a0f208220d4c1f704c506761d485b4831f000c2ac80e282cf219484086a70d42352c2c4825516ca006e38d801a828b0bbc00141418146017a09bc57903d6071208eca0b23e5046e38883b110660d3427b41038686011207dcd3f023503ce034800281ab42dc3ca847e816b1134025407980f236e45c1407980e62d142828b8a80e714fc32f86f7284a49245d44037800613d43c5402184522f3a001c037000647dc890922b0eba0a04039856901aa16b408e9557051a276c0109456806f000c8fb80370b56157c2b19121260e00ea01bc079006e000a03cc0032e461b8c8fb81850daa13dc351922b0eba01e41f7955701ae12f4101841a80f348ac00191f7030a5c8c03c8b510daa27fc3ae856b047e59f40068021040654e405a407993fe000cb91922b224232ac35195f1045201e42cb8b9b12560b2c5c1892716ba0d64047c343009501e6001972323ee061436a89ff005a48ac89083d70eba15ac6c6407380061a8c890922b00e601e40478da281ab000c35195f122421af472a81e313b500ee053838c800700ec8ae86d521be06144ff922b22420f5c0019187050e0e3496280d524ae05047e640038076457436a90df0b5632ac371818509ee1a54006804902c61e3c001403b81e600ec5d540f3807644844ff922b163e2f1c5c68b9d22c621ac3bc8b5081ab06748f38250810f1d441fb9196807727fc016804901aa03cc274803b010e0e72079d22b13fe00b40a2912100920034079939f25124cf40e68085020503ce0068001009248ac4ff802d028a44840799257036e03ec02d81e503c2280c0c292a3048103ee776823d1c2103ce5888b17163a2c6483a8b1481ab059c91589ff005a0514024816301aa4a2404240d5801a27fc98f91212bd207340814087a45627fc01681452242035411f80f3263e021c0b08163001a57a414f9297039a03ea079c9ff005a035411f818524560514025800d01e644844ff969b026d03ce967801f0212071404240d593fe00b42d6816713fe4484ade80dd245603540c785ad030a165c02481b51fb23be47608d8d01e5059e4ff802d02ce058c01d804918660cac075416793fe00b401d912128aa46d40b1939f0092048c61c950b039a02c41028772828b067499d803a82832c5c58e83bb162904e6917960b2459038e04680e2826f003499e80fb86fe040a077c53f04523592075c369261d03962bc84e481c3070c07240df8dee4fccb5595d681834d748e18b10817b1b8427e40adadae0504734408b839202b411f407181a2012a017d76d2c3a0cdc19a864d040e0a7c6e74029845a012a001c023029235f477c80291fb21494722808b1bf600bc0ba80bd0006059c18e80a51f1a04fc060807101c2037c7ea800107ca076c87e87910f961ebc1828ec11d3603bca78829b1f9a08c42fc81ca8183003418280291c1e3a6a052c2c90109022e011801f1c41008e9678f61058a086406c952d000208741118211014a1494011808b049a35f477c8e891c8a3ccc52280eb0182075c07d813902a2527c1f881ff0ba607bc0d48f8d0fc204dcac341399d1235f47ec813907ca0f7c7ea8fcd1586419207dc2a3055e02147c6401f803e00ce0278fdc803f3f74a2a8ec1003e03ec003d52d1c8a086400080c10b2e001c06e85a9014a3f6410e80231e66551c01981d7058e3f32003cf2304320004a9685250b2e3f542e0815d09d63efc01a83e1000e3e3416481451b4103ee06c814919ae029200fd52d1c8a5154760959701b2052409885ab014a00347ea8fd9003e07f407d81171f9a259c1d7918307da074a182d2e905890bfe042804a844f190432a822685df1a5427742e5809e16da171d28d27e631f20aed00302b9016e801805a85bb400c3274051a006014216dd0031d6d0b66801898285af400c54c412da00604b2168d0032ea10b3e8018958859b400c4aa42cba0062e82161d00317210afe8018b22857b400c5ea42bba0062f6215ad00317950ace8018bd0855b400c59e42a9a0062dfa152d003178509f6801858084e31c949b54269853e00aa132d00316222c945878b0d1cce2c8a07dc50701f507960f28ba88287400c2c08551007503a60a48e2126125a0a046c08d0286161493d88050e6a0de4b8b80e90e22186a090c56302410706801961a81a307044ff8369009e07047ee810d1fae27fc1ad927b2c0220142cb81631df6042c23e80d102b215e45ac40d1a006016c2818933125e2d7c58c8ba90686274c1ac8b3125da03420e0d003009e)) (q (ReplayFast.packedGroup 6 0x31414985ff054a1c0430182b30cba1824397801905761d543b9872506be426445b88b510ce1fcc32d85d70baa13140d1839f0e0e5c4c17a831300da016c11384fd067a0ada02dc707017a13da016c21f09d100660d5908101f60acc0b582bf0d0a1dcc0f1927b0ee6075c02980fb0566016c0f3869b031e57c42c482bd2e560b2c016871f0a7e1d5c2638019054a2034147829501d6031200cc0fb0566014c15e89150552100c34d873302d61d7433983a5003207e420584d317f21c44150825f1fe5079e3b981ab2102079a02dc16b06d203143b982bf0096016c440880921865cacb88948900fa11ac165405b86d2016a0ebc1ab210205ac15f81e1018a1dcc0f992db266601f4165972b0802075c11d41f38ee6079e07d82b302d60afc34281e3856a070439485e883575cac0d580c5109e078c15491b102ae336a0f1d72b035603144278369074a076e803924b00f906ae18b880702d60afc025805b11021dca0b5c16b06d6000a0b5c16b23c60b2a0b5d72b035632ac97f816b0096409401c41ab818a05ac1569025057a1c7437d8637009505ae02980fb0566140c016804b25b2016c0b1886301de3bda07dc06b02d6076c15f81ab01f6012a0edc1db05961dcc3959421018a0a54b9584c702d606ac2c6875700a61d7403582bd0a7e078c15285c30df2098436982a9107619b4963850d076a15720f1c5fd284203143b9835d046205ac0d581db0b1a0b2cb9582b503821a2c0f1806920523d220f1d01f0552476c6b397be83b75caca1080c50356162403e87730e6a45741ad9737057e07cc02590d10645075e02d804a83575084025816300b63bea0b5d421100a0b2cb9584c70096000c34a80c500b60dac0798773057e1e3c44090110551056e046815b05662eac5bd90bf17a5056e04680f90cbe1a0c223815b0dda012ca0581f682b7023407c816b2f46056c5b9416b811a03e40b597a316e505ae85f89ee81f30aa40b580f881031544959804b009e4ba4040416b80f601f4154815b88fa05aa03dd1950aa2133c39885010786160c81d815b00f612720b5c07100fa15442c1903b1fae056e24d810d03cd03e635380210576076cbcb405d80fa1a0c07282bb0596017415496f12e55017607286a701f20084165807d05765e5c45b88b510aa2194433805d0e2a0a8c0a28579081e1c8c3aa82cd059e1a0c5fc82a52c66170c32e86f910c24d2cb8e922302b6150c2a084c50dd21b8c268816b090a2744a768889143a1654af682e11d6503e607282bb0596051407c807c80bb05142bc80e505760b2c03e805d01f3081420c82b480bb0ab420782cb0e461d5416786a700421becbcb88b7116a219c4328855029e0a9432e8861269603e40ad89b30bae0f8c2a184c9090a075c02e414f855a1bec27240e5828a01f434186a7035615e40fe814f03c6080cb4a8723116e22d445988550f2a081401080e527de197cab8833d10ca219c59a88612bfa1b3c4d9839f034611e4135939a81cb1bdc07242058af20ba2101c65f165e239437f824f284d078e0a781fd028a06ac353807d0406078c4508fdf22fe5a5c01041e3840a471c45990b7227e15e40f14205a51a2e62101cbf90355053e0fe807d029e07f403e91c7116e22cc84090b7227e0c9a0fecba3028a06ac32f807d0d4e07f45e28bb1040617fc72b8020840701f45d185950e2215e45e683d713c107f637e865f284a2ec20f1c2e913dd06ae03e81e30356012c5d8913f218622ac0fbca0517c64a3459f8343178a0d3c5b641e3835601f48e388b3216e44fc5b991c703b7428445b41ab974601f45b890bf1729051603e814505962e8c0a7c65f217a2e520a2c07d028a014c03e865f029e471c5d88155839621f453e414f916e219453e414585765b7cb9541358ebe1c5414b85c9029e27ba03ec14500fa06ac16193f31152420409a8369168a07bc0c78b15130a2e2a0a2c07d03560b0c9f988a11fbe2e4c8538b4480fb05140ed8b8d026a01f4a10860302a9076e1618b8d026a50845c981db009505165c68b83035604d41619421028a2e4a0d5c13505861bf437f8b89069e2cb209acb5b05862d1409a8b9302cb45d40254135968a2d6c16181ef162a0d7409a89d3165904d60f78b15168a0b0c09a81650dfa1bdc5c48b8f0c1a0c2c431876b171905965ad8253058504d65ad808f058501f6161804b00fa2e4c001808d03c20dac5c18b5b170a2c5418f8b4480fb01f40d5813502c906ae5c182c3165a1bfc0a2d429170901f609a87750096154402784e9031a01f45c78165028a15e40f18b6e82cb06ac5c641458096013c0408551026a2e341618b2d0b32206c502920709f222a488a8b88826b04d40fb8b6e826b05945c781450aa22e0c38e853b058615e4257828b0f1e268cb09920522ee0e7c5c488990cc604d20a2c1f716de12bc336814503ee2dbc0b28b8f17261c640fe97352dd22c520fecb9303ee2dbc33684af0af205945c781fd067a39a40c5800d08e61e3cb96961283fb22cc3ca88b510aa1c6416186f7231a03945c441e397260b0c5c786f703c507de1618165171e1bdc0fb8b9303c72d1470181e306ce26b458a41f783ee000a0b2c16503922dbc5c18603032e2e2c5c986872de22e120fbc35b168a0da45ad8295058606545c241ef86d61a8c01b41ab809607bc0d5975483df) (q (ReplayFast.packedGroup 6 0x2e6a005c287001600eca2a8373001a436c7da8219079202f201dc00b06fa0dcc19e80fd16a21dcc5ab893d168d002e029837d06e60034143803d0aaa002c7c78fb5018a154c01d84ed069223e2062c557007b003471d803d001a38ec143837d00ee285c1098ff3232a570205ec34b04ee536a05bc05300322e7409e8baa81572d946308c671362318a053cb25162e0eac15f40a585ce3a4204cc019057502161858084811701640198b7d0e82199c040807c80b701640368b811fba47c40278ba2803f003400f86430c9641847ee401f803e016c8f2804b01160d0c21e8b588117016402d8b7d0dee091c036804506ea000c5c09429083a2dc40d0807c803f091c006804b011612bc6c3801f0045022e2db82e5033d016e02d82470115016e207804b00b6474ca9f92ce80b7103c02d8dfb2a7e007a02dc045081e02640ba8ef902c642c4b08800500b6441494c408b80b201b47ec800d00020604353833d264222a4455882d0fa2400420a808b020e012c9748ec1014a05fc020888b1f1a031c9a2408b80b201b47ec859707fe4c8445090e31d1203b4454882d082a103c8d891db02ae008c8a5405983921cec0cb8058806701640e48bad17ae00cc0868289034e2f04331928d217a228403e8fdf01c2443c5e440338066012a02cc05917ae0ea42b083310115016602c810d030a0a240ce81a7173e2eb473b8bc080b30a1c7ee8059033d020604086f7032e5084036880500060dac025942516ba2d1c5428b168103065ca10806d0802000c1ad81d316d101b6036972700f901b6040806d2e562eb437b8b95014e02acb568bb081572d7c37b800306b60dac58c904b0095029e5d6806d2e56020405394211761029e5ca86f72d590206036972b175a103c04084a501c22014b868bb1175202ac5d38a4316910206036840f014e1c4404080ab834e050a053c07d100a01b45d8868d175a1c64b9586670dee2e9c2e180ab0e2a2cc405b810d0ec6012c454834513aa0a1c0539264816f01b420785510096013c2cc40ab80da2e9c4028bb1175a1c64b9586f70b8601f4402840f17621a3404091f3021a050c45488a113aa3f7c84b800d014f000411a96d9163101b6b958b7300da5a4c5d68bb10e3212bc37b807d014e0a242e0853b20a25e5a053c00d0f1e1a643498b191752470c5a4406d98062dca02dc1a70175015e03e92db16c900b605e802d0c060ad44bd80ab00b60064165805705525a4c0d482dc80af006415d835b219622cc85b91db2e5500b6053805300b60d6c016853b00320aec15980571ff20aa202bc02d0156029c02b80b70ace1594036804b067e03140fd95f301460134c0a838e8157016c1ad801905760d2c02580ab018902de1568355055a00b406980b705060a1400940d3814e0ab406982bf02e60acc029805b06b600b40068151302a478406c822503660a9432e8e6300320aec6c58f7709160aa2069c019057608c4168805b06b6012c055c0ab2e5502be185863c80b7006402d80bd014e163c7da405b80b61dcc3af801905760d8c15f830d0566016c3b9801905760d8c15f802d017a034c05780eb08ee1584c0a838c81d70c4400940d380320172057c27f015e05da05ec5550059016e02d874f0059016e0628773005a042419e805b057e029c13b838d302a054487092c303fe433478040a78ac200b202dc295003209c415d402d80320aec016818f00b603ac016405b805a006415d877306be031407d8363057e02f41ad805b03561d7c2e4820106260c4439886f1053a14d41f68a51014e45040d880d2817b00b402d8019057602f40b5940f0ee60d7c1b180c5057e046493c8dcb0b1e44d20d5d39f28ad04663b98019057600b41af834b018902f601680190576046432880bd0ee5063e3b9835f018905ae3b98651005a006415d80bd86be0d8c05e80c482330c2c188831304860acc17f8019047e0ecc02e402d8232068c0258773005a185c1598613054a197400c82bb00b60ad43908755246e0b2cb9584c7219622dc45a8867210228dc2eb8985055a1b141a382d082331dcc0168613054a006415d805b056a1c842e28755246e0b2c08c82ad05221c04b9584c7248504661858fe306aa2f9205ecad3057d00b63b980190576016c15a8119232a0b2c86588b72102261401682ad05a20a5402583472e5500b602d82b502324654165801905761c843439585219622dc84085e707720ed4806807d130a057c45990b710ca22d43aa82cd059e0a44383972b098e196c152860d0c2a0acc05e802d00a60c0c7c7933d05ee38ec23c85f10d5e37f40639474817b0b2cb9584c70032163c05e91d90551046600c82bb00b60ad417a830b009a0ab414887f9057e05ac0c788b50fee04620c7c0190576016c86582b482d7006415d805b056a1a1c165939300320aec34388b721024034bdf807d036e09e207dc77300320aec1ad83630272080415f405ba5e20ab4397801905761d5430186090bfe0acc152865d0e02016c3b98725052203ec84c88b7116a219c432865b0bae13140d1971306961d7c159801905760c4c026874500da0a7c14e95a5044a0f0406c80dd055208fc7f8805281f7016c3b986090c16006415d835b06c60afc34f80fb06260134053909126ae034e069838481f7016c075c35b0ca24c3a05ec21f093608fa02dd2f1055a) (ReplayFast.packedGroup 6 0x58c043810b006a286c205820d05424e8ca6b40358dd21bac03340319fe606b487381e9076219cc9e3849f05420284b2e401580163fcc0f483b10ce6184c018801500de0132018c05f093e028cb2e401587620692005cbf91fe607a41d88673081e0154032881b00621cec2ff81ad086e004c175805f02560524088800b2cba087410a820f08c246d400a82d70096042c7628ee5092e3b8a00ac1ad0e7619cc207875f0782118c233902d1c4a386c2e584971285002e02a80311fe607a421b80130236019402f811105d606b42ff8bf910360ec401a81630ebe07ec1e0801508b240b423782170016032201ac05500623fcc0f484370026046c217806500be04440a4812b05d606b45fc881b08060ec43888041131e0b5c025810b006a083436f87508083116422f956d08dd00d62888ee11d8a3a3476c8ce9006a0f8c02089cd292e3b4a018c0551fe607a403286230d3a100c5fc898f05ae021c0b18030810f1b7c106804480632fe402a8ff303d20194311869d21ce100c3888437131e017c16b804b029a00e408d810b09c2019c0188ee880cf33e418e406580aa2fe41d88ff30ce601dc1fb965d043a083c08b904901ee025202ac10717f201241d88ff3010e01dc1fc83f707da180408d85790112412407b809700ce068c03280550566012c3fa80aa812f087410780958672024e16b8044810f3fcc0d681e907621c440438579069a13dc0a6814103a1021e7f981e9010e188c0d6804917f20ec438880950126018c04485ef022e0f0473782d7009617745568039043a354a04acff303d2188c2f283b1081e1ccc2f994550b1602247e78fc102220efc2b68302810f01242ff93ab020e2fe47f981a30e220acc2418055010e0224049872d012a314461f841d1891025615986ff05220ae43f988a724a5024e07a84cd023e1d74025858b021633da044cff3035a0ec423093010bb9021e0248bf90bfe0154159834515de2b5c5e389b115c901a61b4803a80ab307c6118c2b1362306a028cff3035e07a41d8867300a227cc27c86e909a601841fc8063240a110c06e80890026017c87d8563209e39ba028cff3035e07a43888113022a018c08281d480932fe4024875f099e0ec438880510e6253942ff88cd15024622028c049099e3fcc0f483b10e22014427e80550dca1cdc3118077209207ec032c34b067101561d884cf0e22014427e881b0ebe484408f831d248201dc14e81bb0bde0f02028c75f240e133c7f981e9076219cc38885530aae43ec02f8737023e0c7414e806505620f04a2180a30d3a5ad4a018ca50656025a024c0491fe61c441d8920717f2014429d82d7179e0acc1538b5080a3133c27e80510eba1cd412f40519246058c01c825680932fe490384cf07623fcc38887310aaa53942ff925d1036356c12f92410c92194c3ae8bc70b22305422b846920fa2f4a01fc589037100f601f804a806700cc15e400b809601a413b836f06e600340058199008a277c02880490416086c13b8283050e00f4034835b04d61d7c9eb962106721b7437280f713ee008447c874b151201547f38ff30bc604ec2ef84f10321015659a8345054901461b9800d001608540cc404986e60034005819901b6277c0228377005a014410a804880a30dcc1bb86d7050607ec19c80130ca1012608a82d5038e10ca005c00b06e60114006804900a2048a024c00d00160484274400b86e600340248dd10796002a024c06906e60034024858f008a048c273817d2b5202746fe404982c600341bb837300d234948da8049008a30dc27380f50ebe4ba402a919b2b4214c202ac12d02c2164421680928093011461b84e701ea058c3af832f02fa025409684f109e6164422284a108e100f61b9804506ee0034786804b04da3e340b7817b1dba378cad484e721e608fc029400b801a0ddc034800b050e01146e8816d13be30cc13680db26f210d410a82d3007a3a1c692934f1d0a39ac7328dff0a4a0f8415581d920e22cfc59c8a1f055900f60bc8f1d1d323bf46898f1907c21df470e80c302e100ee01d872d00065a2a01dc7750132000c8c3872d0f0e1a8401d803d00922d9c33e865f00a601f45af84010902072c418805504cd01263969723230e44843ba804901322c7c5e392ed04b90126024872d2e461dd404c8b190cbe4bb4598889716910126024872d0f0e1a843ba809900fa197c0aa40498006014a01ed2a30eba16e201dd2a30076146439687870c9a461c89080f102720cea01dc34b0e5a1e1c350864d22424ca419990b10de21554baf8534804f0524a95954123d2009ca28400b850e00ec19e800b004200b401e80490cbe247401d819b005a197c13586aa80e7197c5414049978e2f4c88788b301aa2eaa01ec00b004200b42ff803d0cbe198c5df403d807a002c010872f005a00ec1be826b067a0d2c13b87690092104458f8681014e15543ac404996ce2324454403d8016008401d833d005a17fc5e2918d1142403c5ab834b04ee0d545b688b104c9002e005873b02d100ee005803b0e7634fc024403b84ee0a1c029802106e64484005837d001a57c401d8939132640a410b403b8e5a23fc04397a10e0a07b430f83f30432111413e400b86fa0dcc19e800b04b247e489090292a4e4a8ca0a877504d6014c010809900fa00ec0398fb5021e2d4201dcb9d0c7e)))) (q (q (ReplayFast.packedGroup 6 0x6432f86fd01722c9a026c7750bfe01d2020c019164e434c4598795231a024c59a403d8a56006499588a11fbe004c59390d3161900b600c86fd0dfe2cd459890e706a62caa012c019003e02b200cc019005a00f200cc01900a20ab4012831705a21dcc02f82a9008222dc8408061018a261415a8065009901463b9805f0552006402088b510aa00b4053404180c2026439290d3057e13ecb42807c8033017c15487730132006401682bd0af20104b4b82ad01321c9445a88552bd6053c152404180be0aa400c8579005a0af418b80990ee61c9414b82d1069201441b1932f0b360a9200cc77300be0aa403682ad00ba006404c90a7116a21543af84d501920a94af582bd0b920a740208207069602849b340c980be0aa43b980990ce60ec438884fb10660afcb3991c30569006604c8053214e22d442a88b7106a5cac340801900fa1644200848108960ed44b280a7ae0a0af202ec0190596017402f82a901321dcc85388b500da0ab43aa87252e56131c51b82a50ce622dc84086810ebe13ec0fd904f056a0704bdf406d81321dcc85388b72102017c154875f062e006414b82d103f619ec4c282b5285e413c0a2405f80be0264b9583ff00da014c0c188651fe101b6b95809900be1a0403680a701920d9c80340c980be103c00c80c901f201f2064c0990ee60afc0538583069607ec9eb83392ce60a3c37286f105e60ad2053c157002602643b98725057e0d8c04c83c72e55017e02f83ff2e55017e02f82a50cca018c02f82a50b86031400080990ee61c943aa80c9057e1a3c1b1932f069607ec11595f7116e532c0ee8875046e08cc711405f805a0af404c87730e4a017c03b80c9056a0afc1b1932f069e22d415687f705d901b6b7882ca80d3031403480a680a31a9c028400980da0022075c6a702b5016e02d800881030204004408b8116002200fc01f0011016602c800881d3565400440e78d4e0b8a071c6a701dd02b6056800881c30bbc00440dd95da002205dc0bb0011036e0748008804b00940044005800a002206cd7270011002e005800880d701ac00440d7834e0022069c17300110346353859c819318ec00440c783120022062c2870011030eb6c80088183064c00440bd8c8a002205bd0df001102be4f8800881572fb400440a78f1e0022052c2c10011028e57f8008813b2014004409784f6002204ad6070011024e306800881134fdc0044087a03e0022041d0ed001101de2fe800880df180c00440698d2e0022033c69500110196349800880c719bc00440618cda002202fc669001101562568008809b1af400440498dee1bfc59d4041853a09a2019c06903c24a6c8458039009500860198020807b0b6404c403581c6000a012c3490009002e34a878e8013002c0048bab05661d4c03e8035004a023424892db250e2e745b38b51178e2f3c26382950dee58a4b984035801601f400482b30cce198c5bd90e7177d0096159800b00fa002401290e7177e1bf41108b9d17a650a45d5402597560acc01a8b6717a6002c03e8009007a2f3c93b8b9d0aa2160c012403d85662dec3338bab006a2d9c5e9800b00fa002403d8b9d23b6430c45588b90096494459c917f015e4b641ad8b0a806b2f4c005807d00122eac159803521ce08845df8e77173900d618b8bd317560acc5bd8b51182a1c9497b400b97560024159800b16ce00d45e9800306b62d4414a8194806b002c5b38bab0566464c025400b801207845e98b510e4a2eac3af804b00162c7c068836313162e72017c401068605640da95ce802b494c06a88a11166438c260877680130acc5d5801501aa22cc01a80090ece2284871802f17a6003c856835b02ae401c60a402f85662eac3b388a121c600bc5b383690f1a076a017c2b317561d9c45090e30079005601a8009002a22840178bd3056601040478b6680830acc94d824f16710056159928d23e60052017c33d05662eac8718fdf215a003c887815706320d6c5e3802f16cd002601a8bab05661bdc37f86fd179e2ce45df85550012218c2ff8b7b17a610ec5e34035973a01040258b6705662eac8ad8343006901061598bab173a01045e994290dfe1bf40fa404180d202dc5e74035836a5222018cd3f020500ae06085ff16c900565bd8009177d004e3af800b8696020a004c6731fe60ec4024800b002a06b401885790012134c268806100c610a4050843f07ee518c68895f306960102004c0150092002c01885791fe606b45fc81e9076219cc38884fd001217fc00987432756028c09280351eee31b4a2180d70082047c65e802b149a55b2020c04b02c616341e440359fe607a41d8800b0e2213f4004801301461d0c2ff80310af201240a98015035a194c03180ff115e047c025902d0b1a042c5a88e79014a3b3a004c3b100161c4427e83f9002a012401885791fe606b42e990fb27464f1c09580410bda1ccc2f980350b16018c2128e8b1f9e3f040c380e70011010600a800b006215e41d8871109fa01249e38e6f07f24e8c7f990fb035a2fe40208f77006a087405086490bde0c741f5810113be012a020c5790ca6018c21288af009600e41e44035802a002c018857900924f1c7378bf91fe63ddc253821d012500c67f981ad069a27ca00ac049002a439c201800b17f23fcc0f486730e2206b401880770c461a744c782d70096) (q (ReplayFast.packedGroup 6 0x6400b8b6d25b22c940698bd718521bdc00d88a710aa32140078001002e2db400a8acd0692001406280bb017a036a00dc019251a02fa00bc2490031000600b8033002a000403b927b16c6012c035805300320304946818111561e5c95380aa802f0054035800124f60064018804a800300540358033003200a4235807d00022da400d8bac800300a4235807d006600640008b6500362ea2000c015002e00a48f1846b00fa03a400c86f700561cd401988f70002028c5b14001837e0d6c062800100ce00cc3ae8715052a094c031833d01c226ec35683f71da23d5c3fc809b11aa375a015c03300322c4400d8b188053005c00a803300a600643a9802900fa07bc015802f0cce4b4c1fe91dd11522d745cd9013162d00be03e81ef00ce00dc1ad802b018a0004019875d005e2d74493892b17362dc458b829500c206fc04893ab2d36388c3fc8f4b01520bec17e83b704e900be00c86f7005e2de45898779210222648ab402f8a7e006437b806700c2038423c805522ae025c44d87970b420604063402b80d600cc00c8b69173e2f24590877910d63fb404788b08053005c00a806b0066031400c808700522da45cf8b7d052a1cac5d684c71412278c19e80dd178100a600a80c5010e005c01980190dee1c7c0148b9b16ca2de414a803f23e500a600a801700a60314043801900522dc409e8b7280531c7c00c86f7018a000433391f3061e22a445388ab0a8a14fc2a3908110aa1e5c493892b130a09cc06580cf0b3d005e00a806b018a014c00c8b4f16a61bdc0148b47002e455c03e8893010e1e549698b42805300cc5a0801908d601f45a4801b805e012a00bc01900d62d4c37b924e802b014c00c80150452005c00d80290056011c03c402b8036005411480291886005c00c80530056038c90f80190452229c42a9176807f2f745d4402b84521d7400c86f70cbe2e6c33f9267162e04740f7894f16e100a600d80170066006400a82290dee014c32f869b27e600a40158037008e00fc05a8b5c8057005c0148019002a08a437b93f30036014c1b5804b1142438c019802b168252245a3402b8066006432f803f00562d7201fc2290e3e229c42a80190dee038c1808bdc805708b458b40298036005c0198019002a08a437b80530cbe2d7c9f98b49172a229c38f80e310aa012cb8d822d174e4d7458c401b802e00cc00a80190cbe006c014869b26de0dac5af8b19009608b45a44029806608a400c802b03de00a45a4402b806600641148d4b008e00a601492671631006e00b80330032005411486f70ea64fcc45388a110aa438c00d91d100fa352c023803f225e00a600c865f163a00a45b2401b802e1cd400c801504521bdc38a8053098a271c14c801b0d364dbc1b5803f289e01f41da911080371c5400b84c5138e006400a82290dee4fcc45480530056006c023402b803236e403e401b90ca420401982290032197c35085891a9608bc0b3801b00522c7200bc019002a08a437b80530cbe003c3a98b5712c225744f78c29243e22a4453908110ca215400b850300562f340cd8a031b725904b908af902be1aa40de813f05be151424990272616132c3cd402b802a003c5ab801913de30a400b8229243e1bdc32f87370056277426288d7016a2db2015c015001e2d5c00c89ef1852005c14a895f16d9005e11480530032487c453885510721bdc0078ba301c6131c5ee932705c2143a00ad2ed0cb2003c00a8b6d1746006402581f71142438ca448bb0802b003c976865916ae4b6405981dd2af60d2429c8659001e4b645928ba30616006438a858f0266045425884e70096266c0fb872f11522f3484081bf028e3a742838f5080272284871900f25bd003e015801700261c5400c8041039e107406a801500fa22cc450800f221e438c1ad90ad02ae5ca45a08b5d16ca1c9485384cf079a01dc0378b6316d23984819839f0a76463c9748dc0808300645af8b4925b22c6486988b30f2a4634026402b803200ac0b28b488057005c0328018802f006404780130032005c0288041168200ac5b186fd28524bb45ae404180a2004c00c92d900ba2c3c392804080bb004c00b80510032034cba3840680a3004c00b830b067a00643ba8b5f16920a5c96c957b01662c6497481dd21a6034c4598795026a163c94681330e262e9a00bc33d002600643ba801716be2d244f78bad25b22c6486988b30f2a01445d48077025d014600c92d91632434c14b89ed009b0d3c5d3401780261dd46148019002e0106b10928902ae0d6c9704017803201443ba8c29067a2d045b486f70296207c06280190eea018c06e8b630cc6300404f95ff22cd005606a88b30389004e3ba804100260b6c0ef40138026010400c86ff002a1d8c4508fdf001e017c377801924ea1314009804100be017400c86ff002a1d8c4508fdf221e438c856804d00fa50a402581e5038600e400b8b5c80a3014400c405f80ba006402f80658386012a02fc0190dfe00543b188a11fbe443c5b2806f214e2d0202ec24f0031014650f8228802b0064313862b049e0052026c019049e1072020c34b0032004c01ec26f0095004e59880130eea2f9c00c8775001e22cc3ca928d166a2c9c39280750bfe01dc0248a2e802700f400c8013019900f601e8b3b00322c9c0208165165101060098b0d008201440268b3480a3) (ReplayFast.packedGroup 5 0x4600c8005001a2e044ae80010b2e140c075807d00f64a0c0218020801b001400080190af2003400881fd00260e7c2f540138096003400c8005000200440fb88a910ce07f48738bc50dfa55d2008c00d000215e402580050032481c0278bc51afa07dc454886700220e7caee807f17ad00462a8925d002213e438a850a801b00040348012800b000400c8015000a01f407280eb000215e400c8015000a0394025804f001a2b844a8400d80320054002807d2f4627ba002c001000a15e424d800d2e1a005a006c04b0032000400290e7174e00540068a05231a2cc419e80d113dd005e000800521ce00543408019002e1c8cb4a88b30f2a012c50290f5251a49dc59a833d01a22f0200bc001000a439c00a801917321bf40738001000a439c5cc804b001b22a443380190dfa0004002849b0af2005432f8a0d004215840ae808504b5001600080150d02005c0c2804b000a006c010856100f60cc499e818b031a0214b8b848d0e2e0074b788b471736003443588b3113e42640db835b01610036000801b004201ec00b8019066206340c5804b010a123400280150d0206142b0933d003a5bc45cd85c507fe003432f87530f2a21cc8f98be3251a07c4016833d12ce2e6200ec019172a2ea400e888f269a21ac1ad879500e6042200ec3b50605006e00a8a1f003100160008017030a005400c8b731236006c010927716e24a0c0028b788037000400b804b030a158403d833116862dc40c5818d267a021407e83032e2e19442468375004e303200bc001002e00745b8802500360082012c019002e00745b8927716e5007600b891b000200542c1928300f62de40028020802f000400a8019002e008403d801b06a62e5200dc00100f604a42b08707002a006400d804b010a3634b8b83ed224e545200dc6810cbe057423c93e72d29005e00a871900321bdcb6891f2802b000406c80190002016401086f7001201f485f801300e20732009c0010af20092002c7190032487c4508fdf213222a443290810cbe1d4cb9780df2c86591400e82390489000600280330002014c00c80130092012c36b8039002a08a400b82290032487c45388550036011c3ec401bae0a08a200bc019243e22a48408033164e2ca41298b0d06d637949de81b72c862cda00ac019009200cc05b8089010647e41ad87170ece229c4508855201e0054819873f22ae31dc17c8b2e802b006459d8b6926222c82009c019000a01ac396803b0066000402586d7008a24e41b89712801f1b5c02240058002003c59f8b570522006437f8bb1000a0cf41a58b6d226e004c3b340058032003c000803d167d00060008015001e))) (q (ReplayFast.packedGroup 3 0x2432f80050002000c1b58033000e0d940c583750262012c022927b024e0d0c1148b6516820bc4588400780020434005804b000a00040468129001207ac274803302c63b04acb839d000e008a005c0050002000c00481eb09d21e0c08680f300661d7400c804b02c60e7428b8045026e1b5a004c005000203cc00c875300d6019c04e800b001202ac06c810d00fa007c0458081014a18a43338b2b16e242ac5a14005800a00440008019001a012c02c802100b60a2408680d7178a2e0442981a30b861bdc00483ff0cce02bc04a80c316da19f44388b24802300640258005001a2e040fb88a121c600445d191db1761) (q (ReplayFast.packedGroup 1 0x3a006c001000a000c005804b006a006412583750012197c0198229008a1bdc1a18b5d16822d7ca12850500ad002e004800103d60012003c4790032) (ReplayFast.packedGroup 0 0x700020014001800b006a0064004803304960dd4025800d0cb2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36668 : (runProg 6 (evenMask 217) (s36668,get4 s36668 0) p36668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h64 h78 h79 h86 h91 h96 h106 h109 h116 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36668 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1064 117),Z4502,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1885 53),Z5233,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u116 Z2695 116),Z6888,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u1 Z180 1),Z3829,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1217 96),(R Z4773 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2038,(R Z5825 u109 109),Z2038,Z2038⟩,⟨(R u53 Z2808 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4054 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1418,(R Z4890 u78 78),Z1418,Z1418⟩,⟨(R u106 Z2188 106),Z6305,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2955 57),(R Z7420 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z758,Z4226,Z758,Z758⟩,⟨(R u96 Z1646 96),(R (R Z5001 u15 15) u79 79),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R (R Z6708 u47 47) u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3256,(R Z7720 u47 47),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1121 86),Z4605,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1955,Z5387,Z1955,Z1955⟩,⟨(R u116 Z2716 116),(R Z6967 u46 46),(R u116 Z2716 116),(R u116 Z2716 116)⟩⟩,⟨⟨(R u86 Z264 86),Z3873,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R Z1282 u91 91),(R (R Z4804 u78 78) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2061,(R Z6016 u46 46),Z2061,Z2061⟩,⟨(R u117 Z2846 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4077 u15 15) u79 79),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1472,(R (R Z4934 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2226,(R (R Z6398 u64 64) u128 128),Z2226,Z2226⟩,⟨(R u57 Z3010 57),(R (R Z7483 u46 46) u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z859,(R Z4282 u109 109),Z859,Z859⟩,⟨Z1724,(R (R Z5027 u15 15) u79 79),Z1724,Z1724⟩,⟨(R (R Z2479 u47 47) u64 64),Z6741,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3355,(R (R Z7758 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3727,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1151,Z4666,Z1151,Z1151⟩,⟨Z1974,(R (R Z5473 u91 91) u109 109),Z1974,Z1974⟩,⟨(R u117 Z2739 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3958,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1319,(R Z4843 u78 78),Z1319,Z1319⟩,⟨Z2081,Z6146,Z2081,Z2081⟩,⟨(R u57 Z2916 57),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4100 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1507,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1507,Z1507⟩,⟨Z2250,(R Z6520 u46 46),Z2250,Z2250⟩,⟨(R Z3075 u64 64),Z7588,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z938,(R (R Z4338 u91 91) u109 109),Z938,Z938⟩,⟨Z1790,(R (R Z5044 u15 15) u79 79),Z1790,Z1790⟩,⟨(R Z2506 u128 128),Z6780,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3418,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3775,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1177,(R (R (R Z4735 u15 15) u78 78) u79 79),Z1177,Z1177⟩,⟨Z2014,Z5538,Z2014,Z2014⟩,⟨(R u53 Z2756 53),Z7073,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4017 u78 78) u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1344,(R Z4869 u78 78),Z1344,Z1344⟩,⟨(R u106 Z2169 106),(R (R Z6230 u64 64) u128 128),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2936 121),Z7354,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4119 u15 15) u79 79),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1568,(R (R Z4972 u15 15) u79 79),Z1568,Z1568⟩,⟨(R u106 Z2280 106),(R (R Z6628 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3158,(R Z7656 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z1004 68),Z4402,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1831 4),Z5197,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2605,(R Z6836 u47 47),Z2605,Z2605⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1103 86),(R Z4521 u109 109),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u117 Z1909 117),Z5300,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u116 Z2700 116),(R (R Z6916 u64 64) u128 128),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u65 Z207 65),Z3837,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u86 Z1224 86),(R Z4781 u78 78),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2042,(R Z5836 u109 109),Z2042,Z2042⟩,⟨(R u53 Z2818 53),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z461,(R (R Z4060 u15 15) u79 79),Z461,Z461⟩,⟨(R u96 Z1432 96),(R Z4900 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2204,Z6330,Z2204,Z2204⟩,⟨(R u121 Z2976 121),(R (R Z7433 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4242,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5006 u15 15) u79 79),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2444,Z6721,Z2444,Z2444⟩,⟨(R Z3260 u128 128),(R (R Z7726 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1125 86),Z4618,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1962,Z5401,Z1962,Z1962⟩,⟨(R u53 Z2722 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z291,Z3877,Z291,Z291⟩,⟨Z1294,(R (R Z4811 u78 78) u91 91),Z1294,Z1294⟩,⟨Z2066,Z6078,Z2066,Z2066⟩,⟨(R (R Z2880 u52 52) u64 64),Z7248,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4086 u15 15) u79 79),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1476,(R (R Z4938 u15 15) u79 79),Z1476,Z1476⟩,⟨Z2233,Z6430,Z2233,Z2233⟩,⟨(R u57 Z3014 57),(R (R Z7511 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z890 u22 22),Z4302,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1744,(R (R (R Z5031 u15 15) u79 79) u109 109),Z1744,Z1744⟩,⟨Z2485,(R Z6760 u46 46),Z2485,Z2485⟩,⟨Z3375,(R (R Z7763 u46 46) u47 47),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3733,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1160,Z4682,Z1160,Z1160⟩,⟨Z1984,(R (R Z5484 u91 91) u109 109),Z1984,Z1984⟩,⟨(R u117 Z2743 117),Z7038,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3982 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1326,(R Z4847 u78 78),Z1326,Z1326⟩,⟨(R u57 Z2097 57),(R Z6158 u47 47),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2921 57),(R Z7303 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4105 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1527 96),(R (R (R (R Z4958 u15 15) u79 79) u91 91) u109 109),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2264 u42 42),Z6542,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u116 Z3092 116),(R (R Z7604 u64 64) u128 128),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z967 u91 91),(R Z4350 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1803,(R (R Z5048 u15 15) u79 79),Z1803,Z1803⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6784,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3425,(R (R Z7826 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3784,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1181,(R (R (R Z4740 u15 15) u78 78) u79 79),Z1181,Z1181⟩,⟨Z2021,(R Z5564 u109 109),Z2021,Z2021⟩,⟨(R u117 Z2780 117),(R Z7091 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4026 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R Z4874 u78 78),Z1358,Z1358⟩,⟨(R u106 Z2176 106),Z6256,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2940 121),(R Z7359 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4194 u91 91),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u96 Z1583 96),(R (R Z4976 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2285,Z6654,Z2285,Z2285⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7675 u47 47),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),Z4418,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u68 Z1851 68),Z5205,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2635 u52 52),(R Z6844 u46 46),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u86 Z1110 86),Z4540,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1925,(R Z5326 u91 91),Z1925,Z1925⟩,⟨(R u116 Z2705 116),(R (R Z6931 u64 64) u128 128),(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u65 Z214 65),Z3858,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1239 57),(R Z4790 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2047,Z5958,Z2047,Z2047⟩,⟨(R u53 Z2822 53),(R Z7185 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u106 Z470 106),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u96 Z1438 96),(R (R Z4923 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2216,(R (R Z6346 u64 64) u128 128),Z2216,Z2216⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7448,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z811,(R Z4254 u91 91),Z811,Z811⟩,⟨Z1659,(R (R Z5010 u15 15) u79 79),Z1659,Z1659⟩,⟨(R (R Z2451 u79 79) u109 109),Z6732,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3323,Z7733,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3682,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1129,(R Z4633 u109 109),Z1129,Z1129⟩,⟨Z1966,Z5416,Z1966,Z1966⟩,⟨(R u53 Z2728 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3881,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1304,(R (R Z4818 u78 78) u109 109),Z1304,Z1304⟩,⟨Z2071,(R (R Z6098 u64 64) u128 128),Z2071,Z2071⟩,⟨(R (R Z2885 u52 52) u64 64),(R (R Z7264 u64 64) u128 128),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4090 u15 15) u79 79) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1487,(R (R (R Z4944 u15 15) u79 79) u109 109),Z1487,Z1487⟩,⟨Z2237,Z6466,Z2237,Z2237⟩,⟨(R u121 Z3028 121),(R Z7542 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u86 Z901 86),(R Z4321 u91 91),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u106 Z1755 106),(R (R (R Z5035 u15 15) u79 79) u109 109),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2493,Z6768,Z2493,Z2493⟩,⟨Z3384,(R (R Z7786 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3739,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1165,Z4702,Z1165,Z1165⟩,⟨Z2004,(R Z5505 u91 91),Z2004,Z2004⟩,⟨(R u117 Z2748 117),Z7057,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z3992 u78 78) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1334,(R Z4852 u78 78),Z1334,Z1334⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6182,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2928 57),(R (R Z7331 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4110 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1533,(R (R (R Z4962 u15 15) u79 79) u91 91),Z1533,Z1533⟩,⟨(R u106 Z2269 106),(R Z6556 u46 46),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3101 u128 128),(R Z7624 u47 47),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4358 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1814,(R (R Z5052 u15 15) u79 79),Z1814,Z1814⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6792 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3456,(R (R Z7836 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3801,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R (R Z4745 u15 15) u78 78) u79 79),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2026,Z5586,Z2026,Z2026⟩,⟨(R u117 Z2784 117),(R (R Z7106 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4036 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1365,(R (R Z4880 u78 78) u109 109),Z1365,Z1365⟩,⟨(R u106 Z2180 106),(R Z6278 u46 46),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2944 121),(R (R Z7382 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z657,Z4205,Z657,Z657⟩,⟨(R u96 Z1633 96),(R (R Z4993 u15 15) u79 79),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z6672 u64 64) u128 128),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R Z3208 u128 128),(R (R Z7682 u46 46) u47 47),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1023,Z4478,Z1023,Z1023⟩,⟨(R u68 Z1859 68),(R Z5216 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u116 Z2646 116),(R (R Z6868 u64 64) u128 128),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1116 86),(R Z4590 u109 109),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z1949 u46 46),Z5360,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u116 Z2710 116),Z6940,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨Z228,Z3862,Z228,Z228⟩,⟨(R u121 Z1270 121),(R Z4795 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2057,Z5990,Z2057,Z2057⟩,⟨(R u117 Z2836 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z493,(R (R Z4068 u15 15) u79 79),Z493,Z493⟩,⟨Z1450,(R (R (R Z4929 u15 15) u79 79) u109 109),Z1450,Z1450⟩,⟨Z2222,Z6370,Z2222,Z2222⟩,⟨(R u57 Z3000 57),(R (R Z7467 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4270,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R (R Z5023 u15 15) u79 79),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,Z6737,Z2472,Z2472⟩,⟨Z3341,(R (R Z7747 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3719,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1134,(R Z4646 u109 109),Z1134,Z1134⟩,⟨Z1970,(R Z5430 u91 91),Z1970,Z1970⟩,⟨(R u53 Z2735 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3885,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1313,(R Z4838 u78 78),Z1313,Z1313⟩,⟨Z2077,Z6110,Z2077,Z2077⟩,⟨Z2901,(R (R Z7282 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4095 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1498,(R (R Z4948 u15 15) u79 79),Z1498,Z1498⟩,⟨Z2241,(R (R Z6492 u64 64) u128 128),Z2241,Z2241⟩,⟨(R Z3050 u91 91),(R Z7575 u47 47),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z926,(R Z4328 u91 91),Z926,Z926⟩,⟨Z1773,(R (R Z5039 u15 15) u79 79),Z1773,Z1773⟩,⟨Z2502,Z6774,Z2502,Z2502⟩,⟨Z3412,(R (R Z7807 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3759,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1172,Z4722,Z1172,Z1172⟩,⟨Z2009,Z5523,Z2009,Z2009⟩,⟨(R u117 Z2752 117),(R Z7064 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4008 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1338,(R Z4856 u78 78),Z1338,Z1338⟩,⟨(R u106 Z2163 106),Z6214,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2932 121),Z7343,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z609,(R (R Z4115 u15 15) u79 79),Z609,Z609⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R Z4967 u15 15) u79 79),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2274,Z6578,Z2274,Z2274⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z984 4),Z4378,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1818,(R (R Z5056 u15 15) u79 79),Z1818,Z1818⟩,⟨Z2585,Z6820,Z2585,Z2585⟩,⟨Z3472,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3823,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1211 86),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2030,(R Z5731 u109 109),Z2030,Z2030⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7125 u47 47),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4043 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1398,(R Z4884 u78 78),Z1398,Z1398⟩,⟨(R u106 Z2184 106),(R (R Z6292 u64 64) u128 128),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2948 57),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z664,Z4218,Z664,Z664⟩,⟨(R u96 Z1638 96),(R (R Z4997 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u106 Z2385 106),(R (R Z6690 u46 46) u47 47),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3233 u64 64),(R (R Z7696 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),Z4490,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5223,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨Z2659,(R (R Z6878 u46 46) u47 47),Z2659,Z2659⟩,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1065 117),Z4506,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1900 117),Z5266,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u116 Z2697 116),Z6891,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u1 Z186 1),Z3830,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z4776 u78 78) u109 109),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2039,(R Z5831 u109 109),Z2039,Z2039⟩,⟨(R u53 Z2809 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4056 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1419 u32 32),(R Z4892 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2189,Z6310,Z2189,Z2189⟩,⟨(R u121 Z2973 121),(R (R Z7422 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4230,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1649 96),(R (R Z5003 u15 15) u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2432,Z6716,Z2432,Z2432⟩,⟨Z3257,(R (R Z7722 u64 64) u128 128),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1122 86),Z4606,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1957,(R Z5393 u109 109),Z1957,Z1957⟩,⟨(R u116 Z2717 116),(R (R Z6970 u64 64) u128 128),(R u116 Z2717 116),(R u116 Z2717 116)⟩⟩,⟨⟨(R u86 Z270 86),Z3874,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1288,(R (R Z4807 u78 78) u91 91),Z1288,Z1288⟩,⟨Z2062,(R Z6018 u47 47),Z2062,Z2062⟩,⟨(R u117 Z2847 117),Z7238,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4078 u15 15) u79 79),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1473,(R (R Z4935 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2228,Z6410,Z2228,Z2228⟩,⟨(R u57 Z3011 57),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z864,Z4290,Z864,Z864⟩,⟨(R Z1734 u42 42),(R (R Z5028 u15 15) u79 79),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2481,(R Z6744 u46 46),Z2481,Z2481⟩,⟨Z3357,(R Z7759 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3729,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1156,Z4670,Z1156,Z1156⟩,⟨Z1975,(R Z5476 u91 91),Z1975,Z1975⟩,⟨(R u117 Z2740 117),(R (R Z7031 u46 46) u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z3973 u15 15) u78 78) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1320,(R Z4844 u78 78),Z1320,Z1320⟩,⟨Z2082,Z6150,Z2082,Z2082⟩,⟨(R u57 Z2917 57),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4101 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1510,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1510,Z1510⟩,⟨Z2252,(R (R Z6529 u64 64) u128 128),Z2252,Z2252⟩,⟨(R u116 Z3086 116),(R Z7594 u47 47),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z956,(R Z4342 u91 91),Z956,Z956⟩,⟨Z1796,(R (R Z5045 u15 15) u79 79),Z1796,Z1796⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6781,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3420,(R (R Z7822 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3776,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1178,(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),Z1178,Z1178⟩,⟨Z2016,Z5555,Z2016,Z2016⟩,⟨(R u53 Z2758 53),(R Z7078 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4023 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1346,(R Z4870 u78 78),Z1346,Z1346⟩,⟨(R u106 Z2173 106),(R (R Z6232 u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2937 121),Z7356,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4120 u15 15) u79 79),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1571,(R (R Z4973 u15 15) u79 79),Z1571,Z1571⟩,⟨(R u106 Z2281 106),(R Z6642 u47 47),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7659 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),Z4406,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u4 Z1833 4),(R Z5200 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2611,(R (R Z6838 u64 64) u128 128),Z2611,Z2611⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 Z1105 86),(R Z4522 u109 109),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u117 Z1913 117),Z5305,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u116 Z2701 116),Z6917,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u65 Z208 65),Z3839,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1226 96),(R Z4782 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2044,(R Z5837 u109 109),Z2044,Z2044⟩,⟨(R u53 Z2819 53),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4061 u15 15) u79 79) u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1433 96),(R Z4903 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2209,(R Z6334 u46 46),Z2209,Z2209⟩,⟨(R u121 Z2977 121),(R Z7441 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4246,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5007 u15 15) u79 79),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R Z2448 u109 109),Z6722,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R Z3261 u128 128),(R (R Z7727 u46 46) u47 47),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1126 86),(R Z4622 u109 109),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1963,Z5408,Z1963,Z1963⟩,⟨(R u53 Z2724 53),(R Z6989 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3878,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1299,(R (R Z4812 u78 78) u91 91),Z1299,Z1299⟩,⟨Z2067,(R Z6086 u46 46),Z2067,Z2067⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z7253 u46 46),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4087 u15 15) u79 79),Z546,Z546⟩,⟨Z1479,(R (R Z4940 u15 15) u79 79),Z1479,Z1479⟩,⟨Z2234,(R Z6434 u46 46),Z2234,Z2234⟩,⟨(R u57 Z3015 57),(R Z7518 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u86 Z895 86),Z4306,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u106 Z1746 106),(R (R (R Z5032 u15 15) u79 79) u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2487,(R Z6761 u47 47),Z2487,Z2487⟩,⟨Z3376,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3735,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1161,Z4686,Z1161,Z1161⟩,⟨(R Z1998 u47 47),(R Z5500 u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2744 117),Z7042,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3984 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1328,(R Z4848 u78 78),Z1328,Z1328⟩,⟨(R u57 Z2100 57),(R (R Z6166 u64 64) u128 128),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2922 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4106 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R Z2266 u42 42),Z6546,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u116 Z3093 116),(R (R Z7617 u64 64) u128 128),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z968 u91 91),(R Z4352 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1805,(R (R Z5049 u15 15) u79 79),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6787,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3427,(R (R Z7827 u46 46) u47 47),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3786,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1182,(R (R (R Z4742 u15 15) u78 78) u79 79),Z1182,Z1182⟩,⟨Z2022,Z5570,Z2022,Z2022⟩,⟨(R u117 Z2781 117),(R (R Z7094 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4028 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1361,(R Z4875 u78 78),Z1361,Z1361⟩,⟨(R u106 Z2177 106),Z6266,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2941 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z653,(R Z4196 u91 91),Z653,Z653⟩,⟨(R u96 Z1588 96),(R (R Z4977 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2287,(R Z6658 u46 46),Z2287,Z2287⟩,⟨(R Z3183 u46 46),(R (R Z7677 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z1013 68),Z4469,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),Z5206,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2639,(R (R Z6847 u64 64) u128 128),Z2639,Z2639⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1113 86),Z4542,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1937,Z5333,Z1937,Z1937⟩,⟨(R u116 Z2706 116),Z6933,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u65 Z218 65),Z3859,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1242 57),(R (R Z4791 u78 78) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2050,Z5966,Z2050,Z2050⟩,⟨(R u117 Z2833 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4065 u15 15) u79 79),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 Z1439 96),(R (R Z4925 u15 15) u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2217,(R (R Z6348 u64 64) u128 128),Z2217,Z2217⟩,⟨(R u121 Z2981 121),(R Z7449 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4258,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R (R Z5011 u15 15) u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2452 u79 79),Z6733,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3325,Z7734,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3683,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1130,(R Z4634 u109 109),Z1130,Z1130⟩,⟨Z1967,Z5417,Z1967,Z1967⟩,⟨(R u53 Z2729 53),(R Z7005 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3882,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1305,(R Z4819 u78 78),Z1305,Z1305⟩,⟨Z2072,(R (R Z6099 u64 64) u128 128),Z2072,Z2072⟩,⟨(R u116 Z2891 116),(R Z7275 u47 47),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4091 u15 15) u79 79) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1495,(R (R Z4945 u15 15) u79 79),Z1495,Z1495⟩,⟨Z2238,Z6470,Z2238,Z2238⟩,⟨(R u121 Z3036 121),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u86 Z908 86),(R Z4322 u91 91),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1761,(R (R Z5036 u15 15) u79 79),Z1761,Z1761⟩,⟨Z2495,Z6769,Z2495,Z2495⟩,⟨Z3385,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3741,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1166,Z4704,Z1166,Z1166⟩,⟨Z2005,(R Z5506 u91 91),Z2005,Z2005⟩,⟨(R u117 Z2749 117),Z7058,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3996 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1335,(R Z4853 u78 78),Z1335,Z1335⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6190,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2929 57),Z7333,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4112 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u86 Z1535 86),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u106 Z2270 106),(R Z6560 u47 47),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7626 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4362 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,(R (R Z5053 u15 15) u79 79),Z1815,Z1815⟩,⟨Z2560,Z6808,Z2560,Z2560⟩,⟨Z3469,(R (R Z7837 u46 46) u47 47),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3803,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1207 u32 32),(R (R (R Z4746 u15 15) u78 78) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2027,(R Z5686 u109 109),Z2027,Z2027⟩,⟨(R u117 Z2785 117),Z7109,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4038 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1367,(R (R Z4881 u78 78) u109 109),Z1367,Z1367⟩,⟨(R u106 Z2181 106),(R Z6280 u46 46),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2945 121),(R (R Z7387 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z658,Z4206,Z658,Z658⟩,⟨(R u96 Z1634 96),(R (R (R Z4994 u15 15) u79 79) u109 109),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6678 u47 47),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3209,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u53 Z1038 53),(R Z4481 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z5219 u91 91),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2647 116),(R (R Z6873 u64 64) u128 128),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1118 86),Z4594,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1951,Z5369,Z1951,Z1951⟩,⟨(R u116 Z2713 116),(R Z6943 u47 47),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R Z249 u22 22),Z3863,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u121 Z1271 121),(R Z4797 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2058,Z6006,Z2058,Z2058⟩,⟨(R u117 Z2843 117),Z7217,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4073 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1469,(R (R Z4930 u15 15) u79 79),Z1469,Z1469⟩,⟨Z2223,Z6378,Z2223,Z2223⟩,⟨(R u57 Z3001 57),(R (R Z7473 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4277,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R (R Z5024 u15 15) u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6738,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3351,(R Z7750 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3722,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1135,Z4650,Z1135,Z1135⟩,⟨Z1971,(R Z5445 u91 91),Z1971,Z1971⟩,⟨(R u53 Z2736 53),(R Z7024 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,⟨Z1315,(R Z4840 u78 78),Z1315,Z1315⟩,⟨Z2078,Z6114,Z2078,Z2078⟩,⟨(R u116 Z2904 116),(R Z7284 u47 47),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4096 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1499,(R (R Z4949 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2242,Z6494,Z2242,Z2242⟩,⟨Z3052,(R (R Z7577 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z928,(R Z4333 u91 91),Z928,Z928⟩,⟨Z1782,(R (R Z5040 u15 15) u79 79),Z1782,Z1782⟩,⟨(R Z2503 u128 128),(R Z6775 u46 46),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3413,(R (R Z7811 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3760,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1174,Z4726,Z1174,Z1174⟩,⟨Z2011,Z5531,Z2011,Z2011⟩,⟨Z2753,(R (R Z7067 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z372 68),(R Z4013 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1339,(R Z4857 u78 78),Z1339,Z1339⟩,⟨(R u106 Z2164 106),(R Z6218 u46 46),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2933 121),(R Z7350 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z618,(R (R Z4116 u15 15) u79 79),Z618,Z618⟩,⟨Z1553,(R (R Z4968 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2276,(R Z6588 u46 46),Z2276,Z2276⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7639 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z987 4),Z4386,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),(R Z5193 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u116 Z2598 116),Z6823,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3488,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3826,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1212 86),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2032,(R Z5795 u109 109),Z2032,Z2032⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7127 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4044 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1403,(R Z4885 u78 78),Z1403,Z1403⟩,⟨(R u106 Z2185 106),Z6294,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2950 57),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z666,Z4220,Z666,Z666⟩,⟨(R u96 Z1640 96),(R (R Z4998 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u106 Z2386 106),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7704 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),Z4494,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1871,(R Z5227 u109 109),Z1871,Z1871⟩,⟨Z2665,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2665,Z2665⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3593,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1067 117),Z4510,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),Z5283,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 Z2698 116),Z6892,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u65 Z202 65),Z3833,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z4778 u78 78),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2040,(R Z5833 u109 109),Z2040,Z2040⟩,⟨(R u53 Z2810 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z436,(R (R Z4057 u15 15) u79 79),Z436,Z436⟩,⟨(R Z1420 u32 32),(R Z4896 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2191,Z6322,Z2191,Z2191⟩,⟨(R u121 Z2974 121),Z7428,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4234,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 Z1653 96),(R (R (R Z5004 u15 15) u79 79) u109 109),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2433,Z6718,Z2433,Z2433⟩,⟨(R Z3258 u128 128),(R Z7723 u46 46),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1123 86),Z4610,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1959,(R Z5394 u109 109),Z1959,Z1959⟩,⟨(R u116 Z2718 116),Z6976,(R u116 Z2718 116),(R u116 Z2718 116)⟩⟩,⟨⟨(R Z276 u78 78),Z3875,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1290,(R (R Z4809 u78 78) u91 91),Z1290,Z1290⟩,⟨Z2064,(R (R Z6026 u64 64) u128 128),Z2064,Z2064⟩,⟨(R u117 Z2848 117),(R Z7245 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4080 u15 15) u79 79),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1474,(R (R Z4936 u15 15) u79 79),Z1474,Z1474⟩,⟨Z2230,Z6422,Z2230,Z2230⟩,⟨(R u57 Z3012 57),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z879,Z4294,Z879,Z879⟩,⟨(R Z1736 u42 42),(R (R (R Z5029 u15 15) u79 79) u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2482,(R (R Z6747 u64 64) u128 128),Z2482,Z2482⟩,⟨Z3359,(R Z7760 u47 47),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3730,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1157,Z4674,Z1157,Z1157⟩,⟨Z1976,(R Z5478 u91 91),Z1976,Z1976⟩,⟨(R u117 Z2741 117),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z3975 u15 15) u78 78) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1322,(R Z4845 u78 78),Z1322,Z1322⟩,⟨Z2083,(R Z6154 u46 46),Z2083,Z2083⟩,⟨(R u57 Z2918 57),Z7297,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4103 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1519,(R (R (R Z4955 u15 15) u79 79) u91 91),Z1519,Z1519⟩,⟨Z2259,(R (R Z6530 u64 64) u128 128),Z2259,Z2259⟩,⟨(R u116 Z3087 116),(R (R Z7596 u64 64) u128 128),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z964 u91 91),(R Z4344 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1799,(R (R Z5046 u15 15) u79 79),Z1799,Z1799⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6782,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3422,(R Z7823 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3778,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1179,(R (R (R Z4737 u15 15) u78 78) u79 79),Z1179,Z1179⟩,⟨Z2018,Z5557,Z2018,Z2018⟩,⟨(R u53 Z2759 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z384,(R Z4024 u78 78),Z384,Z384⟩,⟨Z1347,(R Z4872 u78 78),Z1347,Z1347⟩,⟨(R u106 Z2174 106),Z6234,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2938 121),Z7357,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4190,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z4974 u15 15) u79 79),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u106 Z2282 106),(R (R Z6650 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3180 u64 64),(R (R Z7666 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z1008 68),Z4410,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),Z5202,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2613,Z6839,Z2613,Z2613⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3601,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1107 86),Z4526,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z1919 u109 109),Z5311,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u116 Z2703 116),Z6919,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u65 Z212 65),Z3840,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1228 96),(R (R Z4784 u78 78) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2045,Z5861,Z2045,Z2045⟩,⟨(R u53 Z2820 53),Z7178,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4062 u15 15) u79 79) u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1435,(R (R Z4921 u15 15) u79 79),Z1435,Z1435⟩,⟨(R Z2210 u47 47),(R Z6336 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7443 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4248,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5008 u15 15) u79 79),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6725,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3263,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z35,Z3675,Z35,Z35⟩,⟨(R u86 Z1127 86),(R Z4626 u109 109),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1964,Z5409,Z1964,Z1964⟩,⟨(R u53 Z2725 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3879,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1300,(R Z4814 u78 78),Z1300,Z1300⟩,⟨Z2068,(R Z6090 u47 47),Z2068,Z2068⟩,⟨(R Z2883 u64 64),(R Z7254 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4088 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1481,(R (R Z4941 u15 15) u79 79),Z1481,Z1481⟩,⟨Z2235,(R (R Z6446 u64 64) u128 128),Z2235,Z2235⟩,⟨(R u121 Z3026 121),(R (R Z7530 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u86 Z897 86),Z4310,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u106 Z1749 106),(R (R (R Z5033 u15 15) u79 79) u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2489,(R (R Z6763 u64 64) u128 128),Z2489,Z2489⟩,⟨Z3380,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3737,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1162,Z4690,Z1162,Z1162⟩,⟨(R Z2001 u47 47),(R Z5501 u91 91),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2745 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3986 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1329,(R Z4850 u78 78),Z1329,Z1329⟩,⟨(R u57 Z2102 57),(R (R Z6168 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2926 57),Z7323,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4108 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1530 96),(R (R (R Z4960 u15 15) u79 79) u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2267,Z6550,Z2267,Z2267⟩,⟨Z3094,(R Z7620 u47 47),Z3094,Z3094⟩⟩,⟨⟨(R Z969 u91 91),(R Z4354 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1808,(R (R Z5050 u15 15) u79 79),Z1808,Z1808⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6788,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3428,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3787,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1189,(R (R (R (R Z4743 u15 15) u78 78) u79 79) u109 109),Z1189,Z1189⟩,⟨Z2024,Z5582,Z2024,Z2024⟩,⟨(R u117 Z2782 117),Z7097,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4032 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1363,(R (R Z4877 u78 78) u109 109),Z1363,Z1363⟩,⟨(R u106 Z2178 106),Z6270,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2942 121),(R (R Z7369 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z654,Z4198,Z654,Z654⟩,⟨Z1594,(R (R Z4978 u15 15) u79 79),Z1594,Z1594⟩,⟨Z2293,(R Z6662 u47 47),Z2293,Z2293⟩,⟨(R Z3205 u128 128),(R Z7679 u47 47),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u116 (R u68 Z1015 68) 116),Z4470,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5207,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2644 116),(R (R Z6855 u64 64) u128 128),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1114 86),Z4550,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z1945 u46 46),Z5336,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u116 Z2707 116),Z6934,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u65 Z219 65),Z3860,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1248 57),(R Z4792 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,Z5970,Z2052,Z2052⟩,⟨(R u117 Z2834 117),Z7191,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4066 u15 15) u79 79),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1444 u91 91),(R (R Z4926 u15 15) u79 79),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2220,Z6358,Z2220,Z2220⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7452 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4265,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R (R (R Z5021 u15 15) u79 79) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6734,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3331,Z7735,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3684,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1131,(R Z4638 u109 109),Z1131,Z1131⟩,⟨Z1968,(R Z5428 u91 91),Z1968,Z1968⟩,⟨(R u53 Z2731 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z330,Z3883,Z330,Z330⟩,⟨Z1310,(R Z4822 u78 78),Z1310,Z1310⟩,⟨Z2073,(R (R Z6100 u64 64) u128 128),Z2073,Z2073⟩,⟨Z2895,(R (R Z7277 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4092 u15 15) u79 79) u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1496,(R (R Z4946 u15 15) u79 79),Z1496,Z1496⟩,⟨Z2239,(R Z6478 u46 46),Z2239,Z2239⟩,⟨(R u121 Z3037 121),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z914,(R Z4324 u91 91),Z914,Z914⟩,⟨Z1765,(R (R Z5037 u15 15) u79 79),Z1765,Z1765⟩,⟨Z2498,Z6771,Z2498,Z2498⟩,⟨Z3386,(R (R (R Z7795 u47 47) u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3756,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1167,Z4714,Z1167,Z1167⟩,⟨Z2007,(R Z5507 u91 91),Z2007,Z2007⟩,⟨(R u117 Z2750 117),Z7060,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4002 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1336,(R Z4854 u78 78),Z1336,Z1336⟩,⟨(R u121 Z2123 121),Z6194,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2930 121),Z7334,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z595,(R (R Z4113 u15 15) u79 79),Z595,Z595⟩,⟨(R u96 (R u86 Z1537 86) 96),(R (R (R Z4964 u15 15) u79 79) u91 91),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R u106 Z2271 106),(R (R Z6566 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7627 u46 46) u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4366 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1816,(R (R Z5054 u15 15) u79 79),Z1816,Z1816⟩,⟨(R Z2581 u52 52),Z6809,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3470,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3806,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R (R Z4747 u15 15) u78 78) u79 79),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2028,Z5718,Z2028,Z2028⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7117 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4040 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1394,(R (R Z4882 u78 78) u109 109),Z1394,Z1394⟩,⟨(R u106 Z2182 106),(R Z6282 u47 47),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2946,(R Z7388 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z660,Z4210,Z660,Z660⟩,⟨(R u96 Z1635 96),(R (R Z4995 u15 15) u79 79),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z6686 u64 64) u128 128),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3211,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u53 Z1041 53),(R Z4482 u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1862 68),(R Z5220 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u116 Z2648 116),(R Z6874 u46 46),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1119 86),Z4596,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1952,Z5370,Z1952,Z1952⟩,⟨(R u116 Z2714 116),(R (R Z6945 u64 64) u128 128),(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨Z250,Z3866,Z250,Z250⟩,⟨(R u121 Z1279 121),(R Z4798 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2059,Z6010,Z2059,Z2059⟩,⟨(R u117 Z2844 117),(R Z7224 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4074 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1470,(R (R Z4932 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2224,Z6382,Z2224,Z2224⟩,⟨(R u57 Z3002 57),(R (R Z7478 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4278,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,(R (R Z5025 u15 15) u79 79),Z1706,Z1706⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6739,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3352,(R Z7751 u47 47),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3725,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1137,Z4654,Z1137,Z1137⟩,⟨Z1972,(R (R Z5456 u91 91) u109 109),Z1972,Z1972⟩,⟨(R u117 Z2737 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3914 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1316,(R (R Z4841 u78 78) u109 109),Z1316,Z1316⟩,⟨Z2079,Z6126,Z2079,Z2079⟩,⟨(R Z2909 u128 128),(R (R Z7286 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4097 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1500,(R (R Z4950 u15 15) u79 79),Z1500,Z1500⟩,⟨Z2247,Z6510,Z2247,Z2247⟩,⟨(R (R Z3073 u52 52) u64 64),Z7578,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨Z932,(R Z4334 u91 91),Z932,Z932⟩,⟨Z1787,(R (R Z5041 u15 15) u79 79),Z1787,Z1787⟩,⟨(R Z2504 u128 128),(R (R Z6778 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3415,(R (R Z7812 u46 46) u47 47),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3762,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1175,Z4730,Z1175,Z1175⟩,⟨Z2012,Z5533,Z2012,Z2012⟩,⟨(R u53 Z2754 53),Z7071,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4014 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1340,(R Z4858 u78 78),Z1340,Z1340⟩,⟨(R u106 Z2166 106),(R Z6220 u46 46),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2934 121),(R (R Z7352 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z619,(R (R Z4117 u15 15) u79 79),Z619,Z619⟩,⟨Z1564,(R (R Z4970 u15 15) u79 79),Z1564,Z1564⟩,⟨Z2278,(R (R Z6598 u64 64) u128 128),Z2278,Z2278⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7642 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z999 68),(R Z4390 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z5194,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2601 116),(R (R Z6828 u64 64) u128 128),(R u116 Z2601 116),(R u116 Z2601 116)⟩,⟨Z3489,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z175,Z3827,Z175,Z175⟩,⟨(R u96 Z1213 96),(R Z4768 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2033,Z5803,Z2033,Z2033⟩,⟨Z2806,Z7128,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z427 65),(R Z4046 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1404,(R Z4887 u78 78),Z1404,Z1404⟩,⟨(R u106 Z2186 106),Z6298,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2951 57),(R (R Z7410 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z669,(R Z4221 u109 109),Z669,Z669⟩,⟨(R u96 Z1643 96),(R (R Z4999 u15 15) u79 79),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2388,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2388,Z2388⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7709 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),Z4497,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u53 Z1874 53),Z5229,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u116 Z2693 116),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3594,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1069 117),Z4518,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),(R Z5286 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u116 Z2699 116),(R (R Z6900 u64 64) u128 128),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u65 Z206 65),Z3835,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z4780 u78 78),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2041,(R Z5834 u109 109),Z2041,Z2041⟩,⟨(R u53 Z2817 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z440,(R (R Z4058 u15 15) u79 79),Z440,Z440⟩,⟨(R u96 Z1431 96),(R Z4899 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2198,Z6326,Z2198,Z2198⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7431 u47 47),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4238,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5005 u15 15) u79 79),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2435,Z6719,Z2435,Z2435⟩,⟨(R Z3259 u128 128),(R Z7724 u47 47),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1124 86),Z4614,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1961,(R Z5396 u109 109),Z1961,Z1961⟩,⟨(R u53 Z2721 53),(R Z6978 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z281,Z3876,Z281,Z281⟩,⟨Z1291,(R (R Z4810 u78 78) u91 91),Z1291,Z1291⟩,⟨Z2065,Z6054,Z2065,Z2065⟩,⟨Z2859,(R (R Z7247 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4085 u15 15) u79 79),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1475,(R (R (R Z4937 u15 15) u79 79) u91 91),Z1475,Z1475⟩,⟨Z2232,Z6426,Z2232,Z2232⟩,⟨(R u57 Z3013 57),(R Z7508 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z885 u22 22),Z4298,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u106 Z1743 106),(R (R (R Z5030 u15 15) u79 79) u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2484,Z6749,Z2484,Z2484⟩,⟨Z3373,(R (R Z7762 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3732,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1158,Z4678,Z1158,Z1158⟩,⟨Z1977,(R Z5479 u91 91),Z1977,Z1977⟩,⟨(R u117 Z2742 117),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z3976 u15 15) u78 78) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1325,(R Z4846 u78 78),Z1325,Z1325⟩,⟨(R u57 Z2095 57),(R Z6156 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2920 57),Z7302,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4104 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R (R Z4957 u15 15) u79 79) u91 91),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2261,(R (R Z6532 u64 64) u128 128),Z2261,Z2261⟩,⟨Z3088,(R Z7601 u46 46),Z3088,Z3088⟩⟩,⟨⟨Z966,(R Z4346 u91 91),Z966,Z966⟩,⟨Z1802,(R (R Z5047 u15 15) u79 79),Z1802,Z1802⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6783,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3424,(R Z7824 u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3780,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1180,(R (R (R Z4739 u15 15) u78 78) u79 79),Z1180,Z1180⟩,⟨Z2020,(R Z5562 u109 109),Z2020,Z2020⟩,⟨(R u53 Z2761 53),Z7087,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z387,(R Z4025 u78 78),Z387,Z387⟩,⟨Z1349,(R Z4873 u78 78),Z1349,Z1349⟩,⟨(R u106 Z2175 106),Z6254,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2939 121),(R Z7358 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4192,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 Z1581 96),(R (R Z4975 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u106 Z2284 106),(R (R Z6652 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7672 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z1010 68),Z4414,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),Z5203,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2634 u52 52),Z6843,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3603,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z1108 86),Z4537,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1924,(R Z5313 u91 91),Z1924,Z1924⟩,⟨(R u116 Z2704 116),Z6923,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u65 Z213 65),Z3854,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1235,(R Z4787 u78 78),Z1235,Z1235⟩,⟨Z2046,Z5872,Z2046,Z2046⟩,⟨(R u53 Z2821 53),(R Z7184 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z466 u42 42),(R (R (R Z4063 u15 15) u79 79) u91 91),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1436,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1436,Z1436⟩,⟨(R Z2212 u47 47),(R Z6338 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2979 121),Z7444,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4250,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5009 u15 15) u79 79),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z6730 u64 64) u128 128),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3319,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3680,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1128 86),(R Z4628 u109 109),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1965,Z5413,Z1965,Z1965⟩,⟨(R u53 Z2726 53),Z6992,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z317,Z3880,Z317,Z317⟩,⟨Z1302,(R Z4817 u78 78),Z1302,Z1302⟩,⟨Z2070,(R (R Z6097 u64 64) u128 128),Z2070,Z2070⟩,⟨(R (R Z2884 u52 52) u64 64),(R (R Z7256 u64 64) u128 128),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4089 u15 15) u79 79) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1485,(R (R Z4943 u15 15) u79 79),Z1485,Z1485⟩,⟨Z2236,(R (R Z6448 u64 64) u128 128),Z2236,Z2236⟩,⟨(R u121 Z3027 121),(R (R Z7538 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z899,(R Z4314 u91 91),Z899,Z899⟩,⟨(R u106 Z1752 106),(R (R (R Z5034 u15 15) u79 79) u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2491,Z6764,Z2491,Z2491⟩,⟨Z3382,(R (R Z7781 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3738,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1163,Z4692,Z1163,Z1163⟩,⟨(R Z2003 u47 47),(R Z5504 u91 91),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2747 117),Z7053,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3988 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1331,(R (R Z4851 u78 78) u109 109),Z1331,Z1331⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6174,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2927 57),(R Z7329 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4109 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u86 Z1531 86),(R (R (R Z4961 u15 15) u79 79) u91 91),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2268 u42 42),(R Z6554 u46 46),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u116 Z3098 116),(R (R Z7622 u64 64) u128 128),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z970,(R Z4356 u91 91),Z970,Z970⟩,⟨Z1813,(R (R Z5051 u15 15) u79 79),Z1813,Z1813⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6789 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3430,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3789,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1192,(R (R (R Z4744 u15 15) u78 78) u79 79),Z1192,Z1192⟩,⟨Z2025,Z5585,Z2025,Z2025⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7098,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4034 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1364,(R (R Z4879 u78 78) u109 109),Z1364,Z1364⟩,⟨(R u106 Z2179 106),Z6272,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2943 121),(R Z7379 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z655,Z4200,Z655,Z655⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z4991 u15 15) u79 79),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2313,(R (R Z6670 u64 64) u128 128),Z2313,Z2313⟩,⟨(R Z3206 u128 128),(R (R Z7681 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u116 (R u68 Z1016 68) 116),Z4477,(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u68 Z1857 68),(R Z5210 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2645 116),(R Z6865 u46 46),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1115 86),(R Z4589 u109 109),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z1948 u46 46),Z5339,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u116 Z2709 116),Z6936,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z225,Z3861,Z225,Z225⟩,⟨(R u121 Z1268 121),(R Z4793 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2056,Z5974,Z2056,Z2056⟩,⟨(R u117 Z2835 117),(R Z7199 u47 47),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4067 u15 15) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1447,(R (R Z4928 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2221,Z6362,Z2221,Z2221⟩,⟨Z2999,(R (R Z7460 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z840 65),Z4266,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R (R Z5022 u15 15) u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6736,Z2454,Z2454⟩,⟨Z3337,Z7736,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3691,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1132,(R Z4642 u109 109),Z1132,Z1132⟩,⟨Z1969,(R Z5429 u91 91),Z1969,Z1969⟩,⟨(R u53 Z2732 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3884,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1311,(R Z4825 u78 78),Z1311,Z1311⟩,⟨Z2076,Z6106,Z2076,Z2076⟩,⟨(R u116 Z2897 116),(R Z7280 u47 47),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4094 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1497,(R (R Z4947 u15 15) u79 79),Z1497,Z1497⟩,⟨Z2240,(R (R Z6490 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u121 Z3039 121),(R Z7574 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z917,(R Z4326 u91 91),Z917,Z917⟩,⟨Z1771,(R (R Z5038 u15 15) u79 79),Z1771,Z1771⟩,⟨(R Z2501 u128 128),Z6772,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3390,(R (R Z7802 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3758,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1169,Z4718,Z1169,Z1169⟩,⟨Z2008,(R Z5508 u91 91),Z2008,Z2008⟩,⟨(R u117 Z2751 117),Z7061,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4004 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1337,(R Z4855 u78 78),Z1337,Z1337⟩,⟨(R u121 Z2125 121),Z6210,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2931 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z599,(R (R Z4114 u15 15) u79 79),Z599,Z599⟩,⟨(R u96 Z1539 96),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u106 Z2272 106),(R (R Z6568 u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z982 4),Z4374,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1817,(R (R Z5055 u15 15) u79 79),Z1817,Z1817⟩,⟨(R Z2582 u52 52),(R (R Z6817 u64 64) u128 128),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3471,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3809,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2029,(R Z5729 u109 109),Z2029,Z2029⟩,⟨(R u117 Z2787 117),Z7118,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4041 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1397,(R Z4883 u78 78),Z1397,Z1397⟩,⟨(R u106 Z2183 106),(R Z6284 u47 47),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2947 57),(R (R Z7391 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z663,Z4217,Z663,Z663⟩,⟨(R u96 Z1637 96),(R (R Z4996 u15 15) u79 79),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2320 u46 46),(R (R Z6688 u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7688,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),Z4486,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u116 (R u68 Z1863 68) 116),(R Z5221 u91 91),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u116 Z2649 116),(R (R Z6877 u64 64) u128 128),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1120 86),Z4598,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1954,Z5386,Z1954,Z1954⟩,⟨(R u116 Z2715 116),(R (R Z6958 u64 64) u128 128),(R u116 Z2715 116),(R u116 Z2715 116)⟩⟩,⟨⟨(R Z251 u22 22),Z3868,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u121 Z1280 121),(R (R Z4799 u78 78) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2060,(R Z6014 u46 46),Z2060,Z2060⟩,⟨(R u117 Z2845 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z517,(R (R Z4076 u15 15) u79 79),Z517,Z517⟩,⟨Z1471,(R (R Z4933 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2225,(R Z6388 u46 46),Z2225,Z2225⟩,⟨(R u57 Z3003 57),(R (R Z7482 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4281 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R (R Z5026 u15 15) u79 79),Z1712,Z1712⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6740,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3353,(R (R Z7753 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3726,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1146,Z4658,Z1146,Z1146⟩,⟨Z1973,(R Z5460 u91 91),Z1973,Z1973⟩,⟨(R u117 Z2738 117),(R Z7028 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3943 u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1317,(R Z4842 u78 78),Z1317,Z1317⟩,⟨Z2080,Z6130,Z2080,Z2080⟩,⟨(R u57 Z2914 57),(R (R Z7287 u46 46) u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4098 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1506,(R (R Z4951 u15 15) u79 79),Z1506,Z1506⟩,⟨Z2248,(R Z6518 u46 46),Z2248,Z2248⟩,⟨(R (R Z3074 u52 52) u64 64),(R (R Z7587 u64 64) u128 128),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨Z935,(R (R Z4337 u91 91) u109 109),Z935,Z935⟩,⟨Z1789,(R (R Z5043 u15 15) u79 79),Z1789,Z1789⟩,⟨(R Z2505 u128 128),Z6779,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3417,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3763,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1176,(R (R (R Z4734 u15 15) u78 78) u79 79),Z1176,Z1176⟩,⟨Z2013,(R Z5534 u109 109),Z2013,Z2013⟩,⟨(R u53 Z2755 53),Z7072,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4016 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1343,(R (R Z4868 u78 78) u109 109),Z1343,Z1343⟩,⟨(R u106 Z2167 106),(R Z6222 u47 47),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2935 121),Z7353,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4118 u15 15) u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1566,(R (R (R Z4971 u15 15) u79 79) u109 109),Z1566,Z1566⟩,⟨(R u106 Z2279 106),(R (R Z6626 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7651 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z1002 68),Z4398,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z5196,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2602 116),Z6829,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3828,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1216 96),(R Z4772 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2036,Z5809,Z2036,Z2036⟩,⟨(R u53 Z2807 53),(R Z7133 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4053 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1415 u32 32),(R Z4889 u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2187 106),Z6302,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2953 57),Z7413,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4222 u109 109),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u96 Z1644 96),(R (R Z5000 u15 15) u79 79),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u106 Z2391 106),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3237 u47 47),(R Z7715 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u117 Z1062 117),Z4498,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1879 53),Z5232,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u116 Z2694 116),Z6886,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3586⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36668 ok36668)
