import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s30992 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3391789) (lf 7010555471708161441828) (lf 286725)) (node (lf 100617059360931) (lf 837764094328520748) (lf 100617059360931) (lf 100617059360931)) (node (lf 140200551833775) (lf 139646433361998) (lf 140200551833775) (lf 140200551833775)) (node (lf 134705812644005) (lf 5903633721598635327502) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1138699) (lf 3391845) (lf 7969849224932702535736) (lf 1138699)) (node (lf 130304007577741) (lf 100067638165556) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980291) (lf 1022408384407977998) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 8560181040999756775438) (lf 1859787) (lf 1859787))) (node (node (lf 14161191059) (lf 95666571952174) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 12482936890) (lf 12282388627) (lf 12282388627)) (node (lf 5973385237) (lf 1044959918857977888) (lf 5973385237) (lf 5973385237)) (node (lf 8121131109) (lf 6051252714582900473878) (lf 8121131109) (lf 8121131109))) (node (node (lf 12684796045) (lf 16644104312) (lf 12684796045) (lf 12684796045)) (node (lf 94300641405253634983526424) (lf 139652607492186) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510305365) (lf 1022439175700070488) (lf 6510305365) (lf 6510305365)) (node (lf 2072701) (lf 7969786158045244817434) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597575) (lf 3178809) (lf 7674728330355460833316) (lf 1597575)) (node (lf 7046766629) (lf 918828889500385324) (lf 7046766629) (lf 7046766629)) (node (lf 55531042054213) (lf 125351842578516) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 7231817309306648477710) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887797105876965343236) (lf 3457393) (lf 8191291220809935880252) (lf 9887797105876965343236)) (node (lf 34637770711055) (lf 136351522422836) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724033677) (lf 1022407285298987028) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 6936669407425293664276) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517546404981246148614) (lf 1144013270459334708) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996995733) (lf 102262098214970) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610110881943) (lf 1022424878693253158) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523817079) (lf 7969732112650693017622) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375858209) (lf 1135019265344110668) (lf 6375858209) (lf 6375858209)) (node (lf 94905178124558541550665770) (lf 16643981424) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510338139) (lf 5903633720499123699724) (lf 6510338139) (lf 6510338139)) (node (lf 9408965512754617893054) (lf 8191093047033168429088) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1613957) (lf 3342661) (lf 8560145025396877279270) (lf 1613957)) (node (lf 3154485291) (lf 810743596881182766) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 9298185953719744233562) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227497) (lf 6493992582353198022670) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 95667176464518) (lf 3219847) (lf 8560226106682844512324) (lf 95667176464518)) (node (lf 8781442908838841073806) (lf 981883681256456244) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 1022413882503069718) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 6789194534027151147028) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972959257) (lf 13691297868) (lf 5972959257) (lf 5972959257)) (node (lf 34638441930791) (lf 14362001486) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348821) (lf 1022421581366280248) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783927) (lf 7305757412386998288406) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805772432) (lf 138547525812308) (lf 10805772432) (lf 10805772432)) (node (lf 1548349) (lf 1135019264605585484) (lf 1548349) (lf 1548349)) (node (lf 8523604047) (lf 8560009903114404757516) (lf 8523604047) (lf 8523604047)) (node (lf 3195149) (lf 6936804522011184791584) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79791760605869320014184452) (lf 3277145) (lf 8560145030894435418160) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 95663954706478) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973352521) (lf 1022407284762116108) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 8191183109130111352846) (lf 909411) (lf 909411))) (node (node (lf 14026940559) (lf 783720902088310828) (lf 14026940559) (lf 14026940559)) (node (lf 97318457409704) (lf 126456051843126) (lf 97318457409704) (lf 97318457409704)) (node (lf 114912656949392) (lf 1022431474957811738) (lf 114912656949392) (lf 114912656949392)) (node (lf 811059) (lf 7674701299961603538964) (lf 811059) (lf 811059))) (node (node (lf 14698111123) (lf 1089632) (lf 14698111123) (lf 14698111123)) (node (lf 105015642841255) (lf 16912449620) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354006220952) (lf 1022435875420307518) (lf 136354006220952) (lf 136354006220952)) (node (lf 16712114409) (lf 8560262110191096102934) (lf 16712114409) (lf 16712114409))) (node (node (lf 125906229436579) (lf 1035953267681312868) (lf 125906229436579) (lf 125906229436579)) (node (lf 16980091053) (lf 117654187327566) (lf 16980091053) (lf 16980091053)) (node (lf 53332287299617) (lf 8191201122429109239820) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326231) (lf 7674728328156437577760) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3440943) (lf 8191147092427720228900) (lf 155659)) (node (lf 6715398561535624495238) (lf 117659287601196) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 139650796044462) (lf 1117010363385823316) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074085041039229124) (lf 6789077437138304417806) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9597722763) (lf 3359079) (lf 8191291218610912624696) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 102266661453876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698504331) (lf 1022420479036063758) (lf 14698504331) (lf 14698504331)) (node (lf 9224444023323630321834) (lf 8191327224318187470862) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013756563) (lf 1116988374025961518) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 125356808634426) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 1022420480512458788) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566549) (lf 6936696430122569564182) (lf 8389566549) (lf 8389566549))) (node (node (lf 103364831690892) (lf 17046683653) (lf 103364831690892) (lf 103364831690892)) (node (lf 136901614297269) (lf 16643981408) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389353557) (lf 5903597691702104670220) (lf 8389353557) (lf 8389353557)) (node (lf 1139548161054703804) (lf 7969849208440028119066) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1335443) (lf 3309881) (lf 8560289139485441769508) (lf 1335443)) (node (lf 11342766245) (lf 1035922479140945964) (lf 11342766245) (lf 11342766245)) (node (lf 125907840311491) (lf 136347495825492) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076843046387410583718) (lf 8559982882616152113166) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11610988683) (lf 3391859) (lf 7969876249829001691198) (lf 11610988683)) (node (lf 97318524510351) (lf 8043699249423435006004) (lf 97318524510351) (lf 97318524510351)) (node (lf 936861435992506508) (lf 1022420479438716948) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906480301) (lf 6936696429023057936404) (lf 15906480301) (lf 15906480301))) (node (node (lf 7896026202252887867526) (lf 100064618463286) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973625493) (lf 13690847308) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631447) (lf 1044959919260631078) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800679) (lf 7305658333195195957270) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228079631) (lf 9060483150) (lf 4228079631) (lf 4228079631)) (node (lf 94905178124557991190806554) (lf 139654889193596) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701903) (lf 7305586270103599759372) (lf 69825498701903) (lf 69825498701903)) (node (lf 2081020) (lf 7010510433512864399392) (lf 2081020) (lf 2081020)))) (node (node (node (lf 319495) (lf 3408207) (lf 6936804530807277813808) (lf 319495)) (node (lf 11611234467) (lf 11677630510) (lf 11611234467) (lf 11611234467)) (node (lf 1035937878814244998) (lf 126451354222688) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835916005) (lf 7010510423617259749390) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214731791) (lf 3441021) (lf 8560226107782356140102) (lf 2214731791)) (node (lf 1450033) (lf 9371972909123995729972) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 1022424877619511318) (lf 62128917192783) (lf 62128917192783)) (node (lf 139654017630382) (lf 7231952420594004721684) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 12416393367) (lf 1105998) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730989123407855654) (lf 15435874382) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348761) (lf 1022435875017654328) (lf 53332287348761) (lf 53332287348761)) (node (lf 2039929) (lf 7231979443291280621590) (lf 2039929) (lf 2039929))) (node (node (lf 11476967587) (lf 1117012563281772634) (lf 11476967587) (lf 11476967587)) (node (lf 68723570810925) (lf 981896876469731404) (lf 68723570810925) (lf 68723570810925)) (node (lf 139652943790294) (lf 7969732107153134878732) (lf 139652943790294) (lf 139652943790294)) (node (lf 3326221) (lf 8191183119025716002848) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646727) (lf 3473755) (lf 8191246178216592326704) (lf 1646727)) (node (lf 90673421238057828838834188) (lf 963865983540953134) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027399367) (lf 1022420478901846028) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 7231979438893234110478) (lf 811051) (lf 811051))) (node (node (lf 11879587985) (lf 810742499986800684) (lf 11879587985) (lf 11879587985)) (node (lf 97318323159184) (lf 139650191573046) (lf 97318323159184) (lf 97318323159184)) (node (lf 6107619411) (lf 1022408385615937568) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 7969930269934786052116) (lf 2007267) (lf 2007267))) (node (node (lf 120409073868947) (lf 15301910628) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802505322647) (lf 125358687682646) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 1022435875822960708) (lf 1794139) (lf 1794139)) (node (lf 16712016057) (lf 7010483408616565243930) (lf 16712016057) (lf 16712016057))) (node (node (lf 8412526037914533249156) (lf 1135033558995271782) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228341815) (lf 1026940568519524430) (lf 4228341815) (lf 4228341815)) (node (lf 843875) (lf 8191246158425383026700) (lf 843875) (lf 843875)) (node (lf 3244321) (lf 7969885240535582031904) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548899) (lf 3260721) (lf 8560118002699601379364) (lf 548899)) (node (lf 8486322024707295297670) (lf 126455380754476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13356277955) (lf 1035947767908483156) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 7305586271203111387150) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403045515) (lf 3309929) (lf 7969849227131725791292) (lf 10403045515)) (node (lf 8707709974640019669132) (lf 12080234548) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448837) (lf 936826794463068174) (lf 5436448837) (lf 5436448837)) (node (lf 7584194637) (lf 6789077440436839301140) (lf 7584194637) (lf 7584194637))) (node (node (lf 10182836929063844724740) (lf 12080685108) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538661720085) (lf 138550948364346) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151174) (lf 1022431475628900388) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852433461) (lf 7674566193072293806102) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214813711) (lf 112159246368844) (lf 2214813711) (lf 2214813711)) (node (lf 136901614280857) (lf 15301738596) (lf 136901614280857) (lf 136901614280857)) (node (lf 8389402701) (lf 6936615359831718608908) (lf 8389402701) (lf 8389402701)) (node (lf 14093884496544902398014) (lf 8560289133987883630618) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1089541) (lf 3473723) (lf 8191147093527231856678) (lf 1089541)) (node (lf 11879653541) (lf 1135001672419541036) (lf 11879653541) (lf 11879653541)) (node (lf 1026930679425286276) (lf 8486529212276024311894) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755045) (lf 6789122473134578204686) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13758734477) (lf 3252619) (lf 8560226103384309628990) (lf 13758734477)) (node (lf 131404458762415) (lf 1116991671688085556) (lf 131404458762415) (lf 131404458762415)) (node (lf 1062963875027648652) (lf 1022431474555158548) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523751535) (lf 7969714097152671875092) (lf 8523751535) (lf 8523751535))) (node (node (lf 1677910037) (lf 12482723845) (lf 1677910037) (lf 1677910037)) (node (lf 134702322458773) (lf 13690994764) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 1022425978875985968) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 7010555464011580047382) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375530511) (lf 138547525812302) (lf 6375530511) (lf 6375530511)) (node (lf 103916399648923) (lf 1144026463994495052) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364451415) (lf 6125039685380314759180) (lf 69825364451415) (lf 69825364451415)) (node (lf 3514795) (lf 6789194540624220913696) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 3244369) (lf 8560118009296671146032) (lf 1368199)) (node (lf 12550791339) (lf 125356003328046) (lf 12550791339) (lf 12550791339)) (node (lf 1646665) (lf 9298194966416557129828) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 6936768483318561112078) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3288473613) (lf 3383707) (lf 8191327260602071187536) (lf 3288473613)) (node (lf 62125695672337) (lf 102266795671606) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553310987325458780586000) (lf 1022435872735952918) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510992432) (lf 7010609506107596963860) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14563877013) (lf 1106004) (lf 14563877013) (lf 14563877013)) (node (lf 105015777091763) (lf 17046683726) (lf 105015777091763) (lf 105015777091763)) (node (lf 103971162662587912732344344) (lf 1022424880169648188) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13872496543863466033208) (lf 8560145016600784257046) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8338730055520019054755) (lf 125353386082400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12685107381) (lf 1144026463994642508) (lf 12685107381) (lf 12685107381)) (node (lf 6510338129) (lf 7010555458514021908492) (lf 6510338129) (lf 6510338129)) (node (lf 3195157) (lf 7969840204539308245024) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646725) (lf 3277149) (lf 8191327243009885143088) (lf 1646725)) (node (lf 103915460059301) (lf 1135002771931168814) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564270277) (lf 1022431474018287628) (lf 14564270277) (lf 14564270277)) (node (lf 1941731) (lf 8191210130727875624974) (lf 1941731) (lf 1941731))) (node (node (lf 1204243) (lf 11543830572) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 9150548930943806783542) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 1022420480244023328) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 5903651740395191353366) (lf 2023635) (lf 2023635))) (node (node (lf 10805797005) (lf 15436144742) (lf 10805797005) (lf 10805797005)) (node (lf 9076626847213796245654) (lf 138552827412566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 1022435875957178438) (lf 122610245066907) (lf 122610245066907)) (node (lf 1024123) (lf 8191075029336124031002) (lf 1024123) (lf 1024123))) (node (node (lf 56628540203047) (lf 7527082324569524437036) (lf 56628540203047) (lf 56628540203047)) (node (lf 8523341883) (lf 126450683084878) (lf 8523341883) (lf 8523341883)) (node (lf 1859747) (lf 5534689832924518449166) (lf 1859747) (lf 1859747)) (node (lf 3227941) (lf 8191291205416773091360) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 8191201135623248773156) (lf 1597573)) (node (lf 3825541159) (lf 139649520484396) (lf 3825541159) (lf 3825541159)) (node (lf 14161600707) (lf 126450683084884) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 8559964868217642598414) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624369291) (lf 3285391) (lf 8191237177614407335996) (lf 13624369291)) (node (lf 34637904994343) (lf 12080382004) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724082885) (lf 1044959917650018318) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693613) (lf 7674521155976508391444) (lf 7315693613) (lf 7315693613))) (node (node (lf 12147957909) (lf 98965106884660) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447603) (lf 918836586081779770) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748167) (lf 1022413883576811558) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549861) (lf 6493992586751244533782) (lf 16980549861) (lf 16980549861))) (node (node (lf 4228128791) (lf 1026932874152804428) (lf 4228128791) (lf 4228128791)) (node (lf 1116994424628641944) (lf 15435956326) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1826911) (lf 8559928838321111941132) (lf 1826911) (lf 1826911)) (node (lf 17114783935) (lf 7010501426313609642016) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 565253) (lf 3350935) (lf 7010609516003201613862) (lf 565253)) (node (lf 15637815465) (lf 94565516967980) (lf 15637815465) (lf 15637815465)) (node (lf 56630687899719) (lf 119854284406874) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243913) (lf 7674566188674247294990) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5301985295) (lf 3449251) (lf 7674737355146901635140) (lf 5301985295)) (node (lf 105015105872015) (lf 1135006070466052148) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104501263) (lf 1022401787874983958) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927759) (lf 6936714443421567451156) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214797333) (lf 102263641767994) (lf 2214797333) (lf 2214797333)) (node (lf 9002839869819446395028) (lf 136353133035596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 1022439173015715888) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130775) (lf 7010591492808599076886) (lf 16712130775) (lf 16712130775))) (node (node (lf 10551960982613441822734) (lf 125353251864660) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 9224227824150620029082) (lf 1026932871938080844) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8523604059) (lf 7305631306099873546252) (lf 8523604059) (lf 8523604059)) (node (lf 3227913) (lf 7674638256163890004000) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598033) (lf 3424599) (lf 7969840213335401267248) (lf 598033)) (node (lf 6862972516324592599178) (lf 139649654702126) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047028807) (lf 1022398488668962828) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 8191147080333092323342) (lf 909421) (lf 909421))) (node (node (lf 5436219409) (lf 3506559) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914660876304) (lf 117659958689846) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912656949392) (lf 1022413882771505178) (lf 114912656949392) (lf 114912656949392)) (node (lf 974947) (lf 8191201126827155750932) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 14630469637) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 15301640276) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762043081) (lf 1044959920737026108) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130793) (lf 8191246163922941165590) (lf 16712130793) (lf 16712130793))) (node (node (lf 88255274378863047984037892) (lf 7516979207) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091067) (lf 119852807913550) (lf 16980091067) (lf 16980091067)) (node (lf 53332689952801) (lf 8191147079233580695564) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326229) (lf 7674701306558673305632) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1384601) (lf 3473761) (lf 7969840217733447778360) (lf 1384601)) (node (lf 97318390243469) (lf 1035923578652721198) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638143177) (lf 1022399588314824718) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 8191237152325639897102) (lf 1958115) (lf 1958115))) (node (node (lf 5570207763) (lf 819750798618968110) (lf 5570207763) (lf 5570207763)) (node (lf 12148170915) (lf 9298194941127789690934) (lf 12148170915) (lf 12148170915)) (node (lf 5704933445) (lf 1022425977802244128) (lf 5704933445) (lf 5704933445)) (node (lf 1859763) (lf 7674539171474529533974) (lf 1859763) (lf 1859763))) (node (node (lf 12684845197) (lf 1106032) (lf 12684845197) (lf 12684845197)) (node (lf 31339772813353) (lf 126458467762266) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126021967331868826) (lf 999913473130086480) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2072827) (lf 6789194537325686030362) (lf 2072827) (lf 2072827))) (node (node (lf 88859811120685952419553286) (lf 8412526040109193527340) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8523341871) (lf 1135032458745249870) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280612) (lf 7010429358823966933006) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211559) (lf 8560289137286418513952) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90119) (lf 3440941) (lf 7231916400593078714404) (lf 90119)) (node (lf 127005338427555) (lf 112161729380396) (lf 127005338427555) (lf 127005338427555)) (node (lf 105015844192430) (lf 981902372551442516) (lf 105015844192430) (lf 105015844192430)) (node (lf 128108474179749) (lf 6051207674188580175886) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1006739467) (lf 3424613) (lf 8191210153817619808312) (lf 1006739467)) (node (lf 103915460010125) (lf 819754093865517108) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698520779) (lf 792711606386950158) (lf 14698520779) (lf 14698520779)) (node (lf 1859755) (lf 7969930266636251168782) (lf 1859755) (lf 1859755))) (node (node (lf 10403111059) (lf 95666437783598) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 117660227125306) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 1022408385884373028) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131093) (lf 6125039690877872898070) (lf 8121131093) (lf 8121131093))) (node (node (lf 846764701211852940) (lf 16912449541) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 11511308765289750265880) (lf 15301640288) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510305357) (lf 1044959922616074328) (lf 6510305357) (lf 6510305357)) (node (lf 14020088513050675347516) (lf 8191147086930162090010) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1204363) (lf 3211577) (lf 7969930278730879074340) (lf 1204363)) (node (lf 3825606697) (lf 981879282807193644) (lf 3825606697) (lf 3825606697)) (node (lf 55531042086981) (lf 1117018059967332436) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 7674539167076483022862) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 8191327249606954909756) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169870) (lf 138550545711156) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 1022408384810631188) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 6051252713483388846100) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782145171) (lf 837769595174993974) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517816152213) (lf 102261024522298) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 1022425978204897318) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147495) (lf 6494001593950499291158) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127759) (lf 9060384846) (lf 1812127759) (lf 1812127759)) (node (lf 94905178124558541550665754) (lf 16912449648) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001999) (lf 6493929530858903093260) (lf 53332690001999) (lf 53332690001999)) (node (lf 17114833145) (lf 8560027928508030550048) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 1105927) (lf 3211591) (lf 7969930279830390702118) (lf 1105927)) (node (lf 3959791659) (lf 102266258800686) (lf 3959791659) (lf 3959791659)) (node (lf 118210990497987) (lf 9298276025712291807322) (lf 118210990497987) (lf 118210990497987)) (node (lf 66527500738633) (lf 6936714440123032567822) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 95667109314694) (lf 3375485) (lf 8191327254005001420868) (lf 95667109314694)) (node (lf 8781505959783715651726) (lf 9298140896832749518900) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750412365) (lf 1022418280549646358) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 6936768486617095995412) (lf 17114718439) (lf 17114718439))) (node (node (lf 5973155865) (lf 13691314252) (lf 5973155865) (lf 5973155865)) (node (lf 34638441930775) (lf 14630469710) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426882133) (lf 1022424879901212728) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 7674692293861860409366) (lf 16577781975) (lf 16577781975))) (node (node (lf 1335331) (lf 117656804655190) (lf 1335331) (lf 1335331)) (node (lf 33539064504365) (lf 981896875395989580) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699612375) (lf 6493992581253686394892) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244301) (lf 7010591498306157215776) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1187975) (lf 3359067) (lf 7674728336952530599984) (lf 1187975)) (node (lf 33538393350157) (lf 1026916379263615022) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047094345) (lf 1022408384273760268) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 7010609502809062080526) (lf 909387) (lf 909387))) (node (node (lf 10805715085) (lf 783720902222528556) (lf 10805715085) (lf 10805715085)) (node (lf 797232803100295312) (lf 12214730806) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728595) (lf 1022435873004388378) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 7969849205141493235732) (lf 679987) (lf 679987))) (node (node (lf 12550627467) (lf 786439) (lf 12550627467) (lf 12550627467)) (node (lf 105015642841239) (lf 17046683732) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117012018962432152) (lf 1044959920871243838) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712114393) (lf 8560289131788860375062) (lf 16712114393) (lf 16712114393))) (node (node (lf 125906229502117) (lf 1117018060839911524) (lf 125906229502117) (lf 125906229502117)) (node (lf 1135011022429913260) (lf 117655261069390) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12986944728738332016672) (lf 7674701295563557027852) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3162395) (lf 7969876233336327274528) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286731) (lf 3457327) (lf 8560081973902582349860) (lf 286731)) (node (lf 8486285992611741450374) (lf 119858310889516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 139650796011694) (lf 1135024762163740756) (lf 139650796011694) (lf 139650796011694)) (node (lf 9003074085041039229092) (lf 6936651389728249266190) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10403029131) (lf 3424615) (lf 8191327247407931654200) (lf 10403029131)) (node (lf 8707709976289488486564) (lf 837768491972378676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 1022421578547707918) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 8560289127390813863950) (lf 1941613) (lf 1941613))) (node (node (lf 14161240211) (lf 819754097288069172) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286629) (lf 126456320278586) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775720983) (lf 1022421580024102948) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566517) (lf 7010483406417541988374) (lf 8389566517) (lf 8389566517))) (node (node (lf 103364428988556) (lf 17046741118) (lf 103364428988556) (lf 103364428988556)) (node (lf 136901614297257) (lf 16912449632) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389353549) (lf 6051171644292049518604) (lf 8389353549) (lf 8389353549)) (node (lf 2089087) (lf 8191210137324945391642) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3359035) (lf 6789194543922755797030) (lf 1597587)) (node (lf 11879653543) (lf 94565516820524) (lf 11879653543) (lf 11879653543)) (node (lf 125907840344261) (lf 9371927891819419615318) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 6051252710184853962766) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13758472331) (lf 3424627) (lf 8191246185913173721150) (lf 13758472331)) (node (lf 105015240155303) (lf 981883680853704756) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707800064226900869260) (lf 1022421578950361108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413527748780) (lf 7010483405318030360596) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 963870386017198214) (lf 100064618610742) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 134702591025317) (lf 13690896460) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 1022418282294476848) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 7674593214670058078230) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375563279) (lf 126452897726542) (lf 6375563279) (lf 6375563279)) (node (lf 105016045559987) (lf 1026932871938031692) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510338127) (lf 7674521151578461880332) (lf 6510338127) (lf 6510338127)) (node (lf 2081016) (lf 7674593220167616217120) (lf 2081016) (lf 2081016)))) (node (node (node (lf 581639) (lf 3440975) (lf 7010591507102250238000) (lf 581639)) (node (lf 12550774955) (lf 117659421818926) (lf 12550774955) (lf 12550774955)) (node (lf 8486466154191170060422) (lf 138546787516512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 7305658328797149446158) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3288473615) (lf 3473789) (lf 8191327255104513048646) (lf 3288473615)) (node (lf 62125695688749) (lf 1035926877858742324) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192781) (lf 1022425977131155478) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 7674674278363839266836) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14563877015) (lf 688133) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730989123407855638) (lf 917582) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769429) (lf 1022439173552586808) (lf 66526963769429) (lf 66526963769429)) (node (lf 66527500640313) (lf 7674701301061115166742) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013838499) (lf 1135026961791287386) (lf 12013838499) (lf 12013838499)) (node (lf 1423171021246464044) (lf 9150566957436944203852) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 17047478490) (lf 8191093036038052151308) (lf 17047478490) (lf 17047478490)) (node (lf 3211535) (lf 8560118000500578123808) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1187973) (lf 3490139) (lf 7969930285327948841008) (lf 1187973)) (node (lf 97318390292645) (lf 981880382318870574) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270279) (lf 1022421578413490188) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 7305766415188206534670) (lf 614443) (lf 614443))) (node (node (lf 14027071633) (lf 837764097616855084) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 8486421108292781178934) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 792721501991600160) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 8191291198819703324692) (lf 2007251) (lf 2007251))) (node (node (lf 120409073868939) (lf 15301927012) (lf 120409073868939) (lf 120409073868939)) (node (lf 7010591510958326464662) (lf 126458199326806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376087579) (lf 1022439174357893188) (lf 6376087579) (lf 6376087579)) (node (lf 16711884985) (lf 7231844337501482516506) (lf 16711884985) (lf 16711884985))) (node (node (lf 8412526040113556504708) (lf 138547525812336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216705591) (lf 1135026961187029070) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876195) (lf 8191291194421656813580) (lf 1876195) (lf 1876195)) (node (lf 3277089) (lf 8191246169420499304480) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 7010609514903689986084) (lf 1138821)) (node (lf 1384489) (lf 11543642156) (lf 1384489) (lf 1384489)) (node (lf 13624713411) (lf 1117012562409111636) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 7674521152677973508110) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3359083) (lf 8191210156016643063868) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 12080283700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 1022431474152505358) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 6936651393026784149524) (lf 7584194605) (lf 7584194605))) (node (node (lf 10182981044251920580612) (lf 12080021511) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93091568025198314593337380) (lf 139650460008506) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 1022435873675477028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980582645) (lf 7969714098252183502870) (lf 16980582645) (lf 16980582645))) (node (node (lf 4228128795) (lf 112159246417996) (lf 4228128795) (lf 4228128795)) (node (lf 833265998702641304) (lf 136354743648356) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389304397) (lf 7010402336126691033100) (lf 8389304397) (lf 8389304397)) (node (lf 14093884496544365527102) (lf 6493992592248802672672) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 106501) (lf 3522875) (lf 8560081975002093977638) (lf 106501)) (node (lf 12416524453) (lf 9298122878036193493036) (lf 12416524453) (lf 12416524453)) (node (lf 1026932878448541828) (lf 9150611998930776129622) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273498697) (lf 6936696425724523053070) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7527046280383705464964) (lf 3375481) (lf 8191327250706466537534) (lf 7527046280383705464964)) (node (lf 131403519221903) (lf 1135006070466002996) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232238784583) (lf 1022435872601735188) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584211023) (lf 8191075026037589147668) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214797335) (lf 12483338298) (lf 2214797335) (lf 2214797335)) (node (lf 6936804533563976614036) (lf 125358016593996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 1022431476434206768) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 7674638250666331865110) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375858199) (lf 117656804573268) (lf 6375858199) (lf 6375858199)) (node (lf 105015911276699) (lf 963882476215369804) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087639) (lf 6493974566855176880140) (lf 6376087639) (lf 6376087639)) (node (lf 3383707) (lf 6936768493214165762080) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 3342673) (lf 7010609521500759752752) (lf 1630343)) (node (lf 11745452171) (lf 11677859886) (lf 11745452171) (lf 11745452171)) (node (lf 4899528773) (lf 124805576613924) (lf 4899528773) (lf 4899528773)) (node (lf 9150634525732254580904) (lf 7010555459613533536270) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5435957261) (lf 3408255) (lf 8560262142076933308496) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 112162400469046) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901283135817486237712) (lf 1044959918186889238) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510795824) (lf 7231970434992514236436) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416458905) (lf 14362001413) (lf 12416458905) (lf 12416458905)) (node (lf 101717107957927) (lf 14362001492) (lf 101717107957927) (lf 101717107957927)) (node (lf 103972048106303450790821912) (lf 1022425979681292348) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 113643491687329514818043960) (lf 7674728322658879438870) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1351717) (lf 126450683084807) (lf 1351717) (lf 1351717)) (node (lf 139100906021045) (lf 9298185946023162839116) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338081) (lf 7231916387398939181068) (lf 6510338081) (lf 6510338081)) (node (lf 3227925) (lf 8191201133424225517600) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1253521) (lf 3318163) (lf 8560262124484747264048) (lf 1253521)) (node (lf 95119232770189) (lf 963865984212058158) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012101) (lf 1022435872064864268) (lf 15638012101) (lf 15638012101)) (node (lf 2056429) (lf 8560145012202737745934) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 94567060324396) (lf 1543675923) (lf 1543675923)) (node (lf 3691405347) (lf 8486529194683838267446) (lf 3691405347) (lf 3691405347)) (node (lf 14698569875) (lf 1022421579755667488) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 6493947550754970746902) (lf 2023603) (lf 2023603))) (node (node (lf 12684894363) (lf 917509) (lf 12684894363) (lf 12684894363)) (node (lf 9076653869361651826838) (lf 139652339056726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 1022439174492110918) (lf 122610245001371) (lf 122610245001371)) (node (lf 1040507) (lf 8560009910810986151962) (lf 1040507) (lf 1040507))) (node (node (lf 88858040197222780681601030) (lf 810742496161595436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228309039) (lf 7516979278) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 5903624714399380570126) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 8560226086891635212320) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 8560136017098110894116) (lf 1138823)) (node (lf 7046766631) (lf 918828887218683948) (lf 7046766631) (lf 7046766631)) (node (lf 14161633475) (lf 7516979284) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563297027211302) (lf 5903651735997144842254) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 7969885255928744820796) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 125356405981236) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 1022399588717477908) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389500973) (lf 7969669061156398088212) (lf 8389500973) (lf 8389500973))) (node (node (lf 810731505810817156) (lf 1026919680147488820) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740197) (lf 9298077849736501100602) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 1022418281623388198) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549813) (lf 6936714444521079078934) (lf 16980549813) (lf 16980549813))) (node (node (lf 6375612439) (lf 1035940073541779532) (lf 6375612439) (lf 6375612439)) (node (lf 1116994424494424216) (lf 136354877866086) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332690034775) (lf 5903624713299868942348) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114718431) (lf 7305649331493499338784) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1155205) (lf 3547567) (lf 7674701309857208188966) (lf 1155205)) (node (lf 15637881001) (lf 1135001672419639340) (lf 15637881001) (lf 15637881001)) (node (lf 56630687948871) (lf 1135026961187078234) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755017) (lf 7969714093854136991758) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81605370723237347941498886) (lf 3473785) (lf 8191246189211708604484) (lf 81605370723237347941498886)) (node (lf 131403384938639) (lf 8412679166894570913844) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465414) (lf 1022405086409916438) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927727) (lf 7231862348601457147924) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825410069) (lf 1026922978548154426) (lf 3825410069) (lf 3825410069)) (node (lf 9002857884217955877012) (lf 138552156323916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 1044959919931719728) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130743) (lf 7674674279463350894614) (lf 16712130743) (lf 16712130743))) (node (node (lf 1318945) (lf 125351037140999) (lf 1318945) (lf 1318945)) (node (lf 9224227824150619963546) (lf 1035940071327039564) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364418639) (lf 7674566187574735667212) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260681) (lf 7969786161343779700768) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335897) (lf 3473751) (lf 8191201142220318539824) (lf 335897)) (node (lf 1417261) (lf 918829986730311726) (lf 1417261) (lf 1417261)) (node (lf 5436416069) (lf 1022399588180606988) (lf 5436416069) (lf 5436416069)) (node (lf 893027) (lf 8560081961807954444302) (lf 893027) (lf 893027))) (node (node (lf 9731956877) (lf 3539327) (lf 9731956877) (lf 9731956877)) (node (lf 97318524526761) (lf 119858981978166) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912656949392) (lf 1022420479841370138) (lf 114912656949392) (lf 114912656949392)) (node (lf 974931) (lf 8560136008302017871892) (lf 974931) (lf 974931))) (node (node (lf 6107389979) (lf 14630821978) (lf 6107389979) (lf 6107389979)) (node (lf 135802505339063) (lf 15435874388) (lf 135802505339063) (lf 135802505339063)) (node (lf 136903762043033) (lf 1022424880303865918) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130777) (lf 8191291199919214952470) (lf 16712130777) (lf 16712130777))) (node (node (lf 88255274414891845003001860) (lf 9060614240) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 126450682986574) (lf 12685058221) (lf 12685058221)) (node (lf 6510288977) (lf 7674674273965792755724) (lf 6510288977) (lf 6510288977)) (node (lf 3162391) (lf 7969849211738563002400) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646745) (lf 3490145) (lf 8191201146618365050936) (lf 1646745)) (node (lf 130304007577765) (lf 95665028595758) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 1022401787338113038) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 8560172033800502018062) (lf 2056431) (lf 2056431))) (node (node (lf 10134659219) (lf 837765197128482862) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 1135007169977909302) (lf 12148170899) (lf 12148170899)) (node (lf 5704933397) (lf 1022431475360464928) (lf 5704933397) (lf 5704933397)) (node (lf 1728691) (lf 7969687076654419230742) (lf 1728691) (lf 1728691))) (node (node (lf 10805747853) (lf 16643981317) (lf 10805747853) (lf 10805747853)) (node (lf 31339772813337) (lf 14630649946) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126021967331803290) (lf 1022439175163199568) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2089211) (lf 6936768489915630878746) (lf 2089211) (lf 2089211))) (node (node (lf 96218610196643) (lf 8486313016404165951532) (lf 96218610196643) (lf 96218610196643)) (node (lf 105015911309487) (lf 1117019159478976590) (lf 105015911309487) (lf 105015911309487)) (node (lf 107598382910851810972958756) (lf 7674512145478718750734) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3227943) (lf 8560036937906308562980) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155655) (lf 3457325) (lf 7674638258362913259556) (lf 155655)) (node (lf 127005875298467) (lf 11543363628) (lf 127005875298467) (lf 127005875298467)) (node (lf 1144019321196298414) (lf 1026938369496236116) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 130307497435301) (lf 6124994650483552600078) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1812045835) (lf 3457381) (lf 7969876246530466807864) (lf 1812045835)) (node (lf 130304812884133) (lf 819754094670823476) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 1022413881966198798) (lf 13758980235) (lf 13758980235)) (node (lf 2056395) (lf 8191291195521168441358) (lf 2056395) (lf 2056395))) (node (node (lf 12013723795) (lf 981880385204600878) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 119859250413626) (lf 12550824083) (lf 12550824083)) (node (lf 5704818709) (lf 1022413883442593828) (lf 5704818709) (lf 5704818709)) (node (lf 8121131061) (lf 6493974572352735019030) (lf 8121131061) (lf 8121131061))) (node (node (lf 87971266199692) (lf 16912523388) (lf 87971266199692) (lf 87971266199692)) (node (lf 11511308765289616048152) (lf 15435874400) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8389402715) (lf 1044959923018727518) (lf 8389402715) (lf 8389402715)) (node (lf 16980549821) (lf 8191183115727181119514) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1335435) (lf 3227961) (lf 8560226089090658467876) (lf 1335435)) (node (lf 7046832169) (lf 94564443078700) (lf 7046832169) (lf 7046832169)) (node (lf 97926090784102505085681668) (lf 126451354222676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394310) (lf 7969687072256372719630) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9887797121270128132100) (lf 3539313) (lf 8560289152679581302844) (lf 9887797121270128132100)) (node (lf 91277957943849737030778894) (lf 139650057355316) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886822541) (lf 1022413882368851988) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484301) (lf 6493974571253223391252) (lf 16980484301) (lf 16980484301))) (node (node (lf 819738705199775878) (lf 837769595309211702) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103916265447589) (lf 981886979791339578) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 1022431475763118118) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 6936723451720333836310) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228079639) (lf 117656804573262) (lf 4228079639) (lf 4228079639)) (node (lf 94905178124558541550600218) (lf 17046683760) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701911) (lf 6936651388628737638412) (lf 69825498701911) (lf 69825498701911)) (node (lf 17047716088) (lf 6494001599448057430048) (lf 17047716088) (lf 17047716088)))) (node (node (node (lf 122887) (lf 3293511) (lf 8191291208715307974694) (lf 122887)) (node (lf 3959808043) (lf 112161863598126) (lf 3959808043) (lf 3959808043)) (node (lf 127008023044291) (lf 1035953265466703968) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642313) (lf 7010501416418004992014) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1187857) (lf 3391869) (lf 8560262135479863541828) (lf 1187857)) (node (lf 8781505959783715618958) (lf 98963563479092) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434573) (lf 1022420479572934678) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911023) (lf 7010555462912068419604) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893333) (lf 638981) (lf 10268893333) (lf 10268893333)) (node (lf 31339772698647) (lf 786510) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 1022431476971077688) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781943) (lf 7969840199041750106134) (lf 16577781943) (lf 16577781943))) (node (node (lf 2617548835) (lf 1026938371845161046) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860085) (lf 8412697194487219961932) (lf 68723570860085) (lf 68723570860085)) (node (lf 139652943790294) (lf 7010501415318493364236) (lf 139652943790294) (lf 139652943790294)) (node (lf 3260685) (lf 7674674284960909033504) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253511) (lf 3391835) (lf 7674737344151785357360) (lf 1253511)) (node (lf 33538124849165) (lf 1035923578652573742) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047159881) (lf 1022413881831981068) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 7674692289463813898254) (lf 909355) (lf 909355))) (node (node (lf 11879456909) (lf 810742499852582956) (lf 11879456909) (lf 11879456909)) (node (lf 97318457409680) (lf 136351656640566) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839167571) (lf 1044959918455324698) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 8191210134026410508308) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14698111115) (lf 1106016) (lf 14698111115) (lf 14698111115)) (node (lf 100617327796375) (lf 119861129461846) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117012018962432152) (lf 1022425980218163268) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712114361) (lf 6493974574551758274586) (lf 16712114361) (lf 16712114361))) (node (node (lf 6641602578041397330052) (lf 1135032459349426276) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 1144031961552699470) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 7674728317161321299980) (lf 1859683) (lf 1859683)) (node (lf 3408159) (lf 8560172043696106668064) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 548875) (lf 3211569) (lf 6936804524210208047140) (lf 548875)) (node (lf 8486322021408760414342) (lf 11543511084) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1597507) (lf 119853210615892) (lf 1597507) (lf 1597507)) (node (lf 8707908163813707907236) (lf 7010438366023221690382) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11476770955) (lf 3457383) (lf 8560289150480558047288) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 837768492375031860) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921869) (lf 1022424877082640398) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194661) (lf 5903633724897170210836) (lf 7584194661) (lf 7584194661))) (node (node (lf 7748434236364146507923) (lf 837768495663366196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 12483166266) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106488855) (lf 1022424878559035428) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564565) (lf 7231844335302459260950) (lf 7852564565) (lf 7852564565))) (node (node (lf 103364831641740) (lf 17046683655) (lf 103364831641740) (lf 103364831641740)) (node (lf 136901614297241) (lf 17046683744) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510256205) (lf 6124958620587021942796) (lf 6510256205) (lf 6510256205)) (node (lf 14093884496544902529118) (lf 8191291202118238208026) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597603) (lf 3391803) (lf 6936768496512700645414) (lf 1597603)) (node (lf 12416524455) (lf 981879282807242796) (lf 12416524455) (lf 12416524455)) (node (lf 918844288368394372) (lf 1026938369496318038) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 6125039686479826386958) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835723) (lf 3506547) (lf 7969930293024530235454) (lf 112711552835723)) (node (lf 97318524477583) (lf 1026919677798498356) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062963875027697804) (lf 1022424877485293588) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1957999) (lf 7305631310497920057364) (lf 1957999) (lf 1957999))) (node (node (lf 963870385950048390) (lf 1026920779524898870) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 134702591025301) (lf 117661435084876) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 1022420481317765168) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800631) (lf 6789194535126662774806) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375858203) (lf 136348368306254) (lf 6375858203) (lf 6375858203)) (node (lf 105016045559979) (lf 112157702864972) (lf 105016045559979) (lf 105016045559979)) (node (lf 8523620447) (lf 8191029985643268849676) (lf 8523620447) (lf 8523620447)) (node (lf 2064632) (lf 7969741125347505913888) (lf 2064632) (lf 2064632)))) (node (node (node (lf 1171591) (lf 3457359) (lf 7969822198936891752496) (lf 1171591)) (node (lf 11611234443) (lf 119858445107246) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575462789254) (lf 139646433362016) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1117020816129425608) (lf 8191102044336818536462) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5435957263) (lf 3539325) (lf 8560262136579375169606) (lf 5435957263)) (node (lf 62125695688745) (lf 9298194940028278063156) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192777) (lf 1022431474689376278) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129454063665) (lf 7969822183543728963604) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805780629) (lf 1089620) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123407757334) (lf 16643981390) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426865737) (lf 1044959920468590648) (lf 66526426865737) (lf 66526426865737)) (node (lf 13872496543863466164312) (lf 7969849206241004863510) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11476983971) (lf 1135026961925505114) (lf 11476983971) (lf 11476983971)) (node (lf 1423205656064065580) (lf 9298140910026889052236) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 17047478486) (lf 7010510422517748121612) (lf 17047478486) (lf 17047478486)) (node (lf 3244303) (lf 7010609512704666730528) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253509) (lf 3539291) (lf 8191291214212866113584) (lf 1253509)) (node (lf 103915728511147) (lf 95663954755630) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638012103) (lf 1022424876948422668) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 7674701296663068655630) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14027202705) (lf 11543085061) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 1026920777310175286) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 1022413883174158368) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 8560262109091584475156) (lf 2007219) (lf 2007219))) (node (node (lf 981886983751221386) (lf 15435874309) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9076653869361651925158) (lf 14362214486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825607806998102042) (lf 1044959921273897028) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136904835801273) (lf 7674566195271317061658) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8412526040113757855876) (lf 95669054717996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4228341807) (lf 1144034160575987790) (lf 4228341807) (lf 4228341807)) (node (lf 1892579) (lf 8560226075896518934540) (lf 1892579) (lf 1892579)) (node (lf 3178789) (lf 8560181050895361425440) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 7674692301558441803812) (lf 1204357)) (node (lf 2751782949) (lf 136350985551916) (lf 2751782949) (lf 2751782949)) (node (lf 14161584323) (lf 1135026961187029076) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 7969669057857863204878) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624270987) (lf 3391851) (lf 8560145037491505184828) (lf 13624270987)) (node (lf 1433647) (lf 117659824472116) (lf 1433647) (lf 1433647)) (node (lf 5436448781) (lf 1022435872199081998) (lf 5436448781) (lf 5436448781)) (node (lf 8389501029) (lf 7010438369321756573716) (lf 8389501029) (lf 8389501029))) (node (node (lf 10182981059645284720644) (lf 12080701492) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93091568025198314593337364) (lf 918836583800078394) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038389123694614) (lf 1022439172210409508) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712114405) (lf 8191075027137100775446) (lf 16712114405) (lf 16712114405))) (node (node (lf 6375612443) (lf 963882479503720524) (lf 6375612443) (lf 6375612443)) (node (lf 1116994424628740264) (lf 138553766936676) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1567305452923551820) (lf 7674485122781442850828) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 115457101795695841518534718) (lf 6789140497428692369440) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 172037) (lf 3195197) (lf 7674674288259443916838) (lf 172037)) (node (lf 15637749925) (lf 981879283209945132) (lf 15637749925) (lf 15637749925)) (node (lf 1026932878649892996) (lf 1026940568519573594) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731273498665) (lf 7010483402019495477262) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1171471) (lf 3408249) (lf 8560262132181328658494) (lf 1171471)) (node (lf 105015105904807) (lf 981883680853753908) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535523106831) (lf 1022439171136667668) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584210991) (lf 8560009907512451268628) (lf 7584210991) (lf 7584210991))) (node (node (lf 3825410071) (lf 12483354682) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759972) (lf 126457528238156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 1022435874480783408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114800375) (lf 7969786155846221561878) (lf 17114800375) (lf 17114800375))) (node (node (lf 6375858191) (lf 119855827861588) (lf 6375858191) (lf 6375858191)) (node (lf 105015911211163) (lf 981896874993287244) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 6789122472035066576908) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178761) (lf 7010555469509138186272) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204817) (lf 3359063) (lf 7305757426680649449520) (lf 204817)) (node (lf 12550758563) (lf 136351119769646) (lf 12550758563) (lf 12550758563)) (node (lf 5436416071) (lf 124807724097604) (lf 5436416071) (lf 5436416071)) (node (lf 1117020816129196200) (lf 7305703364793423233038) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3288604689) (lf 3441023) (lf 8560289163674697580624) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 12214452278) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901350691461164236816) (lf 1022405086678351898) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974965) (lf 7674692292762348781588) (lf 974965) (lf 974965))) (node (node (lf 14563942553) (lf 14362386518) (lf 14563942553) (lf 14563942553)) (node (lf 101717107957911) (lf 14630469716) (lf 101717107957911) (lf 101717107957911)) (node (lf 103972048137830297584074776) (lf 1022431477239513148) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543862660726840) (lf 7674737329858134196246) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 55528894341157) (lf 126452897726560) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685107373) (lf 1144026463994773580) (lf 12685107373) (lf 12685107373)) (node (lf 53332690018385) (lf 7674638245168773726220) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277077) (lf 7231979448788838760480) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384593) (lf 3375457) (lf 8560289146082511536176) (lf 1384593)) (node (lf 103915460059277) (lf 981880382721572910) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564335817) (lf 1044959917515800588) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 7305793436785970806798) (lf 1941707) (lf 1941707))) (node (node (lf 1812111379) (lf 94567060373548) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 1026920778115612726) (lf 12282405043) (lf 12282405043)) (node (lf 981902380672499858) (lf 1130507970812559392) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056419) (lf 7010456384819777716246) (lf 2056419) (lf 2056419))) (node (node (lf 10403094669) (lf 1089648) (lf 10403094669) (lf 10403094669)) (node (lf 9076653868811560468630) (lf 14630518874) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 1044959921408114758) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007707) (lf 6493992588950267789338) (lf 1007707) (lf 1007707))) (node (node (lf 88859811084653856798556166) (lf 810742496564248620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216672815) (lf 139646433230926) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731139018789) (lf 6493920524759159963662) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309861) (lf 8191327234213792120864) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 7674701308757696561188) (lf 1204359)) (node (lf 3288670245) (lf 918828887621337132) (lf 3288670245) (lf 3288670245)) (node (lf 8338874188302428700867) (lf 138546787385428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 6493947546356924235790) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155085) (lf 3408241) (lf 8191246184813662093372) (lf 1155085)) (node (lf 61026184060967) (lf 126455917625396) (lf 61026184060967) (lf 61026184060967)) (node (lf 112713566560397) (lf 1022401787740766228) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 8191029990041315360788) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 1035926879402246196) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 102261024473146) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881991) (lf 1022420480646676518) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443547829) (lf 7010501420816051503126) (lf 16443547829) (lf 16443547829))) (node (node (lf 4228128783) (lf 1117004866834595916) (lf 4228128783) (lf 4228128783)) (node (lf 1531963) (lf 138553901154406) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 6051198665889813790732) (lf 53332690034767) (lf 53332690034767)) (node (lf 17114718399) (lf 7674584212968361459744) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1220741) (lf 3195205) (lf 7969849215037097885734) (lf 1220741)) (node (lf 8560118009301034123428) (lf 1035922479812231212) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98530627489893313900199942) (lf 1144034160576036954) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642341) (lf 8191075022739054264334) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 783705509597364358) (lf 3506553) (lf 7969930296323065118788) (lf 783705509597364358)) (node (lf 7010555477762724118670) (lf 9150548929844295155764) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929465358) (lf 1022407285433204758) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735119) (lf 7674584206371291693076) (lf 8523735119) (lf 8523735119))) (node (node (lf 5972893717) (lf 1116994971095728186) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424645268) (lf 139651667968076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 1022420481854636088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 8191183113528157863958) (lf 17114783975) (lf 17114783975))) (node (node (lf 6509830169) (lf 125353386082388) (lf 6509830169) (lf 6509830169)) (node (lf 9224218816401005428890) (lf 112157702914124) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376054863) (lf 7969714092754625363980) (lf 6376054863) (lf 6376054863)) (node (lf 3293449) (lf 8191147090228696973344) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598041) (lf 3490135) (lf 7969849220534656024624) (lf 598041)) (node (lf 26941055131685) (lf 918829987938271278) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973286981) (lf 1022401787203895308) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 7010591488410552565774) (lf 893003) (lf 893003))) (node (node (lf 10805715087) (lf 1089543) (lf 10805715087) (lf 10805715087)) (node (lf 97318524526737) (lf 12214599734) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027423888) (lf 1022424877887946778) (lf 14027423888) (lf 14027423888)) (node (lf 974899) (lf 7231979442191768993812) (lf 974899) (lf 974899))) (node (node (lf 10404369013426299748362) (lf 14630838362) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 101717107859607) (lf 917588) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354006221000) (lf 1022431477373730878) (lf 136354006221000) (lf 136354006221000)) (node (lf 16712130745) (lf 8560226081394077073430) (lf 16712130745) (lf 16712130745))) (node (node (lf 99517413499043) (lf 138547525812320) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905971885) (lf 138546787287118) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510288929) (lf 7010609501709550452748) (lf 6510288929) (lf 6510288929)) (node (lf 3211543) (lf 8191210140623480274976) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1646761) (lf 3514795) (lf 8560136028093227171896) (lf 1646761)) (node (lf 103915728511117) (lf 1135002771931267118) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302231115) (lf 1022405085873045518) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 7674737325460087685134) (lf 1958091) (lf 1958091))) (node (node (lf 10403094675) (lf 11678031918) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 112162668904506) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 1022435873407041568) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056518695862450) (lf 8191048005539336503318) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12684894357) (lf 16644087928) (lf 12684894357) (lf 12684894357)) (node (lf 66524279136309) (lf 136354072559706) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126020317460381850) (lf 1044959922079203408) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056411) (lf 7010555466210603302938) (lf 2056411) (lf 2056411))) (node (node (lf 100617059377319) (lf 100067101294636) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551866551) (lf 1135033558256894030) (lf 140200551866551) (lf 140200551866551)) (node (lf 107598678076771388835266596) (lf 8191020979543525720078) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309863) (lf 6789194542823244169252) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 548871) (lf 3522861) (lf 7969786163542802956324) (lf 548871)) (node (lf 127005875364007) (lf 11543412780) (lf 127005875364007) (lf 127005875364007)) (node (lf 139650796044470) (lf 1035945568885194836) (lf 139650796044470) (lf 139650796044470)) (node (lf 134705543946405) (lf 6493929531958414721038) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1812062219) (lf 3539301) (lf 7969930289725995352120) (lf 1812062219)) (node (lf 130304812884109) (lf 9150404814656219037748) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698504387) (lf 1022418280012775438) (lf 14698504387) (lf 14698504387)) (node (lf 1663147) (lf 8560226076996030562318) (lf 1663147) (lf 1663147))) (node (node (lf 14161207443) (lf 95666572099630) (lf 14161207443) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 12483035194) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 1022418281489170468) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 6789122477532624715798) (lf 8389566565) (lf 8389566565))) (node (node (lf 103364831690900) (lf 16912539772) (lf 103364831690900) (lf 103364831690900)) (node (lf 101717107974297) (lf 917600) (lf 101717107974297) (lf 101717107974297)) (node (lf 6107603021) (lf 5534662810227242549260) (lf 6107603021) (lf 6107603021)) (node (lf 16980484285) (lf 7674701303260138422298) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1597579) (lf 3277113) (lf 8560262117887677497380) (lf 1597579)) (node (lf 7046897705) (lf 1026915279751987244) (lf 7046897705) (lf 7046897705)) (node (lf 97926681079912863791333380) (lf 1117019159478976596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 8191048001141289992206) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9887797121270329483268) (lf 3359091) (lf 7674728344649111994430) (lf 9887797121270329483268)) (node (lf 105015240155307) (lf 918833285667848244) (lf 105015240155307) (lf 105015240155307)) (node (lf 1062963875027697860) (lf 1022418280415428628) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16980484269) (lf 6789122476433113088020) (lf 16980484269) (lf 16980484269))) (node (node (lf 963853893275631750) (lf 12214902838) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916265447573) (lf 102262098362426) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 1022435873809694758) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147447) (lf 7010510428015306260502) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375563287) (lf 119855827861582) (lf 6375563287) (lf 6375563287)) (node (lf 94905178115550791936065562) (lf 139654620758136) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510338135) (lf 7010438364923710062604) (lf 6510338135) (lf 6510338135)) (node (lf 17047716088) (lf 6789149504627947126816) (lf 17047716088) (lf 17047716088)))) (node (node (node (lf 188423) (lf 3342663) (lf 8560262118987189125158) (lf 188423)) (node (lf 11745468587) (lf 11677581358) (lf 11745468587) (lf 11745468587)) (node (lf 963880284776317062) (lf 125351842578528) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108807751456828358694338600) (lf 6936723447322287325198) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1140973581) (lf 3416479) (lf 8191291226307494019142) (lf 1140973581)) (node (lf 8781505959233624260750) (lf 8486529193584326639668) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412361) (lf 1022421579084578838) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718383) (lf 8191147083631627206676) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805780631) (lf 1089614) (lf 10805780631) (lf 10805780631)) (node (lf 34638307581975) (lf 15301640270) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 972878681226281016) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 8191201127926667378710) (lf 16577650871) (lf 16577650871))) (node (node (lf 11208532131) (lf 119855827910746) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860077) (lf 8486484170782192386124) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967062742) (lf 7674584201973245181964) (lf 14967062742) (lf 14967062742)) (node (lf 3293453) (lf 7969822190140798730272) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1384583) (lf 3440987) (lf 7969885249331675054128) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 95665028448302) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512069) (lf 1022418279878557708) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 8191201123528620867598) (lf 811083) (lf 811083))) (node (node (lf 14026940557) (lf 810742494416699399) (lf 14026940557) (lf 14026940557)) (node (lf 97318457376912) (lf 138550679928886) (lf 97318457376912) (lf 97318457376912)) (node (lf 6107603027) (lf 1022407286104293408) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 8191246162823429537812) (lf 2023669) (lf 2023669))) (node (node (lf 14698373275) (lf 15301640197) (lf 14698373275) (lf 14698373275)) (node (lf 105015642742935) (lf 14362083414) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354006106264) (lf 1022431477776384068) (lf 136354006106264) (lf 136354006106264)) (node (lf 16712016089) (lf 6789122479731647971354) (lf 16712016089) (lf 16712016089))) (node (node (lf 8412490009117514285188) (lf 1135033558861054054) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576148527) (lf 119853210615886) (lf 34638576148527) (lf 34638576148527)) (node (lf 827491) (lf 8191237151226128269324) (lf 827491) (lf 827491)) (node (lf 3211553) (lf 7674737335355692335136) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286739) (lf 3244337) (lf 7674674287159932289060) (lf 286739)) (node (lf 8486322024707362447494) (lf 125355869110316) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 4765294659) (lf 1026940568519524436) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 7231799294908138962958) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13624254603) (lf 3211625) (lf 7674701321951836094524) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 112162266251316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 1022425976594284558) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389533805) (lf 6493929535256949604372) (lf 8389533805) (lf 8389533805))) (node (node (lf 1220629) (lf 12080021509) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 136351925076026) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 1022425978070679588) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564533) (lf 7305631311597431685142) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214813719) (lf 17046757502) (lf 2214813719) (lf 2214813719)) (node (lf 136901614280873) (lf 126459138850916) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389402709) (lf 6493893502061884063756) (lf 8389402709) (lf 8389402709)) (node (lf 14093884496544902529086) (lf 8560226083593100328986) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 7969786164642314584102) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 94564443127852) (lf 15637749927) (lf 15637749927)) (node (lf 8412634141899923931268) (lf 1144031961552781398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243941) (lf 6493974567954688507918) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11611021453) (lf 3539315) (lf 8191291221909447508030) (lf 11611021453)) (node (lf 105015240155279) (lf 1035926877187457076) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062962225558880396) (lf 1022425976996937748) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211047) (lf 7674566191972782178324) (lf 7584211047) (lf 7584211047))) (node (node (lf 1253401) (lf 1135007170581987382) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 119860458373196) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068439) (lf 1022424879364341808) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 6936768487716607623190) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228046863) (lf 136348502523982) (lf 4228046863) (lf 4228046863)) (node (lf 105016045559963) (lf 1117004865827618892) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938767) (lf 6051252709085342334988) (lf 52232909938767) (lf 52232909938767)) (node (lf 3416479) (lf 8560036935707285307424) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1237127) (lf 3211601) (lf 8191183127821809025072) (lf 1237127)) (node (lf 11745452195) (lf 11677728814) (lf 11745452195) (lf 11745452195)) (node (lf 1035945575395639430) (lf 9150621013826612281444) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117020816129425576) (lf 6789194530728616263694) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 2214731789) (lf 3359103) (lf 8560289158177139441734) (lf 2214731789)) (node (lf 62125695672361) (lf 9371981916323250487348) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192721) (lf 972859989528608790) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510992464) (lf 8560117993903508357140) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12416393365) (lf 688135) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730988573316399126) (lf 16912449614) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769417) (lf 1022421581634715708) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543863466164280) (lf 8191210135125922136086) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013854883) (lf 125351037239303) (lf 12013854883) (lf 12013854883)) (node (lf 103916399665325) (lf 1135019264605683788) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510338137) (lf 6936768482219049484300) (lf 6510338137) (lf 6510338137)) (node (lf 3178773) (lf 7674692299359418548256) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384581) (lf 3244381) (lf 8560226095687728234544) (lf 1384581)) (node (lf 97318390292621) (lf 1035923578652622894) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399365) (lf 1022425976460066828) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 7969849201842958352398) (lf 1958125) (lf 1958125))) (node (node (lf 7674638256168252850316) (lf 11543814188) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959857203) (lf 1035927976699134006) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 1022418281220735008) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 8560289130689348747284) (lf 2023651) (lf 2023651))) (node (node (lf 10805797013) (lf 15436128358) (lf 10805797013) (lf 10805797013)) (node (lf 9076653869361651925142) (lf 136353804124246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 1022431477910601798) (lf 122610245066955) (lf 122610245066955)) (node (lf 9187586568371679461560) (lf 7969714100451206758426) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1368103) (lf 98967589650476) (lf 1368103) (lf 1368103)) (node (lf 69823216705583) (lf 125351037239374) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 8191327223218675843084) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 7969930276531855818784) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 7969840206738331500580) (lf 1335429)) (node (lf 3288670247) (lf 138550008840236) (lf 3288670247) (lf 3288670247)) (node (lf 13624729795) (lf 125351037239380) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 8191029986742780477454) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476885643) (lf 3457387) (lf 7969876248729490063420) (lf 11476885643)) (node (lf 26941189349415) (lf 119858847760436) (lf 26941189349415) (lf 26941189349415)) (node (lf 5167947789) (lf 1022439170734014478) (lf 5167947789) (lf 5167947789)) (node (lf 7315693645) (lf 7305586274501646270484) (lf 7315693645) (lf 7315693645))) (node (node (lf 12147925139) (lf 98965106835508) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025196665124454420) (lf 918836585008037946) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110882003) (lf 1044959919126413348) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712114357) (lf 8560009908611962896406) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214780943) (lf 112159246516300) (lf 2214780943) (lf 2214780943)) (node (lf 1116994424628740248) (lf 139653278580836) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1567320846489043020) (lf 8190993956846249820172) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 17114783967) (lf 6936714450018637217824) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 303109) (lf 3244349) (lf 8560118003799113007142) (lf 303109)) (node (lf 12416589993) (lf 9298140892434703007788) (lf 12416589993) (lf 12416589993)) (node (lf 1630279) (lf 1035947767908532314) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 7231844330904412749838) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3154255887) (lf 3424633) (lf 8560289153779092930622) (lf 3154255887)) (node (lf 96218744414351) (lf 1026919677798547508) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232238784527) (lf 1044959918052671508) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735143) (lf 6493992585651732906004) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972893719) (lf 102263641718842) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759956) (lf 13691125836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 999895880944042032) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 8191147084731138834454) (lf 16712130791) (lf 16712130791))) (node (node (lf 10551960982613844508686) (lf 9060483156) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 9224227824150620029098) (lf 112156629172300) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376087631) (lf 7010483400919983849484) (lf 6376087631) (lf 6376087631)) (node (lf 3211529) (lf 7231916398394055458848) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335889) (lf 3408215) (lf 7674692308155511570480) (lf 335889)) (node (lf 12550758539) (lf 138550143057966) (lf 12550758539) (lf 12550758539)) (node (lf 5973286983) (lf 1022395190134030348) (lf 5973286983) (lf 5973286983)) (node (lf 1117020815994978472) (lf 7674638246268285353998) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5436088337) (lf 3473791) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795094032) (lf 12214501430) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14027423944) (lf 1022407285701640218) (lf 14027423944) (lf 14027423944)) (node (lf 958515) (lf 7969840197942238478356) (lf 958515) (lf 958515))) (node (node (lf 14564139161) (lf 14362402902) (lf 14564139161) (lf 14564139161)) (node (lf 105015777091751) (lf 786516) (lf 105015777091751) (lf 105015777091751)) (node (lf 103972048137830297449857048) (lf 1022435875286089788) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 13872496542763149099064) (lf 7969885235038023893014) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88253503491431971867082756) (lf 7516979205) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100906021037) (lf 117653516222542) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690018337) (lf 7969786150348663422988) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293461) (lf 7305766425083811184672) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646737) (lf 3440993) (lf 7674692312553558081592) (lf 1646737)) (node (lf 103915728511141) (lf 9298140893534214635566) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638077641) (lf 1022398488803180558) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 7674728318260832927758) (lf 1941675) (lf 1941675))) (node (node (lf 3422724115) (lf 94565516541959) (lf 3422724115) (lf 3422724115)) (node (lf 12550840499) (lf 9150620988537844842550) (lf 12550840499) (lf 12550840499)) (node (lf 5973385299) (lf 1022424878290599968) (lf 5973385299) (lf 5973385299)) (node (lf 1859795) (lf 7231817313704694988822) (lf 1859795) (lf 1859795))) (node (node (lf 12684845205) (lf 917511) (lf 12684845205) (lf 12684845205)) (node (lf 1515577) (lf 125358956118106) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868874) (lf 1022435876628267088) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1007675) (lf 6494001596149522546714) (lf 1007675) (lf 1007675))) (node (node (lf 88859811120682653817520134) (lf 8043591158634331406380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8523341879) (lf 1117018059967332430) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076773038304280644) (lf 6936642382528994508814) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162407) (lf 8560262115688654241824) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3473719) (lf 7969849213937586257956) (lf 1335431)) (node (lf 3825541157) (lf 918828888426643500) (lf 3825541157) (lf 3825541157)) (node (lf 1613893) (lf 1035953265466703956) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 7010456380421731205134) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9887652990688889487364) (lf 3441009) (lf 7969930291925018607676) (lf 9887652990688889487364)) (node (lf 34637904994319) (lf 12080513076) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323589) (lf 1022405086275698708) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484325) (lf 6493947549655459119124) (lf 16980484325) (lf 16980484325))) (node (node (lf 5838921751) (lf 1144013269854748677) (lf 5838921751) (lf 5838921751)) (node (lf 103915996995749) (lf 1026922976333381690) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804653084887) (lf 1022421580158320678) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023543) (lf 7674584207470803320854) (lf 2023543) (lf 2023543))) (node (node (lf 6375612431) (lf 1135019265209892940) (lf 6375612431) (lf 6375612431)) (node (lf 34638710399003) (lf 139653412798566) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701915) (lf 7231790286609372577804) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114587327) (lf 7969732118148251156512) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1351813) (lf 3293509) (lf 8191210143922015158310) (lf 1351813)) (node (lf 1400875) (lf 98967723868206) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 8486529214475047567450) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 8560009904213916385294) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 79174434898054) (lf 3187075) (lf 8191291225207982391364) (lf 79174434898054)) (node (lf 8781505959783715651750) (lf 9298122882434240004148) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644899552838074382) (lf 1022408384944848918) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735087) (lf 8560027921910960783380) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825475609) (lf 1135009369605242938) (lf 3825475609) (lf 3825475609)) (node (lf 1499191) (lf 688206) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 855785090914435128) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 7010609507207108591638) (lf 17114783959) (lf 17114783959))) (node (node (lf 1297089471455625232) (lf 126452897726548) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 9224227823600260169882) (lf 1117004865827668044) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523604055) (lf 8191075021639542636556) (lf 8523604055) (lf 8523604055)) (node (lf 3326217) (lf 8560081971703559094304) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598057) (lf 3211609) (lf 8191210149419573297200) (lf 598057)) (node (lf 33538393350181) (lf 95663149400110) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047028805) (lf 1022405085738827788) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 7674674275065304383502) (lf 892971) (lf 892971))) (node (node (lf 11879456911) (lf 136348368306183) (lf 11879456911) (lf 11879456911)) (node (lf 797232803100295312) (lf 125356540198966) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027391120) (lf 1022425977399590938) (lf 14027391120) (lf 14027391120)) (node (lf 811091) (lf 7305766418486741418004) (lf 811091) (lf 811091))) (node (node (lf 12550627475) (lf 786437) (lf 12550627475) (lf 12550627475)) (node (lf 135802102669463) (lf 16643981396) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311374549144) (lf 972881979761164350) (lf 119311374549144) (lf 119311374549144)) (node (lf 136905775456473) (lf 8191327228716233981974) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 125905692565667) (lf 1035953267547095140) (lf 125905692565667) (lf 125905692565667)) (node (lf 16980091061) (lf 981902372551442510) (lf 16980091061) (lf 16980091061)) (node (lf 6510223393) (lf 7969840193544191967244) (lf 6510223393) (lf 6510223393)) (node (lf 3293463) (lf 8560145022098342395936) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7379454317793767374980) (lf 3375461) (lf 7674701319752812838968) (lf 7379454317793767374980)) (node (lf 130304812916909) (lf 1144009971320225838) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107553867) (lf 1022407284896333838) (lf 6107553867) (lf 6107553867)) (node (lf 1958059) (lf 8191246159524894654478) (lf 1958059) (lf 1958059))) (node (node (lf 12013707411) (lf 11678048302) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 12482887738) (lf 12282388643) (lf 12282388643)) (node (lf 5973385285) (lf 1022439171941974048) (lf 5973385285) (lf 5973385285)) (node (lf 2007157) (lf 8559982887014198624278) (lf 2007157) (lf 2007157))) (node (node (lf 12684894349) (lf 16643981319) (lf 12684894349) (lf 12684894349)) (node (lf 11511025036863824265240) (lf 138553095848026) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956382669815962) (lf 999917871176597592) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056379) (lf 7231916395095520575514) (lf 2056379) (lf 2056379))) (node (node (lf 127005338443943) (lf 102266124582956) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200551866543) (lf 1144040757645852750) (lf 140200551866543) (lf 140200551866543)) (node (lf 130307766132933) (lf 5682272792713718054926) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375405) (lf 6936768495413189017636) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p30992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7546845207842a34a25f2cbe500c148160308be5014d480e035806f05bd222e44588b9109548064518884a3ff0fdc56847b991621ee403051e7a3ce01828f4c06123d2075a8fec883117223228f8c2ab04151f6e45f87da9877054c8f848a9918e22a437249a5896a14344d24c2f985e27fc1e289ee985f0f1c1e48a888f771eec0304c0d981a044c615c85f0fa323043e84c0d88ba155a5f2c7c10f6d2f3e3f481be976f16145db4bc3981a164c5e14bb78b1616245db459b979e166c2ce859f17c92f3e5e78bf50b5e30ba60ecc2b0b462fb25efc5a50b522f7a60acb75179f16c45b34bcd96ea16245ab4bc1979a2f045e7858718392f062c0858317812f3661d8bcd0b1a30528fdc14b0249207645c881c915722e445586e4a3f3101c15f51f78e521adc29c85370b3210dc3ca91910c2d45d6397851122ea185a3e0c8c10f8147d61a29162a3e705548f8c0e900fd47be1e383c511c947b6075807ea3d701840ec91e98fde1eda3ddc7bb022622643ea51618aae01848b08860a3cf1ee445888508fe322c43f851e583de0dc28f1c15700fd478612183c7074920ce1d288330ad9477e2758419088d47761ba836d0206052409351cd8efa15ec2bc867d2399476e8e1857d0d1213cc278824d23b3092401751d781d6070403d84dea1d70f5487551d5860a0c0c8cb4833906620ec436434f8e660d3a8c5c64f112703a40e0485991722162336c66d0d9e462c44951d381da01fa8b9c83b10652236451888ca2df19b48b98830919f1ddc1f5916e90571ddc17883e907411e3e467882b0ee61e3c36e83a0a3a3442c46151cf8da20b2415f51cd8de21e828e5c07d05d145de2f49176a39309946e851c78e521adc3c651c581be02fa8e1c6810dee15f21a7c11f069d470621d8616a37f193c11b839aa37b14b41ba51bb88e601fa8cdc77f21c20ef48718303060a466a3f1c8bf0fc546e68b08060a1c31dfc343825504ae43828dbc7e9104b22c4412482990e620a28dac6b10f19225e44b866ca3331dfc37d8303060a46642bf48c58efe23142bc51b38efe059c2bd85790d0e231637d83be8f5f1ebc46251b1a32e1a228d3d1a710b146b635491aca35f092c1ea91ad81620a3a431c8d110c51e4e3b98792a3571af43c951058efe441243dc72d0f211ec63d8887a8ac3040c096455d8d62445229dc5410a250b962ae807b0ac10b86172807505c114d629d86f10a6946a635f87730e5a0fd43c751a7917223528d2c7730e521adc3c7461b8bd2186a8d1c22f0452182a8d0c5ed0be2082a3d9c7b3112619b28cfc66d11862344449486b8f6221aa8c3c77f230d46764638864a33712248ccc487005d465e2428481005d465604c841b021600ba8c9c3d70d4e0a2a8c8d17911a9463e2f785f1005d16ee39585bb0f194636872889aa317234444d51898d5244e28c3c3d90f11461635891838ee61e3a8c0c6a10d1145fe2f587190d3e182a8bec5eb0d4644e28bdd16b119d202640491799172222a1cbc3970cd945de21d861aa2eb2234451885aa2e7228c44b517181620a428b7c2f1074145b627285108f1b1dcc3c6516b91a2230a405c8a3101545a606180c1004601cc093516784121b14106516581f6046a8b1c38300c2209c8b0c8990f75457e18086fd020e0dba8aec4110891456e01f8229038e07a219ec35907250cce19986ed067945662758578a2af040407f86fca2ab0bdc1db5153824a1d1c093515185ea0dba86ec74521b9452e37986fb0a65147e28b851f0df93fa68a58fe908aa3fba8a7d14f1f62089c7df514f844608947e5514d821615c427a514b88ae11847f35149807a053c03f46238bda188c3445147838e079a89fc053227d45161e390eea28717ac2f7842ea2833f5c22c8fdea27744ec7f2845b1fe544fe20b8446856b0ad41da913d839a096289dc46308be3f8289cc77f04961a2289bc3570556100a89ac22504423e4a899c051045a01fa898c22306fd3aa60ba81791d5144be2b98688a25b091c35484830d1144ae23484dea253014c236807ea24f09f417451258bda1dec39e86fca2470e641c98717067544860b781730675447e0bd817f067544763b4839900f6195288dc4770ed219523f7c8c10fdd445e1149116a233054c0e0511780a2071c106482d85560144115820e83730ea40dc882d118e1f920dbc3ed017206da88ac7730e5a0fdc3ca511388ee01fa888c8ab117220ba887c0730abd443627285410a21442e468882a89bb1dcc178872d075243e43c744d789ae01dc26e50dfa1be15fa884c77307de1afc122879321f20e92878c5e70e1e1a64878510785ee0cea304c5eb0c1144161dc83bb0dda19dc3c451038e8e1bf2880c77d090615f287fc15b075121d68728874a1fb10a401750fb8e161a6c1e48782a1eb120c25750ef8ee643d43d988c321de20b43d788d30f221e4c36a86590f0543be1d186d721dd43e646990f7918e20b287ac7731056233c1d186dd0f2143ce17783a0a1e307542fe50ef874a197c3c150ed88e61952875c24b0775225633688d3072f231c44a4395872e01e41ca50e98822119c38a8430a1cf1dd40ad83a4a1cb234446750e38afa1bec1de50e18afa437e27884f3005d43762f686c5040e18aa86dc417089d43663a087a0a1af168c23e843b0975193e039807905d11936326807d0c9d) (ReplayFast.packedGroup 6 0x159c03b81c0a53701cc270529985ee0cda92ac3d524a94a5e7af81971d114a561428688a527051c09252918d461842947c6a10861466e0b3919aa51b120c93b528b84860bbc1d352898d4e4a1e1f08788a50b0ebc203528384960eda8f3c2f70df9134e8f384d2a50302c4257527f8126030a93ec24b22a949ee2418576a4db1cdc9365279882a10b293bc6a9016212b28d3d1a70a2549d631684370c4949b632486250c5219bc36291a324da0822939d17b0f0549c63628624a4df072c0f2526d838e182a935c411088d49a63c191d10745499e42e88a6a4cb1b0c39e846b08f21892931c6c30e7a18ac312822f0cad49861178208a4bf109441c8060a4bb30ec3a6885590aa22ca215c6a108561822921c69f2485496e04880bca4b3055c2b352578476194292ac24b0779494e1e883bca4a308dc1c9524f8f7a1ff40f950b585860b14127820c9fef09441db4f619fee3d840cc90b4a49b0244061524b8f7a204c16b52498c62470634b91c0a48f1c5c19b524582421f6c3da52438e321822920c091238948be04880be917f130c45f522581c20302902c2390ca147de0818124a3e31c0c2a5874ca3c31ef440982d8a3bb14d429984ef0249476e2758576a383108c2fb5175848a0ea28b8c2390ca9212e42588590a2145a606f80c0a29b090444b5127827e458a88ec5430e9943fe3b991f6a1e700cc90250e38efa476a419c777106506e63bb81b8a1bf17ac91250d78bd245d2786cf0d23b93aa63be90de98771cbc8e048d1846e4472463c77f21c523063bb90fe89bb0fac26e48bf8d72435a45cc5e9245d22de3bb90f2916301448f848af846e30ea456c77723c10cf60a4833c9147013c8b448a18d5245c243dc77310f522660b88ea89113145c8a6488181ca449a1d2c777074917de2f385f6822300d408846178bd2185a0ecc03703b1076e01b81da83af00dc0eb44278072109a212c0390849028e01980a2814b00cc052409f8066027a050c0330141029e01980a68243011c09040bb808a02ea0fac04903e907de02481f683e701240f94115806a04520fcc04903f1044e01a8112887f012c21f44418096110221ec04b08791e463b987908c3317a430c4801918e200243ec8c711011efe46887be90ab2344444483b91a2215240cc8d110311fce44c87f28f8b22643e24811913220423fdc8b10ff51f4e45887d2900f20ec403485d90fa217244bc8a3112d224645188a0910722e445b481591722052420c8b9110520e641c884090a720e442948479072211a439c8731121204e43988128ffb21cc3fe47f590e61fd241ec8c1107920d646088348fef22fc3fb46e5915e1b92453c8ad0dc91efe45386e480c31efc03047bd8f7a01823dbc7b700c11ed63da8060a47f236c3ca48658b720fc40ad83a30dc61dcc1d2866b0dba19943ca88d3118e21942b651ab8ee646aa1d0c77707410ea63bb83a887471ddc1d143a78eee0e9a3cac7730f2915b63ba856c8bf3179c2fc45fb8bce17ea2fec5e70bf948b6029922ca457013491551fb809e47ea8e2c04d238946be35491aea3bf014c8ef50eb8efe43aa8a9c04f22a5459e0289166a34717ac8d15165807a45928aec05322b9464e12591928ac3013c2b045bb8d7a16ea8acc77d22b145563bf9154a28f08a48a342b5812e0ad288dc23b22350826028820884170144105420d80a20832108c0510421112e029844a889f014c227444980a61122223c053088d1136029844ca1b7014c86d47a18ef61e8286cc77b21b1083e028820e83cf00fc0f3457b8efa15ea2bcc77d0af10efe3bf83be8aff1df42bf45778efa15da2bec77d0af907462f881d0883b17bc20e40c3809a030a315c5ed0c55049e02781268253013c094412d809e04b2095c04f0255030602680c0817b013405e40bf809a02fa059c03b0165046e01e811a824b013c092460b8bd6182a307c5eb0c1d18a62f686288c4f17b431346258bda18920f2c03f03c907b601f81ec83d300fc0f441eb807e07aa217c041085d10b6020842c886701042194431808210c221ac04108690ede3bf83b687731dfc1dc43bb8efe0eea1dec77f077943ee3b890fa8c1b17ac30646118bd618423c4c7790f113dae01f8f6aa3871df48e151a180a246828a1c041228543a602090e8a47b0254344523b80c204443e887b6a4732e8c52b82cb142d48de22585ef08321bf291ac68304ae095437e84ed89da13bc01752338d0648ca606c13d00723032919c6810136463a918c18d030e022c059522f8d6e1862916c417089148ae04a80bea453013402882c0a44f1a640ea8266a44b17c434181e90519488e23e84c30979488612583d502e20a3a7d0cfa11d660c3c7e44ead9d5e37cc25a8eac9ed7019c00f81e89dbf37e477084b51dbd3b9e7758dfd096a3b9a786c04f00a20dd271bce371e1a068c7b5521d8bd21aec398921ca43f091490dc3ef243548760f88618a4371afc3c7c7710f1d486609d9162a42f1c1c34a87838ee21e0a402c8a3100945ae1e89107807a00fc38b9106a1e70914879426d84da1a223c7c78322d61e3a426c8a3109948562578940981b140c6065213860e1bf2905c717241548463bb824507ce0e82442c313102f221445188169007220c45c8802a41f202c418520d9c620c3c6f95111a2221b92905c03d007e0bd41c48338a413)) (q (ReplayFast.packedGroup 6 0x3f7c11c912883ff187c020805d1f6a12647ed87df08a24504029841100fe08c40ff849f14fe10c20ffc451268901763ef84991fb611442b3805d1b6e07fc24c87671fb514663fb81f48663036c61b41ff88a23f7c8a0846308be3f647ea84a12689017624c8fdb0fbe11446798cf5013a3ea47cc803f00ba187c7ef914108c6117c0298fd91faa10442188607088e148c28c86fd03960cc471a81ff005e02440c2460182121bf20ffc023003a038405e807f24d6457436281ff0a46189a2b1c0f302250cc624c8fdb05b31474292933d1fb9017e0e581e880bb01747d48f99013a12647ed87df08a233cc67a805f1faa117c2298fdf1fae0b64198811b065e0622198c2350052455c198860103d10b663af85230ac5017e7d48f9909323f6c3ef845119e633d402f8fcd065e046c01584310c06181c8a091570a4649aa02fc05d013a0f040c4405d9f523e643ef805d00b2017c22880fd023605dc18483291f9a3f0c131934f1faa20d4411880d070a0b643a486451fbe08d43018656906b0c2402c84510f8220d405383cd0916164c21a81e3140d4d3e3ef80fd02ee3f347d48f9902360ca47e18263061212647ed805d00b2017c228934f0f8620941c287490acd4d3e24b80a68f8f017402c805f03ae1fd43eb87c7269b0444004809e8c3b017402c800b001e18727d4c1d309323f6c3ef84510c3e3f7c8a0845f1faa1044218842d0d4229fe30587150acd0d7e283855e86ab0d7c1aa86fc86cb0d9437e46218fea1f1a30fc4991fb61f7c22887670acd187604f92fb022512662308fd90c3e038471a934f08c23f6430f80e71b6e038471a80ed1f6a01d422e8fd508ae3f5c20884651fbe11446798cf50916126424f84490c26187431086891f5229fc9a681c51f324d4e301843094ff096c1308f990c0607240f3461f8c3e3c2c22e8fd508ae3f5c208805308c23f642328fdf0fbe11446798cf5237608bc11a823b04723ea47cc8fc31f6a07141a284db0916128424c849f1b6e098453f8e35089218749a8d3510d1129fe02c805f0536020c53f81f2a69f11947ef845d1faa115c7eb841108a210bc3018f990be611847ec805f0892136c309862101ce03b47d48db71f6a071414d934e8c3f115c7eb845d1faa114430f915ca69f09840fa934f03b14d3602c805f0536020c0fa8a7f81461f043fc461f88ae3f5c228845d1faa10449a38fdd0b9e115c7eb84651fbe187c30e845108c23f6422e8fd508224d1c3d086211f523f7426f80e101da38d41628fb5053629842e08a7ea68f14b422353438fa2044a3efd3431fb611747ea84571fae10442308fd908ca3f7c02e805900be11442168431091612842f98603088e11246db8f990a0e184c3108fa9038a4d1c7558145029e3c2c7e1834503ee1fe43fe87c10fbe048400480a0a68f4d0c7ed84571fae11947ef845108ba3f5420884490c423ea40e284611fb2126467a8cf3093e18743448073021e14049a6830f1f86052478580f3268e38d49a8c093017d4d3602e805f03b64d3408a534f8fee1fb29a6c7f50fad4d1e755805d00b2122c2508db70106044c97d80a0a6874d0c22893471fb24d2e03984dea6930a5405e534788a2115422d8fd724d63f529a2c41108594d0e9a18fd50a0e052c78581511d5603cc0ab8fc300ba017c22893451fb211542318fd71fbe10448ae84310c4217cc3018fa91f320d140e2830f0242076c3fa87dea68b01cc22884dea68701cc228934188b6137c7ec533f810602ea99ec1b11e154cee04480db017d4ce637c86ef06e11b8636c86e1266f460c99ad0f907414cce11881e8a66308cc0f3532f8e760db2996c0e9223146ee02091baa65730bc5519329942e0f0c5884c37811202ca45ecb9d117a30642c28c10917b163c2c48c368a6f13ac29b485d90ba22f2993d111116d4c963df88b2a3fb47f42fb5323819603247dc532181ae03347174ebb806a00e401b8ebaa63f085c0fc531d88c235f298dc14f06754c666b88d270c2a360a98bc50102254c5634d87090f054c4e03d8398a62307140eb530f84f2079a986c431094d4a861ab82ab25414c2e12583baa6131bb41de52f785fa4bda983c14702554c1606e80c0a607068c71a530185da4ae297fc2fd06dd4bf617e83fd07714b3e34b92cea5f71f143ea52f980e60b9a97bc3fb04a20efa562cac5188e075451c52f58e421e4291ad235076d4bce1038374a5e3040c09352478712491a590c24b07aa0eda58ccb2109862c62977c67f077d4bb61f88b0ca5d70bf437e52e988f2195a973c1d50e1e17e243dc3f710f54b861fc92e0a5cb1b743ca52e3878a22da970c6bf0f25491e17a9246a5bf1c8c45552dd85fe082a96dc3ed048a230296cc2f507120cd296bc24705854b5606780a6a5a7075418952d18d8e0ffc3d052cf884617f2966c2f7246a4552965c3b10df94b26407882507094b1e3a186fca58b1a84961c71d0c1149b638a926ca583022401752bf823e150c28952bd828a049295dc1e30c154ae62f4873111554536360914ca56f090c1e3882aa56b02e436082a2a567063c0c98f4ca56320dc3e98110a55f04b42b0810507714ab603e80790acd488e05c86c124454aae9338512a553047c399853b89ca14ea953c687051d4a9623f80b90d8212f2951c14b02554a86116820ea53f18b4305529d82aa) (ReplayFast.packedGroup 6 0xace1598bc11786163c2c88bb485672edc5e042a985520acc344462181ea14143ec40a5814a1884988547581ea0c3c088547384c2028aa38c14b0a42049aa37c04908b218543de946d8ffa07daa35c02d005210c403d811a985701dc03a8431005a07a22a8c11318561542a34c529020e049aa33c10323f5443e03b910ea8cb08540e281daa8c708ec119860aa4d7119c935511381da444a651cca30c2a32baa30c50d19a5517e2fa8c16a8bb2e0c3178b84a8b702448c754518d065142a2cc38927b547d602780512671331e6b18c6b1a82347c66382270066033c09f91f4a8af013403182c705cd51568ff8b1307d22ba28ffc3f123fd341e58383eb15b9329ea178d071a7a0c4465354538192324aa28c291286e0a3aa27c6cd19f5513664f813d19f94a1e35386e9250d307e31b8c1ea8970c3409d8110a89318dc5c7542d821a463aa14d4291ada116c6be5207a85a481c68b544786224c42a22c141027232caa21c35d0419510606d9418a87f00fc01d8290a87b46e43a58827070950ee0679439810a027aa1bc5eb0be24ccaa1ac0d90196324aa19c311156d50c61a28a82a85f50bc654830b194150be186830f1a114c6e1ca931b073150b6110821b1a0550ae01c80371a1950a6231845f1acd47a60e291e8a84f124c8795425819e035c638534d8fa24d32604cc071811508e01a80391959508606f941f855e0b9aa0ec32927b5506e02480451901506604480bca7db1b349f64d199a3234ec10b8d289a33089410d8d18a7df11ac9f75417995e143464d4c0d81ea3032a0ac89710620e9a1cdc07500e60e6a613c07b00fa0e6a611ccab0a06356a5ddcc230c5e309a5dccbbf177618c45dc54138c5e2e6a565c6311595504606391b8a81f2a4c54d8423151d503622a87b6a7b717ac2f893daa817502c622863d1891502e3188637188d50262fa8cf6a80f012c0238ccaa80b03548f04c078bd617b460386311809500e37786f70bda17bc2248538a803141455b53ff8bbe35f29fec6ef0df217b42f8820d041610041b753fb8f3e1eaa9f4d3f927d233f29fcc5df0bba35da9fbc5eb0be208d40f453f599ee140c67e53f38bd617bc21853f180d601d407380ed21bd4fbe2f685ef0a3a112a9f6c29b0c7d4fae1a28cbaa7d3176c67d53d7807a4f5a9f3cd17196e0c3c6a649db88de10c24eccd070bea350a4e9c5eb0bda27544e8862f13b5273e2f585ed139e274c31789d8a7cb083415f53e3a2b60afa9f0c0e709b14f7e1058370a7bb1fdc3da4be18b7e17045f053db846607a29ecccef19ce0c3c64f53d781fa022c8c753d58bd617b403d80790ca14f4e23b93d181da137a9e7c3e1279b1c643c453cb82ca05840174a378e3a28da9e4c7bd105244c29e3c66f0cee0b0a9e2c1cf060d4f0e8ad93b727831a8c30453bf81f604929dec411086114c69ab81248a5714ac29886fca7774d5c09653b9845a08321b2d15306ca04928b2c14522c94ede0e381e4a05b0a8481653b5860609541db53b38c56498431253b18c2208d43044a5b8996132452d53af8d4210a430853ad8d520a429b2c70126c937866f0901904c2416a9d5c0e501da12aa9d4c75d0eca1bf29d3c4830af5466637d91989d531a1c12a82571d514e961fe90d8a7471cb48c153a1846607b29cfc73b06dd30ee2f48c3aa73b06bc719539b828e049a9ccc6fb0ae243841df4639844218e29cbc5c30f414e569bf86cea72711a4226525d8d6617a431b925ca72301cc09251998afe12248cc538f89d614ca5e7c7b9179d4bae39d92eaa71b11f425d538b8c7a1d32975c77f25d54e268b988db23054e1e9b185f8a70b0344169809f0f8220329c1d3630e994e068c1866507414dfe441889ea6fb1d0c312537b85fa0eda9bcc8410bf14dde17687bea6eb19243b753738ef61d049b8c2f50df94dbe358869109961b3a9b6c24307414dae31682c90da14da60e3820890fb21f444e53678c7a17e49b1874ea6cb18f42fb536390fa22d29b0c15526bf03ac0e0535d85f6045c19b535b8de21dba966c73b071245428c6c70b078a1e0a3c6d18d0f194aee0a8855e947713ac8804a378d464aea517c77f259928b65178a37145a16145184a378b02163c51b4a2f945e28d42c48a3aa6b30a840f95357820e041437e5355849e080c36282bea69f4a043da44b1896219d4254534585f20bfc1c9534182220dfc99ec8290fad1f66229840f02261f6421252f98c2a07d2940c7f7269207ca8f5c0cf0066011c07987baa28319dc34384ac9faf0ca408d47e1908e1f827d4c10f061e140c19c8ab690271b0c3d0463f8f7a204c16a4639809200dc0e2863903ea1fdc3f687b50c7e076228cc5190fd933d607684e0986f039c26f4a7f86d6138241cc07925f120d6337867d09591f6641c87d88fbf19f433792808c7300dc31c862f23d51d7e03e807509bd187e22c87b88c0f03b426f860380fa0b9a2ffc2f5265d148e3a286c5040e189a251c6750d0e0a2a24cc6a706e71c6c3c4436b8936128c34442d986e61bcc1b541ff827a03cc286812080bb114402e8fb503fe03b47ec845508b63f5c7ea8411085a114424c8fdb00ba3ed40ff80ed1fb2116c7ea84631fbe11547eb8411093e039406f8e35095a0b6489f449f8bfe10c20ffc45103fe4d047ea41ff80ba3ed43ef804103fe3f6422a84631fae))) (q (q (ReplayFast.packedGroup 6 0x189a87ec6a10c1243f43054d3783c20742675c3fb298d0a8e40586930d6a090444b82a319d6067c69b554d9e1a54cc216526d8e2a192493684118c16183c23384110d4210b2aa5cec50a024172aa4c7250a861d42aa3c151023555160298445005d550e33e857eaa53451c15f82c7046254a2aa0c4c1096154fe11c82e8a5e71d149795507aa0e15daa9ec0ed05d113d620d84f4918b2314343857aaa770afc8e282c6aa73452c8fd853caa6f19543055535978243b29d8d3b10caa1822a99cf0d00fa11cca9951a3a346082aa99c1e50c1554c66a3952d116954be01384f4aa5b1dd427388a8aa57468c876c60b21da1842a94c0df05d1549e38194bca1fb078487e4f0d8c224ec40f2461b911a186a0b5c2fd25ee13ac0b584f11e1a08040175525847611b432b55239016207aa90c2072a020dd41b6802b2a3f0524093551d840e1d14291836d0c5a0ddc3a7536b8d8a0afc9b58626aa3718b43685519a49a030c04983bcaa2f093c10081d0aa2b148c86e846d23be44fc2be55138d2a1c1c2fc5511aa1a4f2c2bc857b09e6543e244802eaa1b13c42438576aa17120c05886a9095d54260ee81d0aa0f1bdc344550585ee4952a81d5030df615daa81c57b0aee1bac278833503ba4f2aa0ac78323a220aa8e7c777282920ce12092268db71b1429182070c5a473a331c5b902b61e4c3c886650cc61b6c4195501a1ba526c29154ffa1f645ec97054fd8e1e18f4a5153338d524eb4999828e919b0f2412082cb21f6489c40388cca4e749cc8c152e3a31a474497154e585de0f0c9b64c1f8c7a307aa51c37d0e4e1d3a53fc0e714fd48d63bf9234a1ff17a487f48958ee622529bdc68526f5476634791d88aa704f42a940a5842a0292a37c21b28dd0c760a7831ca8af019ca2b534182764d0292ec72f24b94afe39992bea46f014c91b53898e5a4e220f1c3db03c551fe10d94a2a3d7033ca3f46e1826647aa330c6610dc1437e33890dea7671b0c9d953a38d624e8a212c03f0849537609d94e4a3db013c8f654d387c2534aa3ac13b28e951ce0689472814703340515447842a511a97cc21b25f1488e2d59222a79f1a849e7427981ca09e21b9c3df06e54ede11993b6a9030514a405311842a4c429f8c67127e14d963469364a8a31a7c9e753698ce251427ebc14f1fad17fe1c485fe98771ae461d534788d24d1a99fc0c7267d4c3e118930ea6470334991532181b24c8245cc729117122c611588b0911310544444881846e2202114c22926d14ef623393bc90271cf4409515d88ce45728a3c03f228d4e261f59389119d4ece39e93b2912b17a444a91a4a6f7180404c816ca66f065c0cd8e60a54b0ff49bd42fb85f653728ead19723aa057c1de51d9a4e64e8a2a8c13d0aa1438e05885eb0906438c257868902c2059421491d88cbf16dc95241e38e3a078c45093af049a092401782fb022e0cea32cc6590cbe4cdaa7dc7450c5553e623c8566a9ef05bc0ba80eea37b437410391bca3c708dc8f14279846209e417454f58462079240dc8a910360d22a57c42d295e10c2a79c6a50f1118a63a18628a9e3011c09b87b8a587079496181e6a9df086c2fa94ed838a0762a75c7150c1502ee00680ba8577094c15d923ca9d30384917531781ea04f498b4425a28e2f0438e842a800f001c21254e781be496a30ec61d0f8d5396187811490e31f144384811a4c619323f5c8110fd5538e39c853ca22708e488954e18132025c34454df833e382aa6ec2f9005d536e07084d8a3db051c8f651e78efe479a89cd255227253660b1815f231d0b162348448857b0b1433f82bc85471ad415154d78bd21abc3d954d58c92148a9e6c69f2799534e59086a729a31bb43c454cf91b61e4aa66c57b0afa13ac2e654cb83be0742947d28f095912a625484ad0d424ef2a64d18f21d2104437e8303005d531e17e8ff690eb46d443a85e2a98b037491754c3a8d24bc42be54c189d6170c2bb54bf8dda0dbaa5ec72f0a864972865ce8921a212d486550d7887618bc86b54bb88e2129a2b1c1310ac5454e8a994690df952e62968126a96f05241ac81248aab46e44308554a96b035c5e74c058bea301255ec74b061e2af2300c10b0c0152c604194b09b9f031c6e754a38542528aa59c07900ea0702a58c0c7014152be350860aa95b07140f954ab8072116c8dc54a988d601faa53c48b014152963cf85caa94718540fc54a18ec61d6c9ab534388d6055428e855e90bf008c05f42938fae20a41c24289851219dc14947e182421f8422045538aa64d0c42f549f88e610c2a4ec1e5278207a2a4dc46d088d526622085070255525e208846708595256238855e8927034c24980a0a92712540505491810a0282a47c23b00fd522ea458e50a91b0554a45c0dd0381522607181c0a90f08b41c95485a6ae049a1b4c36306d21bf2a41c46b088d520607d812686b70d6c1a886fca8ff1f0441e8497084a0034050461f8096187a00ac015003a01fa195c1cb060d006e009801b00fd0c6e195831b0df94d363e0934ca67b4cf408a547d892e0282a3dc07300ee159aa3cd35728e151de23a80eb09b14ede18d81e8865b08ec329431d82360c7419686fc811b02340478688a6a714845db4bc388e64d4a5e0c229276d1eee01a87ba8147020c24980a2976f052c9784bb588ea138224cc3dd0931) (ReplayFast.packedGroup 6 0xa8e1518c838e9221ae3c587aa90bb0e9c1d4d10b10fd0a8e5c696290e061d2442e83e5080258dc5278777048a21ac1728b6709ca1c946418b75170e45bc54c82ef1d1205641d48831105e22ac2f3866717064f34a28879f02e6283417082cb05453a265278543168a1e7c744857b0912030a8b7c6b52b3e12641ef8b31141a4f3416595591705320e39284e50e0616cc64182ef1532567c648c5871661320e0ad877725b6562441795930ad921ae42e8401149e58dc122877707ca58a44358b750b8613acb0594c124f6456454c847b168a2e1c59884d702b2493417786c10172131434883a9192245ba435c86b16892176b148b8710ba293c8de8b0705fa2c841ec8a0d05c24bf488282cb0d2605645ba8775149e2d14a8c80b908fe557c6419622a37b293c3a483ed237a0b945b38543168a02e4737924d114603047c48f4d01ba063c7ed51bd968a21ac5ba88a7a72e19f4a60486bab66161c4368b3122e6567c96d82ef15312176b14957b0b3233ac583886b16ce13942a18725297a4374291843710b921ae3bb86c72af61d045c38703272e2d145ba847f2b66139c359859912ca2584434884d10d61c8c5c2820721ba46f421b8445097e569405a8253058d21ae434889110d6219c4b0951d05d60bfc18088a725be196c5c290dd2bfa1b6aa8ec867110621a4446951d170a56dcac7874eac77067c73156398d8211f43d9563787fa2c1aadfc47f2b7d58d633f828eac6708041b6563188521072a87d50d2a1e15dab17c165091215fab16c2012a7558ae3a487a6a43719fc8d6511d878e090c34d921a988b18f462245118e4a150c27288591106144493a911c90bb18b442e8510ac531d243d6562787da02e47375315878e4c5242ec85d223952f63818b8716ce2e14a5e8b44aa6f0794a999536ac4b0fb49715623a29a21a2b10c24307da0b2c95a561f971658762c48b74ac37059c92a56198b8655eaad2c2ff2b49585e99d82c0ac2b1cfc37e560bac161a04a605613a3a222b2b08c31f0df944160b391050f3e5572b07c4eb0b8615fab06c6870af9582e3be84eb0e8e581ab04c03f007a0ceab03c71b26e1581612c8688ac071e2433a94c0ac031b1c9cbc73f272d4e067da8f31032e394a330c7730cc11b960b393a68cc3198437288ab22e623549c046618cd219825f3d6010b8216e45f35601987a16dc5fa55ff82f212b216fc22b05bd57f61299544abf7120ca60460380ee180a896c77b0d8e44b2afcc5770de21e82afbc16721c13a2605c85bd1d1156c62419101238613c427995b10d1157d617b83d12bc157ce12391acabe30f6c17b824b227222840ee91d4abdf074c38c929eabdb177c8354ceb87b233aaaf5d583095d57a60aa81c0a54b0f6412592a4abcf074c14455e583a6578e12388a0a6ef4ddc45955e187fe3fda9bbc72726ed0e1e17a8119070e0cdaaefc6c30c49577639293252239576e2388434a4b3010401f86108a671cfc2994c27984e4962aecc4f32201575e0e3828cabab120c256414f829e046aae9c16707a20622ae8c12309de043296fc5e925bd573e3e98850ab9b1a0437e55cb85f61bf2ae4c4e52b21571e36690b6a6d7080c9b5535b8e761c5c1c4876e884f17d421352538dd64d6a6b0c2f724a5308e6118d60ab8b1cdc31255c38dda1bcc3b755c18d4253aaadfc6c1112d56f602880530c5556ee343828c8e3b1c748f355b982ce5412adbc6af0c6e1c8c30c434d87a2466a1a5c73f271d0bce1a5834d05e601249ee81f4ab6b059caae431585da0c529d2c6a10c111d3e31b87230e9d4bbe17e83fd25de4e92ad9c15b2abd56462f49590aa2f0bfca8b5213805600b490955b184a6093c01755af8912121c17d802f03ba0cd296cc71725b156b63ae831c862b1c0c40a8883062a14043a855aba64a5522ad4c4eb0df9569e01684291e195696180802ea23b1c0c88e55498e065522ad1c43109615686103836caa4b148ca9290dcab3f1a941b9511d8e4a44729b3c07b00f2195a36ec69303aa18f49b385f90dba2212acec68d0c7a1b3aacdc4c50d9d5666359863d0d1a108c2629597a6ca21f643e86ceab2b0cc40c255938cce22aaac8c72f1155563e0f7837706d9542617c9508ab1b1b0c39e8626ab1703f408d55898eee219c43688ab22e619a41d45587823a0dc2842c47108593b268428ec8ab0b3fe471f81b11e2d54261249508ab0719d43438290ab03074c9b3557fa6760622254c4b108ce12a2a97d52f02d955f601f803b051155ee363840121b155e63618626aaef067c7294bd38d221a345e95575805605b2ab9c60102d955662119558aae30394059556f9f7a3d940d38f04aadb1a7444b556b846e0b7aab4c17506520a22ab3cf13036238eaab2ce331e1206c47e954df820652da842c5010a0a421299bd33729be3d1a99bc19b032e399a79ecf3d266d3b2676484ff1d994cde7e48f07036238c279ed3371e7a067c70455638a063eda7b3cf671f92069c7834eb39d1a3acc0d88df2aac336fc6c481b11b4149f61e7927caabf139c2db847f0ad946660cf8e069d533aa48cc83bcaabb15e42bd86fb0d0e0ef287ec71d21f912962828ee2893b12742528688a6cf1a349b3555ba09a140476055598d1a18f49b2887d0da1555e3df887eaaab08dc1cc555388e210c2aa8c6b50da1553e32494c78e6e)) (q (ReplayFast.packedGroup 6 0x1cd43d044bf909a12fa8f4c21523d1577609581250e724d5aaecc457237156de2388041009a037c8f155b381ca0ba2ad5c027004a5532433c1f1173d1e065b1886716261e045d4898b131e56645c095a78b022e32accd5f7118d1e063c0962aaa932f94a1d54c981e61eea9dbd17f1782189a9cac3df27994d961e28aa48cc70fc43314519842a14629a7c7792c0d109e22f8426a5cf5864a8052cf8d42569a94dc77d258d1c762f5871ca4cf1c3496751c18e1a47025e9c68f17a5420634c92e69f53072c9db48c787b2059c1de86ed272a231a6a3c049269d25561bb8fa8910b014ca64486d8d324b9c0ea888490cf320c18a8b628e9f04e43dd4669902a220c18995ef0ea5196e33e857689f31cf4aef434990ce21b445591730cd20e9a18ac3152b320d2438187270e920bc43bb833f072a13e427285430e9e0b942c69365151d13e6596858d05450c5618a83490e920cfc3a782e50a96160432d938909f2152c3bb926689f30c543a4834905ca1d3c2a585810cb6566419f83950e4e0bc43bb839d12aa255c54a837d07d22db46a4908109f21e7c3ce8b692536544232dc7492b320cfc1ca83490e061c9c1788777152e2d941be84e51a8d0c56acc83490e06320c39382f10eee2dcc55284e506fa552445a87af1152179c32d8b97231a0c545d4559d8c5a452aaccc74f0b1e16342a5872705e21ddcacc8b3b07be4f3459984f9166d56663a7858f0b02152c3a4834905ca3a243bb833f2b3e2dc45bf938924cf169c08f92671ebf1e7c7af529b8ef6120c3508689049e100a208c07b253508a61148410ab2f152c151558f8b1e2cea1a4ce8906921d243d685c32982120c3a4833f23e21d3c26b83950b1a2cdc5478b2906fa16ac2649088ab0348b4a6055458d3e49629b1c06f007e00f40368399066547c638d83df2c05438eabe877d21c50c5618a93cc918318c4460936323e10c561f48314a72b19d43c4537f9122452a95fc63d27164dfc8a552118d5e18dc9ca431587820c528a5c6b309921b3a42ac6af0d9d0d26aa2834890333f6c0cb8e6e89f31c0c27c93248693563cacb873f0e061c9c3a482f116f62dfc3a7854b0b1a2cbcacf8a9706fa1d4445a88b321ee20648a58a4d07ce215490894e506922de41e08a0b03de1b0c313862b279a02c42368657277a1d7c258514bab3e2a5c1be872707d2539450583e128a2578cac08b7690ab1c9c31b92bf10aa47c2298c77b0e7e1bf429e914b029614c2acbc58105454e569ca91f0a4230bc4908558f8e9e320cac4c58117014c962f3932527150c5664183e107be2a9418a8a18aaf309141d0556d8d661324ace55599662152c59555458b1e0a8aa98c4c90da554b626586910da5547635886cea71b130c9c65519908e10fa34bc5e70d2e1ddc35f8245112d53463bb82430d26225a9c5c70127152eae26484cb1755198e43290f90cc552f631b8c3a8a33071428c81daa4e7167c5a146658d7a2a4232cc2f107d619643c1866524e5528e12382c084f71d0c362862684d709ac13d8688a6ef03f4aa34ea981561214256481b8d42465c0178429094d0a8e1518add0e9f528c3a783d92c511d3e40d8b310e9e161c5ba481b90362e1c3a78b7509ce1dd438193769037587c3a7d4a30e92206ca51896512c21d3c3a487a70f3e059c75454a3ac522c1c3a783e529a2528c5ba84e72c522e1c58387770e06161c5989377a79a567c5c18a990bce4ddca7e54a3ac52528c5c3874f0f3e2c1c1f294bd29a30f041f083df141a2a6418ac31529c952f693a93cd16622e0cacc8b44862b0c5441754a38e9e0a8c20352738cb249ca332c8c30cca442c46752c78bda4b1a9bec6c526f94dae00e936aa43718f4acb50e3a436438a9c4c12d0ac257629c1d5450c550c56393837d06294dae032811a82d30c140b483b8a6cb0df46a3cd472b554b1e27592c6a4eb120ca7986eb0aed4876121938890b711f436792750975186e30d885aa20b093c9b54d3fa67653a42564809848a58e21a5c5c3069513e627c863d27064d923a7c7492c5220243a7881b8f560f64882474f96ea1d243d588092c520a8c3a4874f05ca2d9c2a1921d15ba0f6469f881aa43b2d9c2a1874905ca0a8c56e87270e060bac17b8a99072a0df4a9895489a7f57841f98a4e90372b743a4881b05ee487240dcb872bc22c845278a0d05c20b2c82e474f970e1d3c40482a315ba58a440d8c918d4a324240dc3d907e6293ca6895e08e9f0a8c56e962912c2259439f8809145e2a64176837d0e920e5427387750e4e1c0c69f952d103622d40f794a30e9e18b4abc8b84a49311f4ab648098e9220243d5521d95320e541be908091831c0c9244809960e23044048b750b6e2d12404cb0705462b741f488c10b32204c5c285e905e21ddc5c386af0c6e4bf45b39601168a293c12280b903e2487440482a4a57f07c4adb48c185462b74393870307d223045ba92bf2c024e5c2e18b45149e19f405c960f249a39c295fc7770e920b9495f8b6691830fa4178877709ce056ca5e856d0cd6199c88888c0a57f0a8c56e926785e2150c27287270e060fa495f8d5f24cd52f61f482f102b65622390c721236928be38d83d3145d4bf638184e52bb94b7e8a38370a5b71a3416592e71007200c91351bd824e0b6240bc1d525ce205c18b516f87e25392744c7490f55) (ReplayFast.packedGroup 6 0x2a944c586790d021be4338936507922c4c89c8a189a8311e499a4d0b828e224a655cd0b1a820c3c65541fd83fa08f2b49cd050bea34bab48c5ed0bde14942254d039a0617d4690568fa9b20efa904c3c924115a36a6c83bcad171bbc37c85ed0be20dbc4589338a81350246734acf8bd617b456746198e5e1862b44c037043e2f3a9d1c6810ce24e8ab3cc5f10bde59e2567cac90c5e2b3a5ffc6af0d662ffa2aac1410aa95a1e17783c506255a1655293db2cea17ac5cb85ed1432075468b967f8ed219321b3c367174a17ac3d487ab250e0e24a2c8769172e59d450c967f15495a0e65285031a5d5a0633886e902fe1e22b3fc1d51a2d4db60ea8a188daf17ac2f685f780ee01d4328436786ce17ac3d485ed0c5a2e943408671172e2e7c5c6868d0d5e17dc36b8841113e1b3c26084cb094e2cf236bd287143217ac5cb86710dd21e2484083df154917de5d285eb172e1a342f683670f522e349438a190ce21ba43c483c10c5a1bbc37c841f08e61944117836d07ca59fc44f889d108243dc84085f7154a1b5c1e9936d162559fe2f58b970d1a59f68a58b50acf717b45cf5629870258a498843678f562e9437786e90e921dbcb3a8366acf34f2c8e1567788e24fcab3ac5eb0bda4f26b3b8b9686cf59d49e48ba51a9a345cb3c8c992cf634040aa88931a760d9ca13ca59059628621b3cc991a76032c022821f0cf21a0c16182c106ce0704669807701d6038c09a93f31afa31d46b6942904c2509ab3dc0451a9a4f2468b821f006e0cfc064813f0bd659ec5cb56799a9a4f2468b821f006e59d419f85eb2cf234eca468d01027e03545cb898d2cf72d8c8b1845108424fcc6b65679ace60b82b3bc62f173d4f262f885eb279259d40f553c98bd617c49e4823103ce59d694387a8ace71bbc37c82af055a0db29e4c6f90dd259b419b8309007e2e9419f86830bd619c42f885ef26ba59cc0f3828f235a05ec0548433005e4f240288d18ace71ba4b36838706122e9419f807d00ea084c9f981c1279317ac2f68b97173e26344c48b630c5e353469d8d011ada04fc06a8421279159c62f585f104ee59be11881e6acdb0f7c3d4544f9a02513c676566b8d0217ac33885ef08de59a62568432aa9333dc6368cdd019e04e4aa4545b8206516ab33d47b2ccb11d426f52db84824b6ab31c477266959861518b56aad703a4ab5565f85462e22b2eca4d0596282ab2dd5970ea1440ead29102acb3431c82287a30c2a195486a565789d649eab2ac73f09d654e2adec6c30e7a56f2438c501014221c42ca48c18e462302a9cc04f00a614f2923d481248d1bce3799538aca71d1c17f86fc84531c543248228a58f014c275877d0dfa4b1c2f7918f00e211224a6c94d12a201fa95ec0fb257952a602994a8ac1f1a9c3c4552382ce43aa152c34f2a460a92a8cd60f0cfa4e5a0dcc2f10371233e0a492f08f9b234c87b88d5102a235c40292010d32090c17783c30e1e075484088cf04ce0c4cb1f83170bfa117c1129218817701843dc88470f9a02ec21f5309aa3201828a3c1dd228d469635f878e912b1adc121869d11290f5e35383d704964c243c45191832239c245cd1a5232222e2b28c46908951e5639585bf0f29573636b8782a2ef1cbc8bb55cb8e2e1df434084892b9515fe3be95cd0afd1986272872b0cc153ee3948794a82b470c3be85790afa121c24485cd2b4a1d0437e52b58d365052907c6c3040a53ea873c245256a483c87353a3815612ba8cfc5e70d2a467c90b53358bda17ac32951b7a36e06fa8c1d20121011e3e3c791830dae4cd28c1d1830daa1e3a1f5c3eb2745593e3478782ac9b08d40f34255860609541df564b9cc63f340cb8f3ea2ef1ae48bb529f8f0e4a7c3685649811600baad4c77d2b51591e016807d086130762cd8c1c8f031e04574514783c2451a236c46d0c55451e8a3862b08da189a114c73d0d8613e41148626a12f3b5c2829096ab7f38ec0d78f12ab3716045bf54058c7a18c45cc51d1a3a22b8a8a6d14d1605474618a8b0ca29b0c5456c48ad8b022d9238dc04923d11c5e38b871b0f5921a621086430bed20268a58b3e8fcb13a40ad856c8cbf0f1c45691d1242d131e2f388091136566a0dbc5ab07da056c23f81b7098e20c44349646898f06f405c86c108fe0fb412287770bce202c42695bf229a4ad4152865f0d1a085c2639404836f056c23f81b70fca467487b96478ada1b8c8ba559b8d66566a8a6c5e7229920263bb8808ac8b1a1c25342df81be0ab416f4bed8b562fb2b21c5bd16a159061518b2a95d7164c575559b8c7a566ab1fc26901a2099a8a6c699229958360b3960d1ac11a5e23e8696ac7b1aa425356398b5a4b8232cc3c70cb158de12183f1074956fe12295beac5701dc03d81c0a5cb235c97048978ee61af423e88971062235c97283a0ac531fcc413461b823a07bc28ac61b0a2944463b982f12222233ab11c6b10f254aae27285412555505612183c728294aae3bb82f1023e1ccc95541b9823e06e2b09c8391125582e317885488db11b411a8656ab431bb437395a0ac0f584c98a56038a420b92614c47527a130965be863d16ed30866108c290c6230925ddcc1f177558065ae8b590c7a2d7aafec7390edd55cea709572abef03a417452fba5f6158aaf7c5c12355523e23b948eabc3169439591b4abbf)))) (q (q (q (ReplayFast.packedGroup 6 0x5fc19a4d1f8bd617b4228920508a24f44a144d0b86ee34f468f8345199247e4685523b9ace11546b251e98192033c6468c6d055e022406280bc9a17342c67b83771a7a347c1a08d5b195a343418786f90dd20ce409d9423043201242f585ed147e2a6c54e82af191a03248dc91e9104e096c1c287310c6235b28fcc5eb0bda114489c92051ad944e622896b708b244a6b488d649a170ddc69e8d1f068a342c6644d4f828e070269ec6f90dd259c419b94369a3f32b409d82191a1a071418781f30fee20841bf4cab843250dc68681c503e61fdc4108d1f19ee32ac69e8cad02760dfa69ed4371a3e33dc696c0e9029a070268fcd6701ae04fc68681c52856086402485eb0bda07cc3fb87b508a24814a144d1d81e648ea655c309286e34341878caa99b71d24b4a40019ace086402483811042209c3fb81f3000207148dc8d0d2852115401f823122523592655c30b195a05f46a84acf82fe3542490c6810ce2190e25383308c7724841bb81ef023a4ce41a2821900920dfc1c18cab1a1a50ac0e2830f061607cc6568d510ffa18ec067818118d918ee3a485eb0bda1ef4b4a8d6d0c76190c5794921868a086402486ef0df21bd42f686e91042209c3ed87f7124207e4000800f0242141c0cb818f191a3374a748d6701ae46e42288ace99570d1410c80490bd617c41bf8383061250dc0f593f71a5e096c6b680d505a6203c3fd892103f2000431d87b8975359bc12d809e959f10e4564d2371ac9248610c834503e5247e16387810585219e2f685f1052a0a841088d20905b2ddc0ea8a0a8817032406a8c8486f318c43178ba086cf20b40c7819118f1007600e83e506f2296420583670d061be44c583e92d1e2c4a205c6790d06013402882c686f30d9c1f9801c86cf0d9c574401d86ce2ba42058379003a17ac5cb8ba90d2a0b241e09217119622445d285ed173e59d49f547818bda17c4115820c8bfb219c677440b86ce247c2058acf0bfa101a205c40b0bfb17f400e83d11549102e31693130bfa247c00e840b06ce1bbc2f586e9154a24846558b970f0234743b78ac919b53476316931306ce1bbc2f586e9172e1e04b4996770edd336eb3b817d281132ae98983670df21ba4490833895930354112862d26260d9c37785eb0bda1ba45cf8b970f0226244c69675124218cc3b7924b2cee04fc4ec482d9976068c63e45fd86f22ea456483090e161dc4176801d078217ac2f68b9f172e2c4c34a921707aa232c464882d2402205495c85fd062e13f45b14c53807a17c42f7809101fa00ba567c6790d060afc1178d6295930e741848683123e0de400e931306ce19c41f18921051a06042038caa924319e434185ed222e47e248fc40b14b10de600e83df06f11cc636b953e86f317b45cf8731154a17c494385eb03d60d9c2f282ed172e1e0450c882d0e1e314c5d296751a2e42043b3887f1a261efc27b8b62845f17b42f8822f04190076205967b003a0de46a7482d954a4db45cb4379a6260d9c37c86e9105a33141bc92bd066d0de61bc8aa4905b0de49898d3d06ce1be42f585ed0be21ba40238345026a34741068211057220b488b8213045e322469683351ab2032c48f8ac9159e18cc9254379a62634f449083670bda17c41bc8d1f1a3a083410882b9105a445c03c8c891a5a342465393bf198a068c66d93d718d2098404193849a3f4c4c69e830906ce17ac2f88345198a347c0928079028a07a4a174d1f86124c4c69e85eb0bda17c42f780fb285e4fdc0f48d5900fa18542248d529243013c02896ca803b4c4c2f58d1f227200740328f6b1242046c65351399a3e44e4943898b154a28641e1968d162544e689c8ba89a3f59ec98986830df217ac33885f10dd20cd419b81d3172e347c316964d250e2ea434a93652a260a3c42082c9174a227c9f5c6af0da1347e1b3878126261ba437786710ede59dc3c493130df21ba419b8b630d0219c45d4859326ca12bc59e4cbf997e334c30a8cca90cf4fac674440b852a0d9c2f688670bda17c41b382950422102c68f56cb998a0d1468e56c780f601f41c94ca3994632daa13d42717494c4e3d4931306ce5b1c03d807d07265b262f585ef2b3e10cab63d3f326255b163388372ad875aec6b756c1ad7233e298ed31d08ca118c6bb531da63a360ab5fc45908ae360ab5ec46f27e55aee6be86151a495ae667486151a015ade22f84651ad15ad668694651a415ace0ab876b07314ee62f685f127715ac62248d64ad5f35942fa8d0ead5b129cb55d1c305655aa6689850319415a166368c730a063162989cba52cea5a1433886e90f124c4c3d2876b2d515a165d293132d0a1e943b596752d5335b46c184ff16c55a161ef92872d095a9e11b953ca7eb4fd464f56a5a8123402b42d68517491e063c08ba690cf219c52c53138ed24c4ab41d6831a695a8e6068cd8ad1b1a0c37c968c90cf219c57456a18bd617b423b9256802b052400a94b6a62717b41b3823b0bd64c4c32943a9a1020ea4a72569d88e25a72b37c5eb0be259bab4fcc6d092a359ab4ec6810bd619c42f784ad085d5a6e676825f19e15a6659e96978b1a2d8ab4ac5eb0bda19329b2c98f007a1a0c37c85f10bde4f5c1de8b13078e286408b80a9005d352e62f8ced04c2339a68ac1e7064a0a3a65accb51a960c3c68a4cb9997231ec0cb8cd4a273) (ReplayFast.packedGroup 6 0x343400dc25b288d005622881f880274ee41ab8d5b06ba332411691a10cf21a0c8898012802319e43418011277208b41ae8357222646846648d5b00270b0c0cc81a519ee531466e40118022348400a8cc90262495c01a804904761edc14a80c5016e030464640119a420054664813124ae00d4024823b0f6e0314009810f003631b40ff80111acd07fe37c85eb0be2036406b8d2f19ee08dc987817f02a6448a008c01b18da005411d8cc91a421fe442181ff08ea11a423b8d691aca35b428692f90c2a004422041ff8076348400a8cc90262495c01a80490fba08ec3db810f0dde1bdc37c86f50bda1ba41628d69280648dc6b281ff068e356c8b48d2f01aa032c67b8c8d009a02240b8942c858b348400a8cc90262495c01a80490fba08ec3db815706be055c079813102420d1c6ad91690f4e34ba11dc5ed0bde11440fc82c5047635b422c96b0847708ec3b69662858b114437786f90dea17b437482d71ad1006e6908015199204c492b8049006a1bbc37c86f50bda1ba4162801b00f6055c0a98d6919ee033c3db82d788ae500c56442c580ee03143db81f901c203ac98941f98bd617b416b8d66803700549278cc8802b004c3e581490036356c162832d1a5e0e640fc8c6d002a323415780bd004604920fcc32d1a5e08dc0a48013021e1be42f585f1261e220489140158f96006c6ad82c5065a34bc00a84510292004caaa8d21009200d4063812b0ab235a409e81f8802b0e6411b8014873317b42f7807701be03b40728c8d1ace31b499f84b52d610cb60a480131a42012401a86790d0617b42f782c9042e0cb4160812500460e64406807701ba03842248cf71ace359409c940c901b052400986830cf20b2419682c110be04921ccc0c5017d0cb619680c501a2032c636941919190cb669082170292012401a8399065a20343db81392571203689c87691ad90cb600d8d5b0026348402480350bd617b440687b708a244e41968d6c901b1a0c09e8d6928ce100c6b083948733052400980750732348401a87691ada44e468f813d0ed635a2162c1490026348402480350bd617b414a82c51a5e085c14d8c8d024a008c05e8077018a03740708cf71ace04e43db82d788c250a46b4876d06590b1614a82370026348401a85ed11a247e4b5982e71ada35a4062813d1a3d006e0098d2100360a544338299191a34bc06f823705cd006e690880d003634bc10b82c51ace036416b84398bd617b4366967f1ad90b16690801b1a5e085c33c83e50292004c02480350dde17b488d8d6d22720b143d084390f6e03143d3c0d5257110e609e8d690ed60e54b6287a6858b44e43fc88430bde4d1c6b2861525f20044a4c401b87ca05240098d21009200d433c86830bda08dc46891f91ada0e4cb59821b1ad204f43db80c500360ba41738d6704b60b1ca74933b112655220fcd2570f6d016e2f685ef0589006e37c85eb0be21ba406b80d319ee31b4987911e802734843fc86ef0cf217ac2f8833f08720d6400987a1195635b410d801b03e6071468694590466079c94387a68037356c37786790f420fe400e401386b2356c19f87f90bd617b4009805b027204f467b8d69268651c46b28023003635b43b684790659006ea3f8615191a07e406e934880270d646ad833f0ff200d42f585f12476495c0098d6d2272347c00d81c51a1a00fc9ed823303ce0c9493e8d511752323406580c725412ea602785ed0bde516c66e839f161618546b2852d089d006e9ac81f3191a0a540604013a4760d646ad8149009e0cfc02487f904764c7c68681c526b207cc6468295053202f469780130112006c636845117521eda98fc23b0bd617c401f945900fe598c2288d670f6e034c06c92a198da4c3c6975257843632ac6b6523b8bd617b403b923b0436495c6b6523b818a01dc1ac8d5b067e01243fc85eb0bda1edc89c8d6d065a51643b68d0d1ad2071423093591ace03846464439867e348402487f90fba00d437786f90dea17b43748cc906ea04c407981210a0e45a469782172542493c03b80c5247648dc3db8c8d1aca0a6c21c931ea49f493c0e09313991a065c67b52a1826203cc09085070dde1be437a85ed0dd201ec0ab92371ad207fc6b2523b8dde1be437a85ed0dd201dc06280e1246e48ec3db524f838233dc0c7922f19b945a69278c8d055e45a2927c19723d34cb467b5113846e17b42f8820d254246841ae82ad1ab633240d78c8c9a3f012410d87b69a1701240238d2106ba3322655c5eb0bda59fa36bc0e90dae0d146a78cc88daf1b5c66d8d6d0e9635a4543c15511251b5e0f786d71956224c68683770dde1be43748155029a051c3b78cad06724ce41878a86995703a4000829504720b9a36bc001052a08c436b4ba981a6031c6b38c8d009a444a36bc0e905cd0006000812f027e224c67b4001800235b436b837703de17ac2f68ba926722b7c570862f15c52f960248be497531b5c68f8d0b007a0864024804f01f6463c0408cab17522f96686942b038a493a5d4c5eb0be24c3c636803317ca2ea2655c1ef0df21bbc1bb8cab06da342c0a280c523d24ae60e08cf699574af468546d79956342a000cd0b0bd617b4326823919b61d9c32893d50dae35a423b8143000232ae19f8345257a3322000cd6706ee1be42f585f10dd232ac184800101ae034c67b8c6d261e)) (q (ReplayFast.packedGroup 6 0x336c3c08d6d2d6a18f456541db8022350c07581db0dae34843c08d4f2d15076e0ed8d0d0002337407a80111a8604ec00a81110faa1f1469781f918da098407b41f99a5e076c686800119ba03d40088d430276005408887d710521f543f9801303fe07e412f8ace83f300446a1813b0bd617b44fc89fb262207e46908d6d22620cfc11741ff83b61a0c338817f051507e60088d43027618c41c241db81d617ac2f881e900f2070207bc08501a2027a00ac00119ba00446a180130276043c01a85eb0bda17c42f7830f061a34346a88d3d03d24fdc0f582831a5e01f46b6825b18da0344a1c81db0f8500060088d43000233dc00a830d02e6354200ac011021e1a0437c86710be217bc374801518da07e4686833901ee35449b4826511d223949e584af13ee27d42c389f083f3000467b80150022043c34185eb0ce217c469e81f903d605cc14741f980221be408786e9066e03de00087a6802b00040b88cf6800300040648642800300446a18013027617ac2f8800106120c3c1868d0d1aa200fc0f48f6b03d6456c141807504b634846368015013e0204041918f191a040c92d8cc9052a18ea00ac1f90f85004e2f585ed0426089c6b684770ca100060088d43027600540098d5b037e00d42f685f10bde03dc3e18837101e07fc686823b11623484000829529ce32340cf81971ad633249a993471ad2359422b871b04b60b8211dc011021e1be437483391a1a350c09d8d2f04760b7c63681791aa2097c1e6858f13e90b7e01a8261013e4d34473800b0f8e1eda11dc6830ce20a340bc828a83ff004408785eb0be234f469781ff03d6456c12d93f11a420b4c14a829b24b632320ffc011021e34f46a1813b006a1be42f585f10dd20cdc0ff837f2682209c002800901e646e40bc8cc9227231b46b6809f04b659320ffc3af007e19e434185ed067e445c69083451992013ca2d82c1080503de0088d43027620943e9837f070a044408a833f0a9603cc6b49467199100560088d4318aa17943f480151a1a07e418480f683f300446a1810f1a7a34bc111813b006a17ac2f685f10bde4fdc0f48d6d00fa076e30f96b081ef00446a1810f0bca315400a8d0d1a7a34bc11187e9104a1f9c3e8813b006a044408a838506fe001407980f901ee1c9c38187b9199222a42a69139003722d43a640158fd220943f387ef0fa204ec01a821f061e5374088838506fe001400780f901ee1c9c38187b903ae076c3df869910fe21a2009c19d0c8500460fc8d2f003633dc06a8139067a004c01a85eb0bda446c6b682250022332489c91b910c200546b485010bba306460b86310aad005600980111992052400a4011802600443e885630a0235a40ab8014803707e4697801b002600443e0817302e23544636826301a21db20fcc01b00221f442f585f103f231b401d808b261e05e46868d51062205c467b8139022203c4079918f009e33220fcc01300221f043e581ff191a020c0fc809e83ff1f2c11d80132d4235b400d80110fa201340ff80911a1a08849968cf702724d34088825b01e203cc8c78cc900da480c89c812505be0a5419f8be51a411f2e00980ed0036031c9178c8c8477006c18493db1a1a0c446a8823b019e1e9e0b98cf68477004c00d80110f8208ec3b6c09f0106190ea748c8c87330abc92d423b802607e612d96a6803700443e08cdd003631b40fc823b1a5d07e606881f9287108ee8f48cdd003631b400980110f8250ec12d81f92d4e34ba00dccdd0476006a19ec0491a164ee4690423b847634bc19e8acf01ea00443e8811106120c449ed8d0c867b054c00980e7007600443f7813d026235a46648475226647b469082331a1a05fc6a8825f288d08ee009803b01ea00443e882370476044409e81311ad2332423a91ec847717c42f5930f1a1a0c44567401b99ee337499d81911919005623a8398802700443f780350026348402480b7003634bc10b823b19ee04e419e829505363234a2086430476004c690801b1a5e085c0248015006a31b40fc95488c87006c69780131a4200d402480110fde02dc10b823b19ee04e419e829b191a10e614a924c87331dac2b3433d9ace10e400a924a865b1254053423b803634bc00887ef0026348405b87c10d0219c411d8c6d02e25a04b56423b813a07e4b4f80a683f317ac2f8825b04c24cc4686401b80221fbc0098d21016e1f0400d8c8d047631b4041832d19ee027c12d966f03f23432196c01b191a06746ad916903223324a6f8cdc8477006c646823b02f233740bf819119ed08ee2f885eb261e343400d82370026348400887ef0fa2043c33c86830df21ba46a8833b0622511c12d823b0116337407a8111027204c467b8cc92ad60cf4163423b8d0219c42539570803700443f780131a4202dc3e8804d03fe343400d8cf7027208ec01d8089231e03c41628d5105af0c4408842c58d0219c413e86428477004c69080110fde02dc0ff801b19ee1f04636823b04b65a7c96a423b81be08dc17441ff809a08dc00887c10bd617c401f93db03ce4c3c184825b18da4d34a1c813119ba516c664401b80221fbc0098d211a1a006c63681f983f23544132944683f331b400887ef0026348405b87c102e63374b4f9490803705fc490801b1aa102de6b385eb0be2036406680d301ae34bc6468c6d19ee05fc98789211aa2) (ReplayFast.packedGroup 6 0x10437786f90bd617b43748d3d1a220ce41878aaf155a245cb5d863104562ac43b7847123e50de665886f90bda17c4374837911625b0c2a68d451a7a344419c830f155d15362f689ab1962010445784711aee14045ed43799afa011405a8d33286a08941bc96771aee04f428084d10f76333407894b686f31a042f586710bde0de42388155085e522425643799a8a35f437785eb0bda1ba46bb876f0e962fec1bc8bf689a304c4a64448d8bd617bca4f444b8bd617b4902437fad7a33ea043c35d2771004e3408437098211540668045000219c4043801305be05c40bd8c9d067a3aa493b837f27e50f361888a8b15660f1c4f9437f808217ac2f885ef00d201f42398471005e079c6728ce301e2335c09e850104421eea16fc6810bd619c42f796688027335400980cd09821a042f586710bde12b462f842f0106125405084710f9233f442985db09a1004e02086710be217bc374814502f232ec3c4801313624f2c0d881af19fe52946794013828a32ec0ba8c9f098203342f885ef00264f2c5a185890b1616142b195cf09a1004e2f585ed00d2019c028801313565b043b38652810f1a0437b81590afa021c16f85850b1e2f6216fc0870bb61bdc34081590afa13042f586710be21ba416f8be917d64a1cb64878914462aac0f581d519ce344c0bf969c85bf021c2ed85d10d0213043388581067a12b45ee86f70d0205642be80b52d020b7a19ec5eb0bde10ca16fc36719fa33fc14ec5210b8d021e2f585ef010e038e2458432810f1bdc34081590afa115434186f9010e0f041de8aff02b62d0a043c0cd010e134442787c10142068c42887d3098259dc14e8cf118d233140718d4e853b1a042f586710bde59a40bf8cfd262e060464f423b8bda45720ffcbdf182907e60a392f0828b013c08181fe802733ec67e804f00a60ab465d89a519f100060008cad03f203ec0a2823b00260ab401e967905390ab637786f7009e014c29c40138476004c29081f9999207e40008cad0d021bdc0b7857d052f1a0433886e9052d0a7601e8671231e046c9d18373056508ee0008cad2902332411d91c302de07e60fc8cf68477000465686810ce21ba411d8cf7052f05ec0be84af0f120aca11dc001195a52040fc8cc8845f013496041f9800232b40c7819719ba004464641d78bd617b4a0540b781f6463a00ac0fb28e1004e6b5801319ba15ac34086f70aee000465685eb0ce217c43748015250e0dcc3c481eb02fa343467b85d3016d00563408671002a12bc37b8577056502de61a8ac103aa28d200acd6b002633742b586810dee15dc0008cad02f633dc2e98b74802700046568011191a35ac0b7819f19ed00460268c52800b17b42f79650800300040088d43021e088c10f8d2f1a7a3432000c0011ace00446a1813b000a3324079801518da075c08887d500261fcc06c80b71a5e3484b45878083af00446a185eb0be20c24187830d1a1a354407bc28303d500560028cc901e6011c0008d670022350c09d810f006a31542f585f101a6004c0888309061e0c346868d3d22b64fdc0f58d2f1a424ce46b6942904b64a1c1a286cd21e62bd431f8afb091a0a7414b919e802703cc0238d670022350c09d80350bda17bc3e787d50fb646e4228942908aa3594225850702420cfc1a2822f1a4100160008d670022350c09d8035009e004c00a87d503f2001464680450f6e1f0407b8d0d061e51d40888cdd01e2075c0ffc5f10bde00ecb2440f78002359c0fc8035002600446a1813b000a323402287b70f8200543ea804f0be217bc01f80f70612044407880f5005e337404581d798da5a7ca5840f78022043c69e8d2f008a350c09d80350bd617c48ad93f703d634846b6825b27d900160008d6703f200543ea8013009e00446a1813b006a17ac2f881ff1a5e0014686803f28b6337407a811106120c348ad93f703d635446908d6d04b60a0c68f8c6d0f8203da002c0150faa07fc69780011ace07e4009804f0022350c09d8035061e51d40888cdd000a003ca2d87b700761fbc636826103ad07fe02780111a8604ec0878d3d1a1a0c3ca3a811119ba03c4a2d806d29ce59cc09241f98022350c06280d9019a034c06b8d2f191a31b467b86d70112348415680bc802b00046b387f3002a036406680b71a5e323469081db84560ab48d04015806a00046b380130022350c09d91b90092348400280111a8617ac00a915b1a1a0c3c4894015821e1be42f686e906120ce49a0833f222d004e228846108aa44a46b440018022350c09d810f006a1be437480130002337407a801506120ce40888d3d0faa1f5c697882903b6323402280cb23720e143a481a319925a5489c8d6c83b703840008cdd01ea00446a180150612043c37c86e90672004c2f69341067e445c69083451992076c6a78cf683b7000466e80f50022350c00a830900264d0408786f90dd20ce42f6833f222e34841a28cc9009204ec08887d710520e143a487d10fce34f469787d5006a03540df91b9032a11442a78d6b1ad2052c2908564802b000466e80f50022350c009813b006a17bc00a81110faa076c67b81f91a5e03549a0833f032a063c0c88d6b199232349a380e1017e3594011804b024a47ec8dc93d52d7d07e6008810f1a7a000466e80f51a8604ec00a81110fae20a43ea87f3002617b49a08385067e))) (q (q (ReplayFast.packedGroup 6 0x34940e2804d007602248c780f1083e0b1402a80c50fda1fcc3ea80b7199a109c00840b79aaa00ec05b82d71961109e02b80c5068e4a020fbc5f1002603242f6855503ee22c46458427028a064c63d44279916066463c41f7819215540fb805b191e0004009840b193217c42f5930f18fe17d402c8057018a320430a84270bca191c44787ef2d4e096ca7745e5846e17c42f5930f0cf21a0c37c86e90e922204b5382e726364a1c16384010f49109e64a8c990dde17ac2f686e90ede321c3a58c4e83ef03242aa805b191e0004009840b193217c42f5930f18fe17d401d80c50bda11d40fb8c790aca320430a89e123c65a2c643834515e507de23a80010192155402d8c8f081e004c2058c990be217ac9878c7f0bea00ec062804f0296478c03f8c870456320430a81f7107e109c24593e083ef071402c80570ffa1fd443981f728ca0df4323456580a21e048f1968a8aaf000420f96af0c2a340a2aac089238a004a225c2af0179102e23b844a8027004c99d840a891b084c11282270442123469540f7861217ac2f8830d061e355407b8d108a9f323c9f78c96802302f41578d5c80030004b3b801089ab17ac2f88d19261e481a246c6830bd619c42f88d051a2a4f6a1e6cd830442344a1bcc48d010e501a19ec0f50f7508ee2f585ed0ca102de02780b683af1c3c40b4011800217ac2f7949f002103ee0df87eb05a5004600096bd0021004e06a80cf18c90046008801301c600041bc823b263a4fe426a80fb1932360c68b8d3b008a050401b821d179d03ee33884d500020de411d8013067a0044071931d27f201042f585ed03ae273c4e9967927e6119c2a780fb1892311c4eb86350aae15546878ac506e60f322aac4b50876155464a45579ade35dc21d855481f7038c2ab8d771a22050401b80fa8aaf1b3464284b51a61153e2f585ed17de2fc43178bf289ab00041bc833d27e601dc174448d80960124691442f985e2e2a1e6c01127f2306c61c858918950e66b2f8b5686f301f49f9423b8d0217ac2f885ef03ce49dc21940fb84422f3a071c0d728a5004e0098000814b360ca308d74802708ec9f9401186f2004c00085eb0bde31f4a4f96bd1a020f346738221006e013402086830ce217b42f88cfb08c60e64b3b8cfd002233b4a27848d01b20294a788cbb01f6463c0448d4b051a28f4071822d2885038e2f586710bde5b042338ea9085d029606c88512cee33f42f585ef0bb6038c26a4011873259dc67e8cfb1a02013402086ef0bda17c42f786e903b633a400880d318be022401780fb19760294677876f2d161d2c1a28af722ba5b02052c399009a17bc2f8804119f600440698c5f011200bc07d8cbb2cee33f40ed80df0dde1bdc2f682372292119c67c96c10a7214345b54011879a339c0ed8ce9038a037c1cc967719fa00446808cfb08c6088401b804d008217c42f780a518be022401780fb197604dc6a383470a9b33cc269c2af28810296674804919aa340467d846319ce088401b85eb0bde021405287b70f82529c21940a599aa0214674967719fa050c09b8cef197608dc8a484672d82134c245916506120c9c052826519e1134e2f6849516690e666808cfb08c6327c2698c5f01a615341cc813b027a33bcadb8cfc87330f3467381db19d207140248d01044200dc02085eb0bde1edc3e0839919aa038ca48439983b633a406f804d0122516c65d8d47068e0e64679454d99f6134c62f80d3193e340423183cd19ce088402680410d0619c4a278d4b051a23dc0c2945b197604c42f585ef01c643ca269cc9f09a604f42a644d3809a17bc2f88041011200bc0788c9f19f634041e68ce70bd6153c06c8ced03b633a40e29441052a155c08887cf0fee4be42694557993e339c18893d9110233c206dccf319ce076c67481c501e2022406d8c9f0dee1be465d810d068e05e49408cf10f9e0b5a2a7c5ef0bd610cc68083cd19ce088401b8cfb08c6153c8dc88610f7221442459677193e118c2f585ed19fa176c28084d5183e155a2a7c5eb0096134e9de8cf8879b5af41e684d31a7a12342a6d67719f912366778d010dde1ba429f874b0ede1232269c3cd19de3404b5e86ef0bd617c43749677002233f43b7874b091a4c3cb388188891b513c5d043cdad7a17ac2f8823303ce0cf6340927706790dfe06890f284774cecb3540138002004c11d8379800258ac9f9435d8d1a486a16fc5a917cd08ee2f6915d19f212d41bf4013800217b4009823b22ba33e214ec6810ce212b211dc0012d7a00042f6915d000208ec34085eb0bde11cc21786830df217c4374837924ee0b7c657964d02e205fcb408d0f223e354c1de83cc84770de41ae86810dee1a0c37c85eb0bda08ec6ba8caf05be0cf42458171016205fcb40857d19be354c1de848d053a2ff458583c7145112365fc8a27078e2c7a14ec03508c60334022862f0c6a134c098813d199635c40d5829d1ae50d762f6915d1add004e000801306fe5af41ae837982f60b7a1aec48d2d7a35f422c84370cf202d434185ed06f235742a6854f06ba5b0c69282c7054229921aec78106ba06bc666454f9aba35f405a86790d0617ac2f68d3305860a7c5318a650c5e299a2a6cd5d196200d46be84590cf202d402286830bd63514113813b0a9a34cc1619435053e02ec925862f14c515366a28cb11afa) (ReplayFast.packedGroup 6 0x19c437487890bda076c078805b2d82045c5858ac7078a314202ac00f002605d4008817b0df21a0c0c083bd0dee1a042be86710dd21e2437785eb0bda17c467680cb01b231f467d80f100b6045c67c805500ae50748ad81eb27ee0dc42fe91ad2d722bac57c40578ce21ba43c486830516339cb4d8a2c80ab33c4341867100aa0a2c673969b13ea28c41e28a0080ab1bbc37c85eb0bda50748ad93f706e217f4b608aee8027003c0088001002605c40bc8c9f0a0a015467680cb267631f202ac01119e2327c0078001083e1be42f585f10dd24c3c02b8ce70676022463e4013801e004437b86f9021a03c407186f70df20434009800f0076015406286810bd617c4374817f2d0215f402c80cd019608bc23a80db261e102c2b2911f0002107c2f688bd0566122c9d1918f00a6328c029800101e614143ec89191aa60c4468740db8346336202cc6f70d0215f4000968101e2015463b8c7b01e61414159848b0fb2069c2a74013801e00ec00086810dee1a0c37c85eb0be217bc3748013261e015c06d810d029a05fcb40911f0afa0ef402c8c9518ee322463f8503062224645468ab5157200bc1e3858b015202ac50e40598df2003c009805701b605340bf86f70d0215f437485f10bd64c3c88f8001019a08bc20580591b0632cc6898d570bea0c44a00422f8346338202cc5f1001e17ac9878001016e001420580591942505c65b84ff18090166000841f0bd6140c02c8d751aa6343cb57943280b303cc02c414d8022038e1b38cd481b717c42f5930f0002107c37480110df205c40bc8cfd193e339c63e8cf10676140c044c311019a2adc67d840b2d49015e2f8800f0bd64c3c008805500ae031437b86f901e204340b8925b055e036a009c6f7001e004437c801319da33f464f80cb01b203cc63e8cfb00b603c405b8cf9021a058402cc50d0111004e00786810dee1be40b896810afa0434078801300b2325428680e280b3141c06680cb1a6634d4002850d1a61004e02c814d01c603340658d33016e004a071cc85191e038ca1a414d8dee016437784370a72004c0658c7701e6022464a40f1807617c42f7822e8113015402c80010a061f642a885831805004e000841f1a6a3294b4180f30aa2302c2c28c02801f0224068801305ae02dc002800f1a62330469a850d0002107c3408671095e03c2007c2d7002602dc0028089018e00440628001083e17ac2f6840b029a003c19f8781223232ec63e8cfd1a0233a4b608cf9068e14346798c31055e502492d9671283a060a007c14d0112031c00880c5001e076c88c8c7c801f053416b840b002602dc002801100aa016402b80c50002109c88c8cfd19d25b0467c840f0a1a11043f08845001e51b2213c14d0022031488c8cba829b0b5c2058013016e0014008968b0f02053421386ef0dd21dbc2aa8cee884f5a2c3c086ef08161ba43b780b7000a19c422584270f5a05f43c445558bda33f468096c10e962bda225d66f250e1bbc20586e90ede1eb20a6d68b0f0217f40a68892816f1bbc37b80b70a710536b458781081601ec0a694031a7a0014213844b00021be42f586e919a2334c64d8cbd19860b144aa444b8dd21bbc3b7844b0aaa155c69483451a99155e08f8c088aab00042f596a90a06565c65b94170bea30ca225cd49068a349a213c0010dd21bbc3b785eb0bda1554b54844b2632109c6c145558df21ba419c85eb0bda2bb45778a830aae4f9a225c0010a06565ca0b8af085af004c04480d1018e034c00880c500021be43748cfb199a324c6998d7703b6349488c8d452d160d140e0814d196234f419c85031a220c3c541401385ae0224069801119f6055400944278bea2bca16bc0c52cc90b16000841f0bea340c4ec8345197907de3408671095d03c624b84ff1765038e00280b788d2500a044c08918de17b42f7844f011231bc62d801118be000420f86ef0d021be433886e9016e31740b984af0f120acc0b08165258d02de06281a5034631ac62b805b18e2030406c82af18c90226044801118be02dc62b80e318e2036463281db18c603c462c8c5b0002107c37c86e902a6055469e8c672d165a146308339061e50c2078c0110026317a071c01118be02dc62b808900aa016406280e3091657a462d8c5901e6000420f96850fb1038e62d8c5901e610dc000841f0dde1bdca6d947708ee5a14639853918ea14346038552816f022462d801118be031406680cb18e2319405b81c1081631d462c86ef0df21ba403d815302aa500c69e8c6706721dbc6398abd18c102de0668c710022317c283850d18e6055423a855e8113004462f814d002703140e04011819e0324008942518ae004c62d94e9031e3172009c0cf0022004ca12840b18ea032462b81db18c6016c6378615016e0134a2d8088816f00042f585ed007e038c4ef40898022033c00980c918ae076c6319425081631d402d8c6f0c2a1a0c37c85ed18ba02dc63483bd16160e7c0448c6a81c717d463040b78022033c00980c918ae076c6319425081631d402d8c6f0c2a00042f585ed2ce231842fa8b8e81130abc91240118026035c0628001083e07dc07182c5009a02240ed8d551a4a004405b8ce10896064c6ae40b78be217ac9878d110002107c340867127ae32c4a23825b094e02ca008c0d703ee00042f880130bd64c3c68880e303b6)) (q (ReplayFast.packedGroup 6 0x498c22380711266076c03782d70cae5634361806b0076010426f84b107764a6c1b0939687770b5c1e983bb12d225d44a38941036f1a34263403185ae25844b4895b128e00c446e81b687a70b5c01e80311212237c4f1893d171226b40db89c8802f0b8c0ed82d7007a005c037807104120f4c32b958c87a70b8c1e082d707c20f4a1f5c2d700da01ac037807112fa25a44b78961129a23044a043d392fa25a4a02803d11fa25a448888ef25b625d21e7c70f25a50b8e3d181da80ab015483e83111d9d091601e806b007e01bc12d82cb03aa0b8c80541db83b6262a009c0131cee39e42598e7483b71dcc01e806b007e01bc1dd86bf03b60b9c370871312ea09141fa83ef124e24cc905919311de090416583ce848b0eec0ed86e112ea1c4c01e806b00de0b9c35f878b0ee600ec01f824511de090416583cf07a6482c4998927080a48748e49000879f258416b896912ea00f4035806f05ce00fc038891103aa0f3ca79894109c2132c80243cf87821e1c1e742458776076c4b08975007a01ac03782e7007e0914abe919312220f0449988b722e6236cb1185a9128d0f7624a9062879f0b5c12d803d007600fc0209203122225a434c81d50882370c801847b091e48520edc1db1309091601e806b00de0f74173957c80ab0c2c02a41db8776184412283cf07a2076a1e7c42712ea1ac41e782cb0d1e00ec02084b109821b4c36b889c879f109c122854f11dd091630884270a9a25d4347860d07760fac12283cf11d509164ba868f0776091431a8932848b109c354861107760fac4ba868f007600fc020890d048a0f04af54635878a0912306c9750d1e1ac401e860d11f60f1c12183f10f1d183630884270a9a25d434786b1007e010488e82cb07d6243431a88cd119624ec44886a12a361832308c4270a9a25d432c871b0ca2447416586111245194638d8659084e153401e88fb0ca223e238dc427007a010438d890311c21624a8589048e37249c213854d12ea1ac401d803f07ea18448ec82c907820a244774659884e153c32c88ee8a9b1bfc38487070a9a26e232cc97507760b2c4938611884e25d434786b1007601048d487a711ad153e01e806b007600fc03786a904960b9c14644278eda25021f5c9750d1e076c1e08933048b0fbc12243cfa3de487a122c24523490eee01e88fc845f235c448951c807b08bc38d84270a9e0f3c123920b077600f44938975126626141f5917b0c2108be117854e8c23184401d803f2c9e164c1e093ad1281153e38d842724160eec01e88ef124e18442a789850e9a194639686588a9f23bc21383bb00d600ec020806f05ae25a4328959f1282153c211826504be0ba46e946518e36109c905892707a624cc01e88ef0e964872308c70d0e1225a416b89848a9b00fc02086a10c21109e1dd871b007e0104488854d084e25a416b87150c221a843288984884f23bc0ea84270a9f0eec035803f008201c44a0842312c213842a789748a9b1c6c01e803b002e00fc12389750a9a25a43d289410d524ccc14683c105921e0434686b10076010490b88cb0f4f2244aa086d28a9b00fc020854c8f4b1db43c0c22f13091db62c983ba8daf1ebc36b474da2d624ca268c04709a11d2e35e89468e3700f4370cc8312f91b5e87d89108ca3164c4a046478e5a4442321c6a50076010487a463b8b1a597a31ad0fb0f060f1c486461f8586459c15e442780e201ac21345fd84c640222f2c1ab03463c522c5ce3d034e38022b2c1db26c5155e7ca83111f8115567b493031e15053622f86e0807b00f44c5814d077515467ce8ff30bea3f820a6c9610f4605322a7c4cb2041153638a929087a70f4c8834537827e3b3201ec03d13150e7e39f8536807b00f44be42a3887645b20a6c58f130900f64ba83bb054605341dd801900de01c42c7803d0caa195c2f982d70a9a4b9c2c089ca807b05341dd858f00da01c42b3854b007a01041cf863d1dda1414862439f80d600ec01f804100e21534291839f0d161a44306899909be12c21cfc39f05ae25a21cfc06f00e2279c4f2872324220e7c265899e8a9b153418a893b05ae24fa2a6c92d05ae24ba0a6c14d077701c4036806f00d625320a6c14d07b21eb20a6c98b07fe09441dd8167029a597c2c2895a829b15340a689848a9b1b1c035806f05d248bc161444b89620aca1e7c3cf220d11062f387b30ffe489a21ec4490a790e7e01f80410d420e7a213c4df008200ec258440ba1020f0c401439fa4b2183438a865486bf1d1c38b82f52b510b5e38c9544845f0f840a641db8e2e0bd4b04414d848e1a9ca1f40e380a20134343867d058d036e2dc85c1134d01862078061108e0d7c21e40c580660114a084089a2ce4b5c104405994b2015e1f88a4280ab0c3c76d4013802642fc25a90ba802712e425b90b8801f004400086f70df217ac2f886e9001e004c65d817b02e205fc64d810d198a14140788c79019601546608cd3261e32f488f85f52865015600980cd019633342058cc08027003c0088001083e1a0437b86830df219c4374801302f605d40c08cd50f1215f467883bd00aa015c67d84a7019a124463e80f1022e016458d839f0a9901666788059078a2bf202ccaa90b122a9a02bc00f002605ec008817519aa01541b385f10bd64c3c000841f02f6102cb5286f902ea1a0c0c083bd19e2) (q (ReplayFast.packedGroup 6 0x4f348bf831f12b216044a5431f878200e40008037006a56a4175831f121e0c5c388894a8b5316a44a245fb92e617ec420889f10fe4394317868d0d5e1e8c36789890ba2471a47cc8f91305168e4af88fb1306168c3d189888b4725cc2d195e091f723e44af45a3928a168c46a48f98b1e252a2d1c8590e5e168c21d910d1295212e11983928bf71a342fd45bf8b7e047c8d3884a91ef455caa3484b8b7e44522fdc037007218bc2fd47f3806e01249ee854e8223511c18887f30faa04422d7c72f08761ae42d7847f09d2212c25d4017802e516a47ac01729b123ce00b968c91df005cb3c48eb802e572a474c0172951239e00b910291cb005ca0a48e3802e5662470c0172705206e00b881a91bf005cad248dd802e543a468c017145d233600b95b0869b005c1a648c1802e57c245bc0172b5d22c600b90fc82d7005c0b548af802e5442447c0172a05222e00b91d483c7005c0f142fb802e0bea442c017110921ee00b919a90e7005c9e5486d802e4e62434c017246913b600b84ec90cf005c86f4861802e48c242fc0172465216e00b919490a7005c8704851802e465a427c017231d00be00b802e80ff005c03f43dd909e125c1ee484f9baa12446e9484584c6097c6c54843a0ae415425a8e5080c3114c030483f8ef65852105c6c70d86082a41bc01708ea474a0dcc3e9037120ce2d392aa8c1b054c306400b843a002a40bc3ed21cd1bce37d86f283af1a640eb405787f2015a11dc4770475102e121840a85bf1e2c16f480d8be2594a401c717224104460988110873f170c1cf47f9860257421c3c717070d1fbe38b92988fdb1c5c8f347eb8e2e4d723f3c71726e50cd638b833486771c5c19d43378e2e0cda3f0c5c32ca91f7639192108fb31a8487146dd8e0a1b723a2c7452a411f2e387886c8f8f0f6cab447b38efa541a3d3c68126f51e3e0289456822303cc088476d8b5a16ac5a8410786ea0db4083951e8e9b1c4c8c3474b8e261e22396c3c10cc5197e1ec93cc8ca319442c28581138119464da858f1399036e4c789650e5a194406d874d09921db4241874b299a056494681670cbe163c4f5474d8eda1d34396865101b600840278069090653343c787a70a0a10c42588f5302e2065c7f047a78ca2036c24194cd02ce4a340ac874b0cbd1e960ce81af1e21197e4e089bd11ea197c49c478f81b6120ca66802100d2568c029804d009e05d40b88e99032e3ab23a6c65100420134034874d086239da3a6c0db009a259439685a91d0a1734275804f1c26014c73e874d083e1db488084b102ea37ec3c0c50501e604c43ec476d92861d364b2858d12a11cb632889650e5a26c43a589910b1a268a3a5c0db004201a424186a526191cb62c789a28cbf0fc432f465192ca036c3a6872d0ca2245c3a588d30f5e164487d8991251a23ca3a5c5ad00a621ecb1c91c7135624a486e89008ca31cb44b2874d01b616a43d2858f123219442ef874b00ca018c2e686428ca325942d4806500c61db42e6865103823fc23b6c74d01b61cb43d289650b1e24642d4874b89d6264c880874b02b20fc41e290ee8e9744040b389388e5b1d343c7872d0e9a036c3a5893713220fc424194cd13464a340ac960711e51d2e4b285a90e5a1d3406d806500c61d2c2f584eb06be163c3c0899322020564946876c8f030fdc1f889248edb1db42c789388edb16a48a2858f11e91cb64b280db0eda1e944c885a90f020194031872c8f4b1d343c7c59112c91e062e684eb2c191db606d848302ce53323a6c74d272a261a3a6c74d279a261a3a6c949130e0f044b280db07b224d448a87190b52018c03383f105de46ac46990f7116e53941d183a102b208fca66867d2512238c17492288e971734396c6510c87070432146e18ece490a36bc50d21951966029804f09d6538a06dc04d009e172c4c780db0cb2271c4d486d70c861b848d588d3233a1cb470b818f2abe26da396c053009e065c38dcf59096a3d6a370c04d009e06740cc8e168daf019403181c08ca3013402786508cb3019403181c101b62524026804f0c8619462ef8e85032e3d6a321c053009a3fc471e84b51fd518d62ed8ff08c2f0d8c37e461182064e4492d43398e2e0ce2306c39b038114be06e911886ab0524a348355024a04ac29793568acb005c8af91b083b3005ca47400b84c251cc00581d88a9f087414c94ac8a9b00cc06987bc898f116c01c80d7027e1eda220c617111612ea1b7c2d925ba0dba213c0350066366a1fac68d0e4a151c95f43eb8e4a151c9c543d38d66224442684c510b50eee34982410596099a19ec3c304860bbc0ea870f0d32232c46488c32402201440a910b21e2099cb1f9687062e0e9c22f822302760cf2056c6a9049a02b414642e38996131458e42d78d4e0a46144828f039207a2038c6c529aa553c5e0926c80df009c2428ea900db276c257406b8cde19fc1484017802e01b4035806f00e225842c7894c848b38bc1508fa483b7396c83082a12065010625c9064807f0b2c419403d8d1e589201dc68f07ce4b8a018c19d035e3c1200cc30f1f25005e4c2801703b60b5c01e806b007600fc03787a30aca0b9c144806f00e2195c01e88fd12d22444477897d12ea18f4122401787be005c1ec82e31266006401e803111f9006632183ea802f005c1ec82e303b60b5c00c80710f0a) (ReplayFast.packedGroup 6 0x3ad24e7c4c1139e1b345584a61a29e3abc5308f9c95e304fc5784af588020b62579ca9d0c5e2a6a578cf1f1d7a371c8109025008e03cc067845f044e1eea577c163005d027e187809e94c30c3c53040838f72020c3e1947c95db44ec2688f1095d7012c0248f28959f01240228e049597066c0cc81971b261e7c6cb4ac98d5e435a4dcc04713712b1e028822b00fd2b16260913b08c611549358fec8aaf155c186830f1f2d2b0644c8ea706163a8a55ed011061a406a55cce5d03323822546ca8d1efa06bc7794a8d8352068c7984a7b94f629967038aad03321e7c7294991899613244c849df8bb2178483849d38806274c0b649b9808a380229bc1430a6d26a677d81991f11260e4d48a8d17111f1609d813902623c1a249c197033a124c79c44c79372131a0a6ca650f3e260a04fc13f022a1f543e289df013e020c7438e771c26089c0a649df9bda37946d5822713bd26964cf89a5033a06646ff4381868a0e0255acab5019e035c6ea4ab59b66034c7dc4a6794ce38bc0638db28193032455c8ab4955f2abc71c4ab981a603346c44ab59b76031c71c40c9819e035c0648d9495633ee47df8f0508c613424fcc9f91d652abe3d28fd8955b065c0cd8e5893f327e46f8819b1bf92aae09f81331d212aa62ef85d320d9260e2f28982954f4c8c9908e56951b18dc62249a9935218f45d54a8b8bba57b24f9cd872926384a4ebc9f313ae37c2541ce2f1e0a06c47de4a7b8062065c7984a67819e03246c74a65933e260a40bcb4f14ae2c4440b8b7e811b56f4361802f011a53840c246738ce61a142564707a42e1c1c8fe4905920a280a531c2cb14a923fe7578e99032e37ea478c8ff059623c24c5cecb1bb6397c4c58f3a93eb04e44fa4a6182764cf41c24a5d84a648f41604a5b899613145a24a5184464b24169495f94b6257c52e4a3d819638e2484c90912aa280a484c2cb1212241251ac6552b7a01fa518c455219928be1318a02945b0f7c3d64a2b832e3be2514c77b024e1e649ab49fb80a227ea053c261014d289e0228e108c3b3704068861c944b032c0688d88824303cc090461d9f463c5c6e0821d04c218742684a23941e0b2c5284a1d8ed61eb24c5c083131528060cf81971ec527ee17d802f038e0cea4fcc19f032e3a724fbc1971b5927d609e81311e25050609981411d3527ce0cb819d1d2927c60cc8e1893cf065c0ce8f5093cb17c433886f925860ce24f1ca0d0596293a4efc45f09a1276e0818128907b03ac26f400780720e144118827107a001c8dc49d988ca50f24ebc1991bf1274e04b82c0939f3ad42688f168d471a8c38a8608939b0554a4a49cb8ef61de43d449c98b422fb2191c71706461bf24dec9bd1392089410b9036939326f4815821b20a126f610c8227044640ca4dcc21b044e3e9a263cfaf04323f2a249c0451b4e3d247a88f4b0106089c24987c1098d0dae1b580b2935b04fcb4449aba09e4224366908c8b7f1cac2df49a99742132c2648bae934f4374a80926b005a3c324d2cef51ed2065c70f49a387e6290a4cfc99f0352064c0d28e00933f15540c8818f1c19185e28d86168bcb162c2f2818f032a385a2c5c99f0bca162a4cfce1b1de206c47b849999b62366c6d08db51b5e04c41a28219061e58a2422c8451ca2363c1328e4093174bec04f4989883a0bea423c62d09f10a960f885bd08760a9240fc47b09751f2644f914a8d370f1c121869b2b9a0e82360c851231119ae12384bf8bd61a8c344434f8e2e5842152c0b90d820d3c152881f0cd612fa23bd57b0f5510fe118827705d109ce13981c9839207920a1c13d0282050c753440f88ee137a051c453081e12d4051843f108e1f224c2d3572735154e28680f30aa517960c885e4930738747b281971de5215e21d88a910ae45b24b9c02512e508360e7820c92fb38e47d5829b1f7125ee2618a2a92ab132c4aa4975809e014416c497380460c1a4b7c5ad12db0fc4a728969a1f2588a4b3c1cb03d525866f085fd8bfa097c1328dd88bfb17f46e5495f94f61314530495b844e04fc8db838492b31c342fc4955898a28924a9c26512a317d4507494d85c62c6459342e385c62c5c2648b14928f09846ef4845908a390c1308d90928b16b460e49438c5e0ea24a0c7370c924eda49fc21f243124de2d68be08b37166c49b493d9f863e641878eaa85bf0b7c939493b9dfa065c713493980fa01e42af493783fe307461e49358b5a588a499c2f903cd24be24388ea925b01cc1c9492985ea0e2419c47038e06596a493ced9061e4062492c71105de1982163c6c504a20fec10392f72a76024416348558d22132c42a492389962cba490c32503c9246612494ca922f0a649c2491188e6243e20a8430820315f4080811a921b03cca254721948e1c842d58a4e8e43293c523956d121a226c52c90e50e41243652783f5149629242c6890d148a57ec526490d8b02293a484c4c5148d241659b82cb1489240e02881c7115d24062f587150df923f635194ea91f70544a4a48f987be2a7a35bc6b729f523b604680b28ea71c049c3875290ff0b2caa845fb81da4f4c21584de89431284055881a8b53120420e45a38eb623da18fc96d12be25ec2d1895312da23e439c871312e617ec4b387a3131216a48e388d711aa224440a831f0c5a21fc349945111d921fe8a58944863f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bec105932f137248bc30e49b98296276a30ec2e72bbe19fc337828d04161e8c1ed83d50c3a2be42498a650d9a2cec742461d937a204c62e80ba850f180423895db0abe49e451b81df2346052c37e82d907620caa01dc2750f3e1e6c01d877b048e443c91792d704fe1a242b985c680771e7c17287630eb609d449c876b0ece443c173803b0d5224e4172910f0ef6599430e86a3050e12aa30ec6a926a61dec300888924d61bf427c83b117ca0f6c1958c57095900ee13a8177221e48bc88782e504ea05cc3b593530ef61d9c3cd88fd00661d6c3b1893905ce1a8c1438271176a19143cf874907b60f5457884f50076126c19f8a7b09262c9c55c80470332449c6188e6c80770b943b593531272443c1738bb50f3e1e8c3b38be514f6124c5938199007639b227ac6451582187404185051371126e93284f92b1a111c0168208850f18042b98c5709ea2aea13ac2e50ec6320c13a86c70f3a049ca20817f0aa909d61728763024e320c13a877b050e1a24644879f2676443c172817f0ece09f424d814c9913320c13a817f04fa322499d82c28937126c5da4c89a8821552105c1c704152ea65d4819b031e3e0a643d10f2bd12b368878acc990b2b5c56d858915cd2c76b3284b084db09fc1364af195e22c747fe822120a1320e88782e50ec61dec1ed85a3159b57a40c24abb869e017a47ec4712bb610b447e841304e1049e0a581268f3319bc33f8679069e0a322a8c5511fce2b347f88f110a1e2aea2bfc7990df219e42bf83af2bbd1e663bd86fd0f320ec4aa195de99030a6414f8e2c8b5f2eac2d78a990b0a2a5a63fd06d1cae06c47994281a2b60dc2137c26f05021a2263dc6710d060a3a093c77b024e4a8c3a09356955719d495348a98cde58d200dc7051152006a311d2650c451f1655587c4945311ac226427184e24a523abc14b1451028e00096c118fa33ec67c80a318bd188e3bd958d09f244fc31147558d5212b236ac7550daa1d5a63cc095018531de12191ce98eb1a3438093872715298e5318a1497ff1ac45ff4c738d9a48e43838a2293470fa44d14c6f8d8e0b02636cfff20920c3c7614c69804a024c9f24abd80aa2af475f4c6787fa4bfa632cad309962b72601c4f9180614744094c63971213245a64c6190a249da62ec99f2bbe2f9441a803a98b7259c195890098b330bc9944c578cea56ea20cc44708322f8262aca9109922a62629cb0b0c5e2c22628ca4705962812627cf87215e06ac7364c4588b248624afc45f08b242e20edc2bd1306257c48481da81772fac5608ff312fa3f147f38e39189228f47d580350276116430a80ba97572eac6228ed5061e4052625c18504fa061a566cacd1d5d006675280191f6131267f88e3909723f9a5d5cc45061a0c2c75e4b3b8342067c736493d927a3e840da920d1c552b367e2830f1f392b0e9ab861723f52afe5d58b8295672cec2658b8a8b5f2acc5668ac30b5e2afa01dc03b12bd311e385964e988b403c765831120ed2fae0258049008a392a13bd437046209dc93786fc963300945f5414d829a162a019c035007200cc6cf405fa93a017c58c49a586a61bf434189a494c348ac9a8464594c2191261ec199032e39b261acfc5043e3e72513c04b144d1f163e28e8d026a3a9a619cc330326063c7984c339efa06647794c3188b639a260fc04b008e3d525efcbdf28922e4a60ec75f2a792fde60a819d033e42ba57cca011d1606845fb4af1963a2be255ac5ed0c9a513a558c0910572030a530c0d51569191655a80d901a236ea30ecab1229e2b0430e86cd1b763f1478880d114c21914268409f813e2bc24f9c047008a000c4f94c1b806a00dc0198d9c8c3b3e8c7e58fbf1d6a0c3c30e4c199f6a3ef40d98f04982f009caba4c158ba63a12604c5df0ba64352603c583120930160709664980756348928361839e0d841834bfd97fa063c0ca8f6297fb3bfc0cd8f9097f73db47f88bdd834e3c420a6c5e5029a2f745fcc6cd15ed2fce1a28fae8107020c7d8403b97e6131456a8b4f152200ec57f4bf783363d42558d14f15823ee45588db297e7291459d8ad315fa00ec5474bed9c7e2fb478b4bf19eba06648584bed835e3f7a4d2c2c323410d1e22a8e8086873a3475581af1be50d061a0907f1e960d1481d434186863cec1a08f2a86870d0c1a390348aab26942aa4beb805205b25f4c6772c892f963a0836e821b04344274be18bde484a5efc63d28252f765008e288aaf05e40ba855695ef2bdc0c781951eb52f6e78286cd1e2d2f66a5586cd140239ea4e7c9cf15812b3e0238ace976738840cb8ef6975f237c1b84aed833e37fa4e7d13b229e273c57647a59c261e947a540d781ae118c5e74af79f1a066c77c4aeb808e2baa553c0d5154d267e40986c72af642d22aac555133e386c0d78ef095832bdc7574a3d947a2a9a2abc55715812ea677981951e6d03ee06a80fa955704e45554b279c261b3470c4a6594ca2ab40cf8f368f331dec3cc83ab0df92c7e10e82231f2928f606c8a3c963b089410e822315f64042006c0390f721f0c24b947d001a497a4dccfe50d9a135c7f040839b663edc7828fbf137238bc019813508be020a57ccafb15f12c6ea70802e956313040698ab092cf259c0f58b198be21bf258aca9909962a3a57dc213278626f257cc21f044e402a57bcea50d9a) (ReplayFast.packedGroup 6 0x2ccaf4879d0ec61d6c3b3803b004648bc3bd818d075e26e41f19483210a27943128601025255ec10689d30582093c4394129880604a449482f503c211aa139c015221e049c0598bb704e502ce04580b284e7443c093802305ca577c00a87670ed619bc3638c87245e599449c82e90eb61dec1a382731332124c4f1890918290d1e23895db210a49e4a75890113721c74937412987a2100c49482f525bd049e093812905ca1d8c8879665068e1d5c213d67713150d1e00a802305ca1d9c643910f12720ba4b32895f159909ce51e8418804f12c40138485251d049e09482e50ec6008c17295df0cf219f4337910f2cca20d4253933b139a049c2aa4129802a443c17287a30076008c56680b3004a23f2011d10f2cca008c311812911f605d425841298f3e008c9a982e502524b3400a879b0ece1dac3d18623221e48bc49c82e92cca00ec1a3817904e612c48a0926b058613e4107834115ba2b9c212c58f15ad0d1e49987eb066e0d1c96282f9094109ce00a910f12720ba401195e9245e1e7c9a982e502524b3418487970f361d9c3b587630f46188c3e2966500761dec1e081790962450420f967708e249ac44482c30c0213e437e834f041e0be4a5789bd084e21449d784ad0d1631cc53d412985ca1e8c00a80230f361d9c3b587630c4604a41f1910f12720ba4b32877b068e109443381ed04e617ac24e93a490cf0f8c5d58aa31526163c54c442590ce4e940f6842490cf1e6c3bd9677093a09cc212cc5507c6289c3668abc8253059c2e3402385ca1d8c3b58767221e59943cd87970f3e00543bd8023146e054447d855f24ca262c2d1915710ce04a42ff842525b20604258486782a2157c21582e5259a23ec887893905d259942588be9015605ec0c08867017a1552433c2bf2a52223a213c645084e219a51bc79f0f2e0b943b18c8700761dec0c285c7267623bca3c8554944f31646364023802a443c17289390076008c0a8855f24ca57a417487630f361e7c3bd8a3711de52042d192cd144e155251bc2e50f460aca011c015190e565400a879f190e443c0c280b3004651c42aa420da22e083419c4a27818231a405f49f3a0b63ecc0cd8f2e93b718ac9d981cf224901060208e56939f2be45f6499994f630624c5c6710d02129a499c33712660cca48fc683123d005600a80b10c45043637c86f70219262678b8ff9034e3dca311c62305c9257e99d814c91d31c943918b6a906f2a4454a9527152502ee4de8f3d0f8a2b0451e80bb158a559401a830d106d223e10683348f1f31b4188830d1ff9188e3d185938b262cc4ac78b2a8b27188c5c5859316ad188e2c6859116c100ee03480650abd005601d877b05ca1d6c3b1862302a223ec2af806908ea005435484ab0d02560c24284810b46455c0ee802e802b00ec00a910f12720b943c795df0c4605442af80690f46223c15588e901fa046ca8488fd915e0aca474c62302a20b9488780151272223c17381c12af64a8c01d878f2bbe507c474855f08ea1d9c27c88fb0d4622de2c58bfd15ee177ca2e488f80760054172862302a2157c03487a30ec61dac3bd8c7b1556168c44782b290cf2b1441bcac117b6011c68e42ab85560b9a3c7c6c705ce22a200ac03b0f3e1e6c88782e512721d243b3876b10ce19c437c86830d020004b3b8c7b26d24fbc941878f00720cdc0a8855f106e114425581c1002a003c9fe94072d1622dc47e8d7d1a8a33ec1a08227224d22de6638cf290cf443c31188fb163a188c0a8855f00d20b9449c910f11d21d8c3bd85a30f2e455c47d87a30ed600ec0e082b3116e219c0c448fd929a0fa4632486782ca15c44c486fc8c47443c01d8347abd2063201dc03b068e4a1c05881792d5518760ca8ce4868f00ec1a392872cee1a0437b8671221e15dcb3284ab05651546449818489eb33ec9ec8b14868f24e43cf803b0cf21a0c1ed88670f1e23bc2e340d781ae2f3c5008346898f011c513446baaf64f7a20ccac1139e14147f28fb70d9a3f82169c19b1d150a1e02580471e1d0a1699d855484eb2ff45fc8ba8807709d40bc803a813f11c420a94ae80770b9413a87630eb600ec14392d1013e03ee363877b0d5244b4ab9409f80760b943ad828704ea443c91781732cca032436387a107ca1d8c3bd86012af647ec9688247052a05dc0ac89390f461dac3b387490782096c47e86a3050a03ec13f82ab0d1255cc3118acf0aea28a41ed86fd13f20bac169841908d6141404f898a88d73d4c85f81b11ced10665e9894d162a187455f42d38f8a44ec2a884c71332125487940fb85ca1d9c351910f245e59941f2817302b21e8c3b1875b0ed60f0412d877b07b62bc427a80fb08d6106207dc03301921f144ed8c1f18fe0b4c07d880f1812257c3dc49db97a6253458a8abf05de1876387926915650a1e143910f05ca00ec13a87630eb6599441a910f0f420ebcb32928d0f4e49da143d10f176a24e417282e700761dec13a817702e61d8c3ad876b0ece1d24143879d075e1d5c92d88fd0d46100c19f83db050a2bc427a861d08d6111c4dcd50d182d187601987c50c8a3cf453283831046209c41287c10fd227cc0df912717b2257c6044285850a09c455d85752ae50a1e8878bb512720b94173803b0ef609d40bb81730ec61d6c3b587672bbe204c337867f14520a3414386a31576)) (q (ReplayFast.packedGroup 6 0x61407d86a904b6122c3bd86011632305c0b69573011a020405686ad0f36082c3ce8449063e205c34786d3113a1ebc62387830e122a4a18fcbeb137a219c18f836f28ce0cfc25088b7036a06846c489171c5922de45b829f033a4e146df48b79cfe3a2c6fe8c451cc112865f584a1116e067c53e8eab02763f0a45bce491ce639ac30a88bc894342ac7729083188a42da1b7c9bd10ce1f141b784a1190a0fcc45b44a194fa12840cf819b1c191286642903f116e07c445e40598ab62b0457b83c10f0e0f7c1f083d90f46135c2ad935f030a1ce43bc860102b213042ac8b1f09d61284ad48483180a1d7c2cc851d0a420bac257926f083e11c48bf8b6b15e64df4511938100af016402b83ed1625288ea1380571446588c46b88d3240243dc1d18a8921e227fa579cbff13e32bcc5d48bed13ce27c25d4cc5307e24f225b5c2eb07ca102486e8bff15e727ec4a186cf113a226c87b90e50746588c5894943a8ba2bcc62983a322e6236c49a8b9f172e250c50c4b1f8e7215643d38b19182e12bca57875f03c929b6536905e94eb013caee851b11cd29c63bd855b2bba146c3f3496992d20e8a536d5771f6929ae28b91010b9522de53a8a6d14e2161453544a1acae135a238cbe1116d0cc61f08330865f1de4250409f88e205442b393f315ee1d8c2d1832f064259b404f883e963b1de40a885670e7213e458ad67703ed2bee0e7823c95f3116492246518ca226dc4ee8589138d104e93c94970a7909ce2ac84b1228220d425684132aa652bc4a08bc108920b04139853c95ef1d9ca7c4083a29e020a578c62708912b360e78626958b2bec5784ac18f0a1d8c3d644058efe4b2a139c273080929f66db805d21e529deac48b6294eb29d42c0858f14ed29d653a858914f92afe14d8dcc947b4a243d449ab9bea393c1878e4090fb28345058581140d18862588a3d135604ec1a38a3d154e3e3485f8621218d17e643e85f8957b1d9c974421f963e3e4c10f8fb0856f0adc89e48f18cfa1a1c91488f0957735ec69c86cd1b092acea468184955b42bcae3905e954f2a9c6f384911bd52a9e24a8497217d2a0e5e0926f06d9299e7fc8fbd0d9a3fc216ecf651ee61b347b642db85ba0b6c03f4a659d0a39643668e8a94b73cdc7ad86cd1ec528f67638eef0d9a3baa51bd05b214a1b348504a2b8766101a514ca03141a160c5054a27944a51742c18b770c5e2de2512cb330c5e2cd2500c03524311e363c686d293f71a343498a0e926724cc0f643bb83a60eea070c0e124b511e623c93b10c99274e5ef8023804656124c4cbfd1311273e7438f5d03463e3a4e6c95f1505219e4338a6692bf2ab48cc8f3692532ea4ab7478f8f1e31b2302c1c90c0a1a223ccc5712a5d188e26484cd26110a3633f866f051a1e6419545af8c46132c2d740cd81a603640668d8e854b0fcc152490980ea0e4a47ed4810aa923ee09c8bce916f316ca57488f96c216145aa4889979a2e2a3c7c78f1d820c2c75b436786ce32e2433c0d514491fae3f58186851f1aa414747eb830a02c41f1475b8d52092414643b5876a1d6c0c88a2a8eb7388c0c78e128eaf0dc477c8e23035e3e1a1b8c75706e2384a3abc1a903463d2a1e4ca0d07922a6238ec23324dd188e5478b3315fa0ea450145af97062a6450683a9160d13e638984a187be23da24ece37176606440c78e0e850b0a140c2449b890a3ee211ac23524dd12164f18c072cb911ae33e80e511d90ed67888e3903463db21b8c1a51cd90d1e52d8b2909922cc2169c199033a382a15ad561144a0282139c6fb06e107862c7959a82533f6478881a51ed9049e7da81a51ec9035e4f192390b0a597205dc4951b4902ce5448a9315020c54550402394020b4c70c40158166520488780b311f60b943d19665002a05d42588592802b24e488780b305ca1d9cb32801505d2008c05d933b02f6053205dc0bb1272443c059815111f60b943b587672cca0054174802301ae0704060957b057212c413a8f672ade2fec5ed86cd17e6319206bc939221e02cc0a882e50ece599400a82e9004607040a640bb927200ec88780b302a201fc93288fb05ca1d8c3ad87672cca008c3d0866f0d8e182406081c1116d02ce17287630f461dac3ad8767221e599400a893905d200ec011877b024e02cc094879d2bd22edc0f0933b02f2022c05d82731372520c1a393fd056a180424e816d13f6240c5788ebb10ce131c06b434793722ebc106c403041a0b0412788ae84e71dec00a8023221e24e4174966505ca1d9c3ad876b0f46049c05981290f3a57a45db81e1267605e405d8763007614fc3f78c6710f60ffc47a83b50936083c24e8a29137a2bac9d281ed1d7616bc06bcaa70f8a177c06b40bba89e28f420c849d24d60ad405d41e1a21e049c09495e901660b943b187a30eb61d9cb3280150076008c3bd81e10319083620182c113a61a0c30041e1875e0f8c25889b92cee11c42188601004e22c2094c0b305ca1d6c8879665127200ec01187a10cde19f4094814b297601fa094c015221e599409380b305ca1d6c01187a10252204c51486c70ed61d9c49c82e906de083c917820d02f202ec0f0834117ee2b72106d10f00460b943ad87a12cca20d405941e1939e1b344cc41298cfa19bc0b889cd095502ce0938bb7002a443c49c82e905ca1dac3d1812704e6) (ReplayFast.packedGroup 6 0x8362f685eb0c9a2ad455d8bdf0c390236003808d0efa13ac51687ab0e7e53043f088a70b8651ec33e9159115e48ac560816102ce203441f83610419076e5f689e71b310236003929d000e1eac1da947b0e7e1dec516838315821eb447b83d907c21e1c1d88179245e180458c8c170f4e55cc04684ad0f361b1c842954d073211e41fd851b02960d940ed8bf709350fee242899887631eb43c38a2d0f561dec56088f7030a0fec99d855502960e64a7c83b10b4216ac5a143b5800e1eac39f877b145a0e0c3cf879d15821eb447b83d90f0e55cc0c2840926760ed42c58c630bbe5982204c73f0ef62b0a16ec2dd14ce1b345ee43fba8f61decb01879b14c215521d8caad14ce064c2ef8f8c8707001cb3340ab91de0aca037c0ab00dd041e37d8106865b4cdcab242ab859223c2069c0d3065908ae11582aa827304e429b40a781a2029a1b8c1590bc90dbe34a870686c71a4c43f42b78d1e452a049c093056d0d0633c891e828304e40a04215842a53b2190c4812c610c7e1198920802f013400b43078c26596215ac9750ac909ce34f8668847b1c6494f420b8e024c920b5c3fb02d507f635c8440839f1df446641bf8efe22120b6c74311c1053635488c082431a1c44540ef97ea13145e8409789d61df42bb88af2a1a19f440681cf15e21bca047ce531c0e069470e4031a70200c470381991c5d01661f88968800f1dac02c8177011e1ea400384eb0b8615e2003c059011e001c4e58181013e112a047c05913961ce427c87a302ee470c37b85ed0bde15641ef8083a2ca172c21e400789ae01640c0848b00b205f4560855b15ee05dc2ac8749163a2c543d4877b2bf6168c04f8309064229c428f8c0510ce008c494858b1e7a1274112845f027e001c0f0895a80b3020c0bc808f22b2025c15980970f52156c57b808302fe0164047933b01de146c0a640ef80b2109c04b87a913962b042ad8af7011e020c0bf80ef14e206fc3f540efa67605343d44097810605fc077851b012d03be07787870f46156c57b808302fe0164047915915824cec090816d15760ad400e416d8f46272c2ad873926ae57740df83650c2e0af402b9289090a29b2090d33b0a4a036c4e5855b15ee1ce421386fd26ae57740df836306ca203431482bd10a2318405586c92c0903be041817f012f023c2ad8af700b24cec13a858a811f020c0bf808f02f21ea4048d33b0a421e7c2aa408f80b2272c560808302fe1e8c04881792676036c29085170afa470c047848711ce238c203855481231e8c2e540838122020c04b809989d61ce4a8686590aee23ac2bc80990d021df42ad855915ee2b043d48601080a239c60195810a61025e04180910b861ea2041c0970e260244275877d00b21ce42ad855915ee1e8c06d80830aee543433e8681013223ac47386fd0c0210143798307159a48b2041c55b15ee016404b81730c8a1e8c06d81590e260244275877d01061ce42ac850707821474290857311c64a241ef816511de1bf417580ef249a48bc938807524de45fcaed8419083a21cc47381cf14560d1c5f88341128647fc57440ef8e261df494488e302c21914077807f02da0d1c090416d8e261df447786fd25121b8420e896715f621ca090c213098e1f143a48471067e23fc01a81211fe63c447f380f315f10486263816d006a458c1c188210fb604847ae84591ea905b672f81971e75025e389809109d61df404180590e72156c2be91c30af21a1c33e8489090e170c28e852101b62bdc4738625030a0704a4688c700ea101c85a8057068e0dc47c34091810602441ec82b28123020c159820b00b2272c560855b15ee020c39c85590f461e1c06d85cb07be025c0b98b19182e55340f581fd0a36040c0b6809101de0dbc03f8abb06ca08f20fecb1903d6305c21686450b96036c20c81fd012205b427686010a7a17b422441fd81de01fc0fe849312be008c53286cd167507f620481fd080d025e3d185cb01b6272c2ad8af70e7215645598185038201d404b852504e60c7c310836f97ce0b7e16f89c8863f450c21a95dd150645fa139c4070ff2217c30b40978b961ce42ac84130dc209cc2e58347012d0ad616f8be6812f313c04b837103663be2139c409080e148c1a38a27139d082e04183e10565020e02c80832baa57ec35287a8837f4bacaee4083810603ee07d8b5516ae16145b040fb83c2587a04bca5b14ca068c7c640838ab6025c0b9948d00b212c48a086730ab2009c41a84270e721e8c38986a507be0f841ec85cb15ee12b424094af01062f04139953b00ae2ab462785d117cd025e02c86730ab2009c41a8427012e02840c240ad8ba62f9a050c73915821ea4300816d075e0ec428f95de812f016439c87130d4a12b41ec87a7030901662ac8c3700b1020e2ad8a7480b30164b3b808183ee135a02cc4d700b21ea43bd855b26be061456087392bf602041ea83b1075e101428f851b25a2301406b89988103156c9af818515821ce402c87a90ef61804afd816d0122219c040848b15ee13042ac87490ebe02b41f1830914e21f140418f3d139a088c1c28823104a1f043f482b5014206fc56585d31b59020e56087a907c629c439c877b0c0205b404b8091182e156c57b85590a2e1e7c3cd834f058652bc06b886714f6020a056c18515821ea43bd860102da02441e083db0f52))) (q (q (ReplayFast.packedGroup 6 0x1774859446b960a160c57e444b952e160c547443d85de016217ad24705a30bd41c492d90e764b7a04fc7a905e6027c1688b5285e71d2c3d542d18d4a1634596409f8f561ea49e687490e961a2c35386a5013e15242a285411602253c595894b16ba2d8c5ac8a0707e21ac4af084cb0e561f3446b88d51526224440e936f0da618b4317864105a20b2c9ad89d915ae047c179409f8f521d2c35286a7279a5a6439585a5013e11047fa88d908321ec42f1843d07e23f6c203838705ea0e2496c873b089651a496f443d9fa211ac7f18435086600ac21e446ba81e12441e18a0288b3163459e409f8f521d2c33a872b0b4a110446b8891299a1ea43a586a50d4e1a2c33b866f279a1de40b285cd2a1a428c21985df06e2430c0fd809f1bde1ac43698497145d112e39d934e888346d49768790887b01dc03d811b10c1109e2a3854116bd1066580858d15f9104e0778c4c876b281c1e38b00876343dc3d7869a81930e440644371876a0ec21a0c37106810dae1b585dd0bbe427a204c249005d0fee0cb8f4c87630ec431a8ff4876b173c2e985d11fdd0ec62ee85df21a10e0e41c925086e3173c2e98fd086d73f442ed8fce86833f4c2ee90a2867b2e2c58383c5153109de13b8ba0865f2f542618c0085c7089410e82171ff50b6e16d8299053e363216dcabf1b250ac60008497092231c2157c2af1826160c5df42af8b0216345e542a98002107c05881f684ef47445ae41fb81ce0daa06acb19182e040c58d40cf81aa033c6ec41e183f60b0204cc00108be114c6ba40978ab202649f98277012e1f840f0427f936e2744211899684ef02644778096813f2d745c88423166d025e04b800707820f643d1809e841b16042c68bc883c3470c477817900c6036c0fb84d8812f026434080970ab2530404080db11dd04068b994ce812f001c04b40a183c2223a04cc099000e2e1a04cc0a10f46001c04c81e116b9026605085c3013103dea728a0a81bf2f1c2118c3e81930e3c03f40ad82b231da050c007014203241ec80ac8193028400383c1158259b451e8ba5161a2e1c3b68a13153e2cdc5a583f100c102b65d18b870b222cda050c7390e92001c56087670f5259b419783d907c21a9405084eb2cae28ec24185210a3a05e469f95d5098e1d7c106917f18362e945868a13153e2d2c5c883f10f9a57ba050c0070782027e5bd8ba50cc62c3204bcba316ba163c2c48c388107232c19e918280c31af434e824329ca225c8b986d9247d001e0308007012e4a1c04187a306e1020e0308097250e001c1b880610ed615640038097250e0b8414a87310c9e1a0433882b10002107c25396710bda17bc224808301ca060456383471afa34946a28d112d8632c407b85f50a31020e03085ef0bda156404b8007250e193c1ef86810dde1bdc04f81770202020a04fc061012e1dac003928705c20f7c1ec86810ce20ac4000841f094e59c404f817309ea028429092412d16101c1a040a18d0219c4000841f094e476c1a380ad1af5027e3278550812f018415886810ce2000420f84a70f52530415940919a0e2e32030c00701220f843c3877905c2018406f922b05510186003809107c2193c4498060811b0ed42564061800e02441f083710f46193c57b87870ef21ce427c871305c20f7c1ec82b1078201842cc85170a42147428f85cb04ee4df4175917f17fe02340ac81790ae6575415389f101de0164171408d8b960614535846b2999018604882b1000e0f841b887a301b6193c57b87870ef21ce4389855905c20f64030808d0c02027c20986e1012e55cc3628a270045025e04b95a8813f595c1d89572811b0d84030c0910562001c1f083710f46036c3b5864f15ee1de439c84f90e26156417083df07b20b241e0851b0a4a528404f82770dfa4df48bf82eb012e2ffc4fd827f02b205e44dc808d210a0d1c60d80c90da622740508c3500c102865fb8b3b01420674742427f84fe0abc49e8c54855f0abc16d819d07050b6e8c88f8a855f17645f3427f84fe313c59d81ad1ed909fe8578ff103263e32050d0f707462c5c59285871645027e2938ac28123001c04884eb15821ea43d6883f0e7e170c3f0857f0ab2156cb1791db125e19f424383e32bbe237c16d840281230acc04895fb0f5102460038a87056209fc3d4877b0d8e027c05082af01220612157c27f0f521b1c15780a18f5a15643d4877b056205e401380a0813f060404f84b0855f001c13f87a90d8e1eb4aef82af150e0fea13fc2b1000e20e430182e11126159c13f927704fa0f6c1ea87390d0a19f424084b12aa61c54ab988f718950fee3d486c70e7e2b041fd87a10a4215521fdc79f08120d821b8c64f28f6472c2b340ef86e203bc2648bb0876b1204ad143b18cfa19bcaff43838326389a158cc29000d0a9e15382b10d110dc626580ee811f2a340474365ac822e22030ceaf1f8a3f9c6248fe1027601821b0c3710b1624ec0cd8aec841b1df4ad4834f24dd018602580608103000420f8c37010105460a88566811b05e460b95a2800f001ca3d808d0f5617b42f5864d0dde19e4af4820d0f42599c2908ab517be358c0cc8cd2841b023437b85eb0dde001c51687ad07c20f64a3d87ab0bda19341f2879f2a7208340bc8b152cca2f7c2d78d7c841b51ecaf48001083e083423a84e10ace4e8c0a581510219) (ReplayFast.packedGroup 6 0x2aa073c5dd1b05016e0c3805b0ed2000420f85eb0be2063c943831f01ce2074b528b5881cf000420f85eb002217741e68cb319c6360c689850501ea5adc2fa80e6831f016c8e180a081cf26ec3a7405b90fe20843a48851030e061402d86710dd24a241b987490002107c37786790d06063c41286412452039c9d1810d010e585a073c6ef0cf21bdc34186f50dd216bc198838b10460b0202dc0e723860044000841f0bda0acc45e8651274604340a4808703b2135402d800100720de41b3931909fe4582412c825000121463a48851000121fe9f4887e911313fc2828cb2910b00042f5827f11de19c40bc88818e960aca43fc001083e262c436c5eb08d5217e000841f0ce217c411992c288a700042f589951366108c4e2436788a60002078c389022e03c495e836689a3003c000841f1ab232a46848cc509ea0884268485199fa327c6068cd4906b1be419d86830ce20a2c99548259a6a5a8c652482386ae2692410d44528992076000841f27e908ee3af823a902f01a403184e0901b502c5c447f992d626043188970827f01a40339334826704cc6778135197504ce099813f19851fce3a091508bc3012c0238c1f050e17847ab47eb87d22b8a3f4c77d225d1f8e4548289155645f40f447db98f21a22093cc33024e3c123e9ce7313ce3f7a3e7c6ed27823ea2229c45308ba35c23e6d17f24860794016842c88c7118c2308a30843b088c10e900c8f93001c00a47a7839246040f6429f853e1e9a3e2cec520960c3c80041cd839a575a107c2112c8e083a310d0a5203242644b08950853f0a6414f4143a072414c14d8e62828305040a1445b94c62e820c7c27d1102063cad942798baa3eea0a1c9f50c4204dc746413b827609e4869845f217904ee230845a827304e40a1813a896f00d401b8eb8827704ec7e344b3896e12cc72a413b827604fc758445b88b6118c86247b18f6241cc10b90468f63086c112902e84f3117423290c0845709e411581d0808b011c0228e0a853f0a7c72347af8f6241e2209d2870f5d03be07784128987130c1a38b868f633b5c18790168f5f092c35388a915561a22286d0a30a1a3d1a3d3d02d1ca11e6603a892c8f2304f474942918d520a423c1c2170fe51d0e84485cf210d09a60ea869904d10a8e39782a28cbb45e432e87c88c970fbc08095788bf34dfc418450facba2dea215c7150c9610aa284c5090a1e3d122dac68d0bf1139e27484e716a516c61658a4883ff07fc2da85b116811cce54b8adb06fa2df2398c6c52b891c2e5a9914d16dd0c5656d8b55062a2df2383c2cb14951bce31e8c748dc31a7c38c89a68d931ddc1778711264d1a6e84e909b0a163d0200dc2ef00351a5621d856c8d0b1b14101862a8bff081c2ff461b8e121c2c549456d8e5e17fc30d92cc86930d242b646738c7a4202071c489090e038c01743d38d220f4a0fec43b03f919ae177870506931ddc1a446698e6e1c549ba46598e660bc4455464193c62e1a31ac92720f5189614f82a120610bf617e939e8b17162c26b44d98b9e1362310c14113ea3ac230ec58d0b062d52261c3470985120638b84812775130e5a584c3166d095e12b809a8c2f21b42be45fb88224d7a085c10b0f3117be499831b03d917965ef8b91280a2e822d7d6c7082224242704559899215622c5cc1d225a181a2c4c07b269515fea9e96a7031f08e43b74129831e04a21dac3b516c1147e28f8f6f1fb60694789454b8a9615fc7a681a31cdd15fe0d281a91c291596335824727c5154637486ef0edd05763e787e302b9146e28d85511fb5156e23792788ab32cfc2a08b408aa3146c7b781a91c75152e7128f89035e3bea2a4c0eb223112165e084848a8b39c47c581a31e9d14de29b89c10a6e16344d0453da16240748478de312a6429a29bc58f0b22264a298c137027a3a52293c5df033a3a0a20ec41d2b7d14961f88afc8a431d743b281492909063e2908193031e3d2a290cf8703323be207fd5ad01fe4ea228fd2b31351146e28d8f89032239ba28dc193033a389228cc5dd1b01145e6df89f71b2d13e650f8955147113d684b84ff0a023b4a252c4a521510b5e9e6849905ad11e623c9017128e4162249c32f0926177c2ed8e3b05363eb226cd0710bba3ef2250c0f30e9d044e3e98112893b1a94aea432f95160cbc7dc449b8906135a24bc5fb09ad124e4be8a8b0bba410c14d8e82865f176c7dd422f845e588a077c0ef065d0b6610382d883c307842ed85dd1fb112160e482c089031c5c9b8447988f2375c132900688f3098c12f8dc8883b06640ce8e1485eb11bc234841c83c342b42ef8fda813f093c0f04091813e0bd404886e90ce21e24444447185520aca235cb8316ae108c59842f581221ba433887890142027e47780918f52027c0488b7516ae597c648874a812321ec04f87a9279a11ac1cc874b0d4a2d9c5838b8d170e2e0c5ab8b31141a1394395870d084611c454c8479230a0bd404844798e1a179c3bb88d711aa480445591c105e218b49ad8adc88e3179c3bb82ef2aae43c2235d60f0e260e6204fc7a9013e11ac35282f288d7172426b837088831a9c179409f90f6027a213c42716a6152c5b7409f8f524f3417986a70d4a027c53b844108972d942c18b2c888317243d589450e56110446990f7145211ac4a283f122de112c17a84071fba)) (q (ReplayFast.packedGroup 6 0x146c451851e80771b8c01d413f833a3ce209ace5d1c920d147064133817e0d8208bc1172ace067c0cd8e14822f4a5c7fa401b8bd218dc00d410d93120d84a10892904ea0b72083ceeb0a0642fa078c7071411039e0008369080d037e35f864a818f14fc26c40b78c2e231201cc6f10071003e09a800e814b169c95440a38de2041a050c67b0519021e267862281031c141394043806e24fa01dc72f0a2900e6279816a802305c42ab400f84320e02002c4570aa50006002800f00d201942b3800f0086000420f86810bd619c437480810f125a040be8173095e00448e180a504fe160c4da400f91de003c02180050002107c33886e90072262c04387892d021eac15887c906ca08345de403980864d84007c0a10022010c000841f0d0219c4007803b01025a0401c403b816e360c6be85db0075028647780430002107c14b4043800a000420f85eb0bda17c4021806700a2014c09f80a12d8234044ea89e12812079c94389e90b220aa44cd40a1808600142f585ed0ff20014021813f009e013466981971931010e0028001083e17ac33885f1014602844c584750552054402192ad0ace327c06392c302ae141468089e528124f6455b40438142000420f93a30552028c4c5847503ee122c00286710be21ba406f92ad0ace18b496181570296279408688f502f21e24653932b0085037e0028001255a159c063814b196e334c0cd87811b0a4fbc6ba40a181be00142f585ed0141037e051800528f64ab40638d0101be2ed46be40df800a000424885df06c9031e0028d4081470014000841f0bd619c42f686e9018e203405181f701be163c2c0801127ae470c07381810f11039e00285eb0bda310c45e86311881037e00780c6814700142f685eb018e028640680a10b1a160c06f88ef181e18c460840a1800217ac2f680a10b02037c47780a281bf001447782ae818f02dc68080e7007502de0029694814b014c0278005027e0ab422980a500a217b44ce899b0142150c98c40ab89222caa051c0df0c622f12050c0050bd617b45dc409988ee0b82040c0050f5900ee0028398801f00142f585ed177600142f585ed1841001601d800526c2003a021c0010bd6031ca008ca88077001400780eb0076103c2a8403b801e1524002400f801e000420f898b0101003e0078097190e0012007c0050002107c3408671001e05fc01cc4af09ad007603d8892801f00140be8001083e262c00782b1165600464448000801f05fc002c0050142018cb32801101561be400e80b7066a59bc12d85eb0be24c3c00287670142014401d80530132000401c8043009e003c09987b70f82013414e80a305624b544cb85df18e102de00e8011015600143b380a100a200ec0298099000200e4021804f001e04cc3db87d126d602da063c0011a1217d46ac40b7a3ea014c028804f0df217ac2f68d3d0672329c485891b123a0b1465f8d4d1ab2243465b40a1800a0044614801d0ce21d2c043c8ef0002107c4c582b2807700ec113821b1a3500ee6a682191a51004600e86f9010e02ac0088337066a000420f85eb0be20aa49d1811703ce019c4274011810e17ac2f880a10022021c000841f03ee1a0c338801d051605d48e1874b0075004604385eb0be20044050c2a903d5004600e86710e9602ac000841f0dd200143b38ac50d060a2c00085eb194e24544898aa315362a4c4798c2f11de10846788ca901420042055c76b000900ee050803a810f0074040c6710e96164a01dc5eb15322e2c5c192091419007600e8005012e000420f86810ce200ec0fb93ab04fa24e4174403b800a025c00e910f127200ec055928705d1007600e8005012e021a00ec005012e007423a855f029600ec88780811769021e00e847525750206000841f03ee05e49d1810c803b0014000841f0bd617b44c58081003a06041588b371662513c51293fe803b000420f898b012e17ac01d801d056211ac59588ef00b71604597401d812e24e43b58001083e262c33885f102f2470c15992870f464b0c00e85c500b502063b380048023000401c801111f5016e37c8339000217aca0781ff196900160028551047621fa006d4f326550016000841f0d0219c4002800d02ee1d2c0ba84af0b25003602d8001083e1a0433884af09ae003202dc00503021a0c37c83bd001a0b040788005283a1da402d86710e964caa02dc0010bd633c46ab8d091ab213fc2ee945e802f2c1c50683c7171500360028001083e17ac338800d02ee262c9f4874b031d0036000841f0d0219c400684ab27d20ac4598400d800a000420f86711316470c0c08880800b0004410887f00b61da40408cfd193e2074680845d000a0514043801718be33a463e941b0436031c0064005800233f422e8749016e32ec002855319f1020602d887f104207640c68671104221fc02d81d90e961da4040885f0552221429b88ef08e1020643f8081046e56cc160c2a909ad020643f805b104207640a280b7000a0d9c3b484d1010219c43a58834810323cc034808083b300443b480010072107c33c86810d0619c40bc84af03b24a1c3d196a7102e1d3447782c101ce5adc2468331016e537c0438017057e506c02b87b718d6308c8f543318b36172428c42c18002107c3408671095e21b20ecc1790002107c3408671095e076429b80aa83b300042f5818f84fe) (q (ReplayFast.packedGroup 6 0x16762c68b3680fb01f43af808c85af02c41f091ad05ae1d7c8a0411b831e046a2cdc67f0f3a45522c5d1bf0c1a3eea2afc5a116a9155e7af8f4c819f033c7de80d11b7d0bee1728370829f063c0a7401f803e0bea148c01f0521048e00f8122803b007c00e40d5803e0352126c01f0499101600f8404816f007c05b40c9803e0322048c01f01210c6e00f831a853b007c14e4553803e23922a8c01f11c5150e00f881a8a7f007c46f4535803e2372283c01f11a1073e00f81ce869b007c1a6414d803e0532276c01f116100e600f80388973007c45741e3803e078a253c01f10f50fce00f8872860f007c8dd42e9803e21a2155c01f09d909e600f885a8337007c429402f803e00ba03fc01f00fd04d64ef906a81b7277c8364069884e045a033c48302ad01967de82791f71018e0cd8e3480a31ac43c6404f8d1a582a026d29b0b95007e031801f00d2137a00fc0db00a21e7c00f85c312f200544b2806500c607040f0804d009e0c1c010c5db0839007e010801e80a702e41f98134804325742c28964803f014c4c38051003e3a243a489790f3e0e644c88306803f1d243d586a512f21d24ade84b9003e019c031802100d2023421880b1094e0ba4155839900ca018c0e0832e80a7014c02880db0f3e1e8c5c48ba1060e13244d7405380a227ac4ee87a90f3e014a183c06500c6013402781c1092d014e0328063009a013c0e089b10992125a00fc373003e019c38c94512a6d01464a480db00a20c1c02685ab00a63a14264897880a70134029804f03be019403181970c850c1eade8053009a013c4e389d50fc2270c21d85bd03be39fc08f80b9125655ec483405180a216744b2405181b656f4183806500a601344b285072196154426490c70b022bdc4df80510a85141e18380db0a0e014c027853f0a6a255a283c965009a014c02781df0a0e154426480150dae431a2a8c9650b0a27aa29bc3f12bdd12d635095d4860f14dc183405180a2013430a8e4d096a41122a1c053009a433c74584b521a912e603280690acd0c1e026805300ca018c028806700d225944a4898f2b7a1e8c51a8971130225e431b84c9060e432425c8e868a6f1e2c06d45218a4241a2295c6b32a6114960c493770319148672c84b520d9146639e89da8a2b41bc83985d520e91436286906c818f031c83885d31f7514362e7906a8a132b4c2c68ad684f3176413c42fb8e2e0bec0a845058d5209240ab44d5952a2b641be8b6e897b1c44ae4433d867a4cac1e089870522135c25e4107869643441cf949722ca041a262d22307da212487b9174897b4cac946859287df1acc23e84c509790f162e086bd01720fba19ec4d5078a0cf42c78b0089b323f40c344d5867a2a8c2c78a9289a31cf4342920f08050a46946950b08de02c43af93d10fb20a42255c5251679125e5578c3d0f4912462348c36891b061ca44818a89033ed472981911ef911de1b382c5017d11d6261875688e30fa45864429960e198c5c641f7a5264c1c39f81f682db10042ff41238e8e1b6c10390dd0d8a4414129844502da237c09192f285cf040c9494293861a0a4c48642a78a022d5a0efc71b1c2d03a65f785bd185900761ea80e9049622840ef86a9235e0a9c00e80b107aa475c0c6401d8162063400e808c854f0f548d7824b1142077c0588121023651ac03d93d1096103a60748121860a057c92a40e981620f541259333024222848d782310d521dfc17390eb054e03a2173c0b107aa092c9998121114246bc11886a90efe058c173802f054e10a47fb84ab0dda125a173c15f01d3048441c82e7023603a49d5818308522bba06ad16501aa0612210c0131dce140c86543f787ee1082235d1df0af102ee05d8f4287df12f442692e485a31ce414b42a390d60476596811d16562cc42728ad3166e1ac42a085be823b2cb42358b3716562bf4395811d07de291459885a5236a150446a8859221a10dc86e8b2905462cd208ecb310e261cac2d2962311aa234c42c90f70a76047494482d114060f7c23842d18e264a249e68a0305a211c6a728a8e88d711ac5978b310b022caa235c8c70cee1d321b3d27f06cd006e391801a88bb179c31e866c88a7357c3cf8d7e88130754379423d83a608f2126c24d08110916640824488430fa4589436d8dda0db21bcc93706f10c5618a8b0480c30f0c030440f87a21fba1fcc3f91499101639c84ed04e90f36348869d14250ef634d85090a19028605088a88703047c57341fd8e5e07f21bcd64316e5000600087e886d300043d3436780021f6a1b2c0010bdd0d7e000858a86b70004290432380020c8a1aac001090109be000826e869f00049d440ff800203fa06ac00101a90a9e00082a683f700040fd433580021012198c001290909b6000826c863b00043024271800209c218dc0010d810b76000834e858b000452e42c18002261215dc00111d90ad600085a2856300041aa42af80020ad2135c00104d50ab6000883e855300041af429d8002239a14bc0012b510a3600095dc85170004ab9427f800244b213ec001057509d600087ec84e70004300423b8002528211bc0010635089e000835a8433000418e420d8002454a0ffc0010a5507de000935683cf000453f41d980021f9a0cfc00125d5063e000915682d700048af415780021a220a8c0010df9052e44e86d2828b) (ReplayFast.packedGroup 6 0x17d42c4939308e62f7ca618f60828b0d9c26281450582152a262c1650ae2176412c443fa74e55ec0b98179249a0dc403485890a410a7e177829e827f04fc7838e31035e3f0a13bc3a70cd6141c41741079d121c143a483090b462d745bd805b0aa2565c5098277161a0f0c3bb82ef087e0b945b687250b4e13942628a5316da2d2c0838b990dc217d2262c3ed08a61b2221fd5fb0b864564b0c8b37169605642628a5281db03b49e993cd087e45fa2fac5f52af518c62a68b808c57093cb1646218b0209022cfc62b16ee2df42cf873315b61c9c31881d50d321d4cacb8b548b3f2ddc5be862116f618c42cf8a4c8c6330945bd46218d322dd43108b7b2102210444f914b1685188631686310c4118ae02d8a0a88e711cc408462797022ddc54b8b0514162dec597848fa2de123c418462594262c340308b4a80cf1de435280668c4701cc1cd91bc8c43148c5bc403f900a096c1e08a5508b600fc5c9823d8d260f044028891047a099a290d2f129020612259c521008312cc0204617925249344e6427da59e09f4157853f0562518c979953506e90abe281816b055e094c0174615834a0e9a283c72509d2564c28340d1825604b403c802b00520824068460587da2b4229ac8412101042637d82ff021214d22f9c73f2a1a104a14fc86309d2141c33387be82870a7c0a144d9aafe13622f7ca9d106e2a7a28cc5f30a310c660ce81931c3904fe55c8197027d09a67bc904f034e3cb203fc07f0726114418485ee821f1c5c18c8150806f0a6c01b40db81b63ef204ec2430c7a0bbc1e186730c0a075c4438159021e201c0c5809d04d103f607e82188c0b0bbc339824307862172247c8052402179c12183c321e2420491382690d96123ca684601899625ea2ffc489005d17d639e877b0802437410385232a4a2bd40fa936702d652e21c0c38116e117ce3128e4d053239622f8c39102321fba2f7c047006a34722f6c55116e9067e01c819e858b1e7ca6694a48587176c153427d84a60b1413e82c28a070bfcb1943fb9d3e3e042818f7e8797111c1de83b910862f8a183d3b50fc5077e0ef91af00b65574159428f82a6212a0efc1710495001614781df1dce432c24a80051bd10a3e7758f5b21a20014863424b84960c1c14784a705650aee1fd8fda84370aec29241f3a5620f2a0e2c21b038a07ca2f5c57107e64a142ecc2ff02a1175684885011da116ce7a48e69032e3f522b2c8191e99149e29b90f92c6d0346315949b0c4d032e06880cb1b9d034672880d11b21146681f905f053639c224fc77d0b6511063bb865888271df422043b981e22db21b6c6c30a310c76239849e83ef1dec0fb43078efe104a0a6c14d003908ae1448620810f012c04340e581ca08aa15ac26b0ac90ab62ee852684430c740f6420d8ec60ad20a3c1470419085617383b9060a4a4a0fac6e706d90416092812b09de04141564049830a0c9c0c44037838a00dc10b80490196088431c880f0c7e1fc43fd82150c6607d2110c22101960a6c31c82d4847308e4183454593ae3aaa152c545054a06ac0d38e0c854b387c0d88ef4823f1ac43598b5080770a9408f85bd087600ea2e9c739012e57f42d9c4eb271e0ac429c45638a02158a2d8c4f3005d01861f880608847108c59645a58f7e22cc381459f8ce6210444f83628a9b569c5b145078b661f920f9c1f30ffa153222ed0530f3e416a120cb5d00b6090432f8b58848309045ab42c78b62281a120c2c716aa2d8c3d18a07167e2d7c38085f32c021a343ba84c90d6611fc22e85b50482075439095f515250b1e5aa8b5710d6141c503862f16b62d542cf868d058e235c2e985a4858f15749708ad7058e29222e9c6a50e6e18b43588779109a22442e982cb0d9a292412886c524e2055c21b881f167d174e2958b3e8b3b1c4c1ec94f28a0f167c3468809113e226c42090e5236a588caf0871f07ca16742838b528b3b281c8408a92820345bc1f881008acf1604580446d8b1a2c02220c4eb2c5e007a1f0c54116010f5e2c181e98b0e2d5a0dbc8471615041e27285e90e5e215a03ec6e7297d016e353837300b6007422087a3073201f439e86c328a2534c1ff93fb011a464c8ad846d2b1901f622083e10f460e6402d92a5003a1674353877928a2534c1eb879f07fe02342099221288201f48fb946708220dc2046c603107233d4449856706e101f632689d280b711043d1839900fa2c04083858d15fa016c046407d87c251443d183990b3a01f40838b5516b22d7c5498291167e2cac1fa956d036e2d4c44f8a4911065864a7e8ad6820f1e8c1cc859d0ba607a4264810683d30f845a182911651041e1f0859d0f465144b0781e90ba61bfc359810716ee309459785b52bca0232083c3e128a21e8c1cc859d05222ccc26b85ab0c7a0fd459685c3020e43549568abc8ba71e8c31d41e987322df4148858d167101f603e87a30b020e6202dc569048e51441f087a30732016c05895f30ba64cca03ec56928a20f8435385d5165602c404695f32bc601f42e981e88bab1e8c2c183988ba72c640c48d2d0315172635984c90b690b5e2c082d68b8b0fc449a459d8b3a2e1a2d2cb5505af160c595411182223d32151c2a3167902369e780b10d4e0b5c3018607011916761f0859d2b3e168c1488b7a8b3b16745ae444187c211022d1c58116b9))))) (q (q (q (ReplayFast.packedGroup 6 0x234b1594b300b62e241848093279a05cc32a85810f9a4e9c5be4093811a4a74b1594b300b6000450a8b8906122e4c0f6865303aa179481485cf204d02360008b89011a024cb2b809c812700045c4808d018e016c50a8551161e0f0c0498b5f05ca16341a08b390f0e05e487a409380022dbc02d8a15011a154458783c31712031c20f80932a1a49d48428340818f4e9c04ecb390b1a2d7a049c001169a016c50a808d0aa22c3c12183c305de2e241848159074e20c48b992011122236c8788b930b762e9c5d086930f921acc8a5823d06e200fc31682c90ebe53a4363848522fd02360008b7d000201f65c4806f8b022d7a010c4970042078202ac0f7160900063a480010731006e261849680033a24083800100aa170c037801b00fa53ca00dce89020e000402a801b00de0c243e483d90f0a1a942e181bb0e7e1de43cd879f0516023406a933b0bba146a046c1bb0bba147a037ce89020e000402a805b0b86166403780818c3a2cba02ac01b037600040838e890e920c243bc80552bf6135c02d94c106e219d433e87c928f6086a02ace8900021cfc083805b010202343a48309072a0154968824105c216043998b430b56413a046c08100023a24083805b0e7e0154968808d048101563828749062a168402a40819d12041c02d801b0e9255ec04082c7011b1604b2e408180b655ec17081bb018e599c554401b9d12000408383090036023404080930b562d0cafd8b290133163459f40938e92024c04e873300b655ec04c965d1f790276afd84d709863fc2049c7492966016cafb929d012657ec1cf84d709864564173906d2c3207d2049c7490e662d54abd95972cba41c2040c1070ad21684040408d8002041c74485990b86020474481070002016c2e185990e7e1d24184808c80373a24000873f0e92041c184805b003616642e18081011b2d542cf8a0b1686565c34984c90bc61f7443c8b7911221b0cace93b68103016c037c70500ab16041208a0716022cfc34982ef02b60f0c12186b308fe473c36f86d90691006e1848e89020e016c3a4806f003616847e48395237e309c2c0957b058e031a00dc3091d12041c00087490036016c5aa859f2b2e197c9e683150f9255ecb2e805480df0c247448107000201bc35287490036016c94e808116aa167cacb865f00aa0c54abd965c8103041ca59805b2bee1d240008e89253a0c24306801b0e7e1de42d0908b209e565c163807d04822c04363828b02b63e12037c3090e923a240838001003601bc306929d0bf602042d090892116132caac4081965e2d542659597210d01be3a4830900de51ec1cd8fc71f92565c2af406f8e920c24037861d16562cbcacb85a11fe901be6138bb51f923f142d089228037016cafd84b9003600a43e4954728f64a74430401babf6170c1cf91590036229c26b94df09961d0a02ac58b1f8e462c826401babf6170c1a5839f22b2229ca4b91651656537c76440018002041c744801b16a622b402d8a090e92109c184855116061c2c17783c30e821b745b480551106020436a88e90c5a1b0c9db405584860f0c177882f10ee53941d381ad0326178c2648b4080371d242138001020e1c1439285a70ea222ec45a88b3240243dc41d80550aa2006c580805b05de281c339806f0786090c5ac8513074e20ac38c84e302b2154c56b401b8e923a240838725084e0004382875111762244459883b116a43dc02a85510b4e005427280a50a76443421b808d00b61c144ff89fd0eee0bbc00d85a51422437422983ed13d902360838e890e0a1a4c0378aff24ba06dc8a540559076169c39287490e0a0c2402a8b550b3e016c29d8a0b00de197c582406f85de0f0c121861529c9015602a858104822c0202ac775053d0006000837d15ae142418487490002135427285a70e4a151c02d837d13fa041c74480150b021ccc2a8938915a21ddc177801b0786090c1058ae115be1b0c39e8511276e20bc31683a1074e4bf40d28cce800301540008e8900b60ddc083807d29e60f041ec86a50e821d241848779084e01bc2cf8b6514162d5458292cf0b4e090c272877705de006c5bc86c30a224edc417889f0c5a0e841b183e5055e2932037c7050eea16042738b53140e2c04392806e80fb016c3a483090e321e142cf8581140e0904580809d16b10156000805b020e112c2a3872500aa2cbc501807d279a1024599407d89d21dd402d8a030e4a1c141e083d915fa01be177824302b609da02ac61d00031d2421387491d12041c02a806f061201f434f805b002a4f34ad585510e821de400084f12a9a024c046879b0f3e15bc0ab862b02890236abd808d0af607d424d834720d5024e02d857102e655ec04681f5018d00062a8874100b600543bc81510aa60c040848173068e135c3cd879f1fde000485682ad0126188c917407d8e923a24083805500f907d6163858d120901f603e858d16662cb41fa8b2880fb2cfc5a983f516b101be3a08377002a0c243768719084e0d1c26b8785213e0c341858ee92046459414040558aa2016c1bb80150d4a120c21383670dd61c642bb806f00aa1e6c3cf8067227a07d202ac71906121b1c20095a10c561e1403e8bdf0c9a07ac8b28055204d0d9e00a842709061a942a8874100b60ddc184877929e610fc3cd879f00ce05140e782af02e605e4967849d095e) (ReplayFast.packedGroup 6 0x4e9c0ac803f0e2653cc1e0800100de10f45c3404f8002013c049806f22de45cc46d85371689024e049865f083102765bd85511619024e00085ad00b60e748b7917311b617143128b3680e32dd458282df12da2dea027c0010cbe4f341e0866307ae2bf2000c63100b628642a88b130786090c1778777174a2e340038b6300e205641d3883100022dccb2b8b510eda03bc26b811f167a35e492440018aa22c4c177805b1432090c1e18007171a2d8c0388159074e20bc42c8831100a480401f8ba50d261ddc4c68001061212f40528b9f009e2e5c0ea80c712b101c69d3845880df17b4583405581322d12027ca190c9201c45d2917f07762962003c5cd00b6013c50c803f000e2e5c0ea870f171a01bc38987790a9a2e045a8811f09922d8c2c68b3d0d4a53cc2418a3b02f216d4257862d277a174a027c09300de1ac402d800713f616642e6804f13fe2c2438781d500aa235c88a9623238e2b441f28057015a048c291889f0c5a4de202ac06f000e17340278b071612016c4ff803f0e7227ec2cc9201112242043168c530b962bfc29582cb14861b1413d873107a6080c22280d515f9013e01f873900b627ec2cc871306120bbc1f8808d22de01545068a0f0b8a281446b84c91122013c11780ad0c5a02744f686c504f61cc41e98203088a280c06ac3f31475027606f869707820034501408d8d62016c000882f22e6236c88a85c512c628345c180c70a6901561f8803f0e26016c184916f00aa283443283c1001a160c501407d80fa2c1caf08b0280fb1ac41f885c50f2a2d9a026c2ef07e20e8a003c06f061200fc2cc805b0cbe01f40468007009a02b435b88d321ee2c048b78a06809b1c4c324917f0b9a2f04026851d0c51001e00385cd0612016c04e808d0ee601f432f869f00de166401f87130e72013405685e90e521adc46a80d505d60b442e540d58e2200fc389805b06121de445584e302a2072c11a874b063e570a026c6690e3a0132056c6b100b6039a04ec06f011a1ac403e865f0b3200fc02d917f0c5a192404e80ad01aa039e58581011421035601f87390e221dcc38983090ef217a439486b711aa22ac27190ff22ca039c27d84f71dc502b601f87390c9218b43bc82eb05de0bb44808b0b15a214a445c876923c9027601f86490c5a1c44037808d0d621dcc03e865f0d3e166402d874b0ed21d641e0879311ae2354469888d10b243dc04e872b124a13945838b0b0c325644980853b03de0bacac38ad0813b2c0c8b78a08811b01f432f806f007e1c4c02d8b8d14322c4c349877705de0f0c12194e5106220bc40288910c62001c046917f0c5a59f2046cb630e22205450c830903a6099c189942706ee01c45cf84bd16e60b4411a95fc800f00fc34f874b00de001c2e6407d8b9601bc184803f0cbe023402b83f715d253545cf86af0bd2016c50c8b1307860bbc34983e50e2601f425585cd05a20c0417f8b5101c611f405694cc811b015c1f285990e26016c35891ff07e253545838b0b238e235c42688910b9601f4255936f2a5a18b4164917f17820af405a83ef15fd01f696785cd05a228ec0b2853e80df01bc32f806f00b60c2401f8a13174a166458692ed22de45cc46d86b717322504356879280df016c01f8a1312ee2e940008b910bce1c3c34c81d500de2c3497682ef0786090c8b783a9106220bc0639201100a205432390f1244e58fc1e7831701f213f422f822506f61eea037c5510b3a2dec59b8587048100fe02d8001142a2e2403e83c304862e84349803f03a601bc1338807114a14ac5a6406f8612016c01f8bc100021eac0378b93011a1e6c3cf869f0ef2041a01fc05b000228540378b9317421a4c03e8243078600fc5c4917f0c5a2d342fc882a80df00045c4806f0e1e179c000807d007e1eac0468b890b862dbc4198b5e80fb0004587855100fa2df201fc001171202740008ae50f561d04046805b142a0c243bc87770786090c06a869f279a1e7c3cd803f0c5a4edc921917f17362f0407b81078592116c15e82bf039201d423b40f780021eac5d086af03a64f343e4805b142a1a4c046879b17120c243bc82670ffe201ca6b88a508f61b4c11084c1046252cc197403f80022e84046879b0f3e016c50a82430786041c07b8a550d6a00fc41883ed29c903de38c869f0e82023402d83090ef203dc8df864f02d6140ca998f0d29ea45fc8b8823921ba081c16c852d0c4503de02d8001142a2e8434987190d3e0234184877901ee2e6c35786d1113a200413381d321da54ac03a84770579041e0008ba10ef20c2402d808d0d3e1c64164845b01ee2e6c35785e9142a1a4c12187770e822e2413e8b3910aa22741cb847d169903de3a090dd26aa3c3413e949681ab000402d8a1517122e4c34c80d50c5a4204420889f1742452c5a640d580b6000450a8b9303aa1a6412183c305de2b944bf8b8901aa420420581d70f96221c4208223100e227cb1f8ba108b6280429184cd009e2e6a06ac05b000228545c98ae512fe031ca7285e50a460fb452a40c783aa1a64387824307860bbc418882f2402201440a90f1244e58fc1e7831708be088c500409d961e1544037c06f16f9024e2a885ca811b1eac046929d00022d7cb15805b142a2e2404988130b022df42a884b92a1a2c3c26883c308d605cc0b793cd086213d2049c00116be)) (q (ReplayFast.packedGroup 6 0x19e0c4818d021603f2032c0010769016e0008b7080ab00042c9405180a201546e8825f1b890156132826320010146809905304c23772027c35902920a32003c06501b6175c09a40018002001c5ba804f2b3e0232003c051000e2a4c0008581152d0146028959f05ad0146acf80010101013e0038a98807f14342ed85d120e10006033804f00022cf4b4b8068800301a4033805b00a2013c03683730cea53340ac855100ce00041518afd166e0aa4121811f09ba2b4a000c55100d211b403683730d1619bc9ca877300ce130c02780690eda00fc000824300de1cdc02a86bd2bde235c92483d30bce2e42037c06f16962d245a3862f045d01be12187730d7a57bc23e88d7112a49242f38b8e80db019c261804f00d21db401f800700022a445478a9f0cca11f449a8691078a235c1178a3f109a18b49c684370e62016c2a88a9d13de22545444069809e00fc0338001171a2d1435e85c1166211f40038a990932130c5c383cd2c460f1446b8a4f109a224425d951d086e18b49ca873128b9013e3d1803f8732019c003806900ce135c26183990f56000401f804f27f60b9421390ac80d32a3c2c68a9280cf019c003959f00d22a843529275279a2a6c03685c305e501b60038a9115322a541fa8a9e80cf001cacf8a99152216ac2a88a8900b627bc12180691542120c35280010ef20f04036806f2bf62a542a38071074a20ac0ac8a81274e44043a0879f0f360b9437581cf028a019a038c82f110620c4446880b000e567c000848300b627bc54c8551151201a45508a910b560f04036806f2bf62a54352878511f20facb1094bd153628fc54e89a7016501b63c592f5299a234c0ac90f72c6d01a62a884830d4a001c3d1874b299a0f040ac805b07be27bc5488a890a4e01ba02cc489090e0a72027c3730cea15dc27586f10af619dc33784b905f200a4acf84d72a1a4e54219805b0f460e6417282fb296658ac9cd8803298a05c4afb8657088e240c8a38c6f009e0f7463f84b30a2a260c5d6404f80da2a9c482400d89f2180450d84c914410006034800d009e0002006c7a3001a0f7c02d80590b8601a40038a9115122a6454a88f915420fb41f483f5147e2a0454d869f0e32269c2f7406987b2003600680690aa21e8c027400d80d21c5ca79805907ca1de42a887ab272a47c43cb84d7001a07641c3810b06621fcc26c84c30a5e1d5a006c00d07d22b8c56c8ad515ca2b7c1fa8adc801b15442b48b0715fe02740068b0f07ea2c0a027c0590b9a0aa4a2a40018002013a034c059279a001c5488a9b1532154402785c30f462a5454f83f51541016602c83e50aa201a4a2a805709720bcc0128201049e19bca9d406980d201641f287a30732204c2a8927509ae016ca8691cd114e0b942278371296618340fc94c52bee267c2138be5009a16ac865406987ca0dcc33786752bf101661ec807d00e20e6402c83e528aa15ecafc88a702e6158436382e5249a01a2038c3d90cfa016403e83e528aa1e849cb86f10af2126c0b9839906e200542388ae280b30f943bc80930dd61bc41ec80590cfa01c486c805680b301640b9857a80b3024c275807d07320b941f280a30dd6240c25c8371040a1e1ca95805909ad024e1f28093012e0f6402b40978cb64362049d57b07b200041ef804f809e01ba03ec3e50ef21c4c3d183d900ae515439d80710aee515402b83e509c61bec275874500fa2d441f2837916e62e7c037843b0d7215b203ec3e507e224dc0038aff16062a2458586bd0d2901c6343867d0912121cb16853f01c613cc0a8406f800e2a92036c3b90b4e1902030c4e50e1a1102027c3f11511013657f8a4707ce2b5201fc5c30be500365bb85511611001e01f87a3000300fc38980070002013c006804d0ad20164030806f170e2cc42478b8280c300042d6803f0e26001c027804d00b25434219806100da0bcc33a857709d60a8c2c6804d0aa22d7403e8b0080c300042d6803f0e26001c027804d00b215440069159054602642c68061160101b62d6817302f2135c1b88aa7012e047202cd50d0d4a53cc9d3848302f201b424e404d801a000401f804d0b3a01645ba8b7b12de2c1202cc03f0e2653cc1e0859d00e20002026c059009a02360f48b3080fb00340278001011a45ba026c00100b216e402686b1001a04042b3862100b30134027800100b60c245ba8b2f0c4e16b402c88d70aba24d456d8ceb07f101660278b7700b620b4900926716a901365bd8b370b0e2d72006c05b001a282c02d8a0700b61604506400d8002016c50685ad009e001c01f8713061215444ff8a13011a01640ac804d07820034028405980b628349d38051940e1634501404f8002001c01f805b009e283450985ad00a2282c2a893cd13fe281c1e082ef07e21c4402c866102b24564504405180b61c4c1eb8a030b3a53cc39689fe809f00fc0008713009e1674a7983c100a201c621486630acd014601f804f0b3a0004038803f009e1c4ca79859d0002001c25c93a724f6595c0e1817302f2138c1bc849d098203b40678093014a0274580893116061a4c358807d0e56150446b88d500a216fc43a888d112221641658ad1037a54748868a4329aa51bc056917715fd0296003965706f24e9c0ac84b9007e1c4ca7983c100020bbc884810100b2294c356824f00cd024e003965706f2) (ReplayFast.packedGroup 6 0xcc1d5814f052e0d3c1d7804f075a1dac3b4874902a605fc25c857b006a025c33a867d033e4bbc1ab956b03a2531c9d090db0c12156c1bc8039096600dc0028904807300045a88a4715222d3ca7f8a04806f3b9c28090ca806b15ec24480c3017e00e43cc4033a366004e00080410efa1d743b283e3029e00cc1c6838b002600d425c8025268a0d3c14b835b0146080401b817902e649343b5811713f20274aef82c30cde125c1af81cc806f473402b80c3054900d63b2877d0562004c3ae8041029e00d40bf8179050900d600087650efa00cc1c6875d0082053c1f1803506a60d3c2b8806f030a071c449875b0b2500d600087650efa0ac4009803300820f8c3ae837505fe0c0401a80bb0d8e027201ac0010eca1d743be876b0082053c019801305620dd437d8059030a15cc0a0833f07c6096c3b4803500ae0e7c3cd958d249a09b4138803110ce107460d82e3006e0174228845708ca1134740405d959e46e43da87d50fee01740cc85631be50176701854f1c0900de0d7819d1e023c5c01b8f02806b00043b2875d0efa1dac020814f0066004c15883750df601640c2857302820f8c12d8769013a1e6c926826d04e22b3c2a287d30062219c01a82e30d9a125c26b848b00ba01c415d819708ca43cc6d340719cde38342328501094101663be81730afa01642a94035828215143e9803110ce01c42b28035159e11948f0401380661d943ae877d0082089c009879f0119004e000803306ae01043b283510efa089c27883e309e6093400983f30aea02640e84013800200cc02087650eba0d4414b87690efa089c27883e30ed6053c04f8077088e4e9c93c86a300ee4e9c93c80af030a03ac06e80a5015602a40748b450b7a108c00940ab954e108459440a98b56169c5a040a596562d5c55385a70b562f5a04fc7650efa089c1a88357071a070400084f109e609343be806f03a20a0c0c28575013309c43ce87a8806700043b2875d0efa01040a783e3018e027c37d84f3049a00cc04b806e806700043b2875d018e01041f1809f09e609343be84eb06b61becb6387990ed6053c0a9803307e615d42b88099245e1dac08b89f909be032a04cc4070f3a100c2828271013207445ab82b90143045c28089f8806700040a9812f00f21df404f84eb06b61d943ae80c700825b1c3b5814f07c6096c3b48285080e100c3cf829504fe16bc1b0898924f204ec08682b92842111c5758929044a4cec01986450c7d027e02087990ed61d943ae877d0ed20d3c4b9809f02a6052405080a50aaa48ac2be40a5880e1e7c09940a1800205240a983e32d8e02a4a8587cf12e6031c3cc877d029e09cc9e2824d01420294203879f017e026408b82a713f1029605f84112a76125c3639455014a02ac2d940a182f23aec3cc8403017a0282065c2c3092d02860008149159e054c09783e32a16096c1c184110062219c09d849705c61ee4067409f800201041f187690eca1d74b63876b0efa0d3c054950b029e1f3c75d80c70f32096c14694870726494410980cb0afa09cc0bc83f302e602840a0922f09b62b3c433809f0276100c3dc8031092e033e3e1880f01a60b6c0ed86cd05a9032e33e8c572456528c0bf81790806155205dc77d048e038c13682be8153031c3be94af085a0cac1399100814b129427f85011db902662708370812f212ca4381d0811b13c43be85eb0ade0b12037c4f109e609341f9806f005e02a40c2852f013502060cd8255016e0efc2438489060a00ba038c225042e4102020c0010efa1d743b2876b0ed2129c19e8041029e0204a86808d02a6224ca4491192966152425c828900ee1e649a29517295e0a5c30784f509620b040388b2b07ba02ec052850b0771023600080812a1a1d943ae877d029e027402084a7067a1dac3b4834116ae13d4a57846706961dac1ad83bd16cd02060008765013a1df415885c30f3e1d740a78041094e0cf43b58769015a05942b88573069e033c0a98171298a224c88c91d700ee1e6419f83532b1a1134022c143008a032c04c80d508c6020404b81af011a3d1206acf43211e06bc73240cf815a063499d80b3186e0bd429f96c68167063424b964b083a0b0c05940c78efa13c45f040b393ae2262020c00100821ea2052d09f092a377a020c75d0efa1d9405282731fae000405281650eba1df43b2827302b208cc253833d0ed201042b885730f3e170c3cd834f05d649bc7d4832b06a609ac15a8291097e5634061823f0286290c3bb83a7106220bc42680b316ae29cc53c84bd148102ce00080b30b1e295a059cb2b14d229bc45f8a5e808300043b2876b014a129c19e877d0eba1da4a8684b91206072c1a782970aea0d6c0208919016615240a9911929121d5403b8c2b088e13d41de8b2b16ae164460540b3831a02bc917832c808301040c6933b06590106119828f0a9257dc88c852f2af60dd403b879d088e0f2c11083bd146e03c427a804117ad02963ae8765014a02b60c38153091902963be818f1fad027600087a8813302647a281311dad026609b8790812f423c84a90911bba404c81c85310389024e221849e811b3cfc7498f1b1e5e3c9409e87828103390c7318e510f06391a03ed08f0bb64242038c001051208acada932a80df106c27985fe80db00045c5406980022dfa02ec25b1f6a122c02e837f1b6d))) (q (q (ReplayFast.packedGroup 6 0x1e006879f004e0a540178929139a0ebc0709441049627cc0328525000d00be03f8295257a00bca208611030900be03f92bd001a028c3ce879f00761dfc02b804507561f241d783ad00a2017c003802f16ae07fc87483fb00d602247dd406b8322065472c405fa57a017c23481e70309017e2c491dc80a304ac096807b00e600ac22384df005d011603f92bd00d6061a017c00709662d12006c02f001a01ac037400d805e01fc14a800d249a049a006c00d01821bb40398104805f0a54982804500fe00bc0479293042a0c140bf83bf23ae4504054402f804e01fc0b1815f02e60b9c0b893b5005e017c06d8051082e12a40544051a76a0a549d9821101520074190887d03d6014442281af05423c8a06dc17302e2057c0b193b5005e017c06d846f1079036e07584df08d216a4054405fa76a1bec13c8415076e19dc25780a8804f00ec38b82f707a20d342cd802705d2171c3d04027869a00ec13a871700fe0a543bf879f0146017c14680db1e6e185c02f81c129124d7c03b80dd1cb2068c0138f8281b71dfc38b805f051a036c06f81c129124d7c03b80dd1c0e06ac779802782c6057c0b7802681bf1dfc38b805f051a185a06dc77f0e2e017c14681b1034e185c02f81c129124d7c03b80dd1c3a53dc0b1815f004f103c3b480270151036682d8f2f13e606c4a454033942200cc4fe40d7884a025a06ad27d060d008e0d9802280bf0f442f840398072017a02bcb5d00ae163c5c3408187fe020205bc167016d02861ea80a081a703540698e67033a424a06acfcd1c6606d47e940c38e7e1e84363867d0cfe476c06180a881a70684b1d40c98f5e4d4c31a40c59e4e0a6c70640c3816246b43038754817f13240fe865d187502ce17a93d08133010404c81d5013d025604a95e8815f05cc0b785d480cf093c12980668143584c0ef409b8fbe053204ac76b28f5024e012809504e20792030c5e700c1024614a962711464934982851e81173e6478e81971c890226ab18ea480df120418c806f1ec901fe03583fd0102032a037c481063206a4717406b82ce032a032c3c900d9012659080a50c82059c02440638c820294024c5850a1d01160b38080801b003492683be80771cd4051403982a24f04937860e806707c435d803a806300143b740238362018a006c25124fd00163b2875d000a0124011800d0ed60f6c019879f0b860114018817509b100c6024876b0eca1d74002800d004600cc2e180450162135c057933b0f361e7c1ed95b9071200e43b4838f07221df40c385710ae60d3c13782f90112125c018894d068e1faa019c3db012200cc168818d030e0be405783f301260322024c023001a0014024838f072256e41ed84b900de4d1412481dd2a120cec032818901ca4732032c175226e01acaef404980460034002875d0ed60f6ca868413012100e63be82b080671df4193818f043213ac04840238ed6001404e877d07220e243b2875d001a0a341cf838f0ed2008c3cf879b008a56cc99d85550ae20d3c17c80330c3e42d4398849124d62fa402a4033869a0e241c795b3267615540ba817901161df4104825903f602cc00b84930065008e3be839107120a34a8684b9004a008c00f4037802e13d2011c391071e12e49a2802500fe008c06186c72bbe012401280c3049e02fc03b80290aea53a401387b3156234dc01b40238612045c011846500720c9c192814113f214045ab811506e2173c2ee87d506be145c71e9135018900e608b834d073e06341968329002e01941b885cf0a82163c1af85fd007101fe1a6933b06c205e40ba832d01420192037c4b9268a0774251833b0f8e15ea018c545092e1f4c018807f0d9a14045ae40678efa16c400f40458efa574c0338327021e15c40c2400d801a120c02a400d8efa00143ae8769001a00b4012801f0722070403b8025005252242a48055004f12c4276890e801b1df4002839107121d94146838f0eba1dac3b4806f2912224c2978549004e09d411b810f01fe003404d805528aa0f948a095c1095212c430f836d041e268c022409b87120f941c7801700aa450430f89a30c0a00ca006c77d000a009c25c8391038201dc2a4852f1126522403783890eca0a343be80ff0eba0014087823704ea0e3c1c487650ed61da404e94c10f3e1e6c028800d0c3e0824a63844d0136034c76f8a0481a70b0c848903d0222407a04dd08f1dc242b42808064801b19dc8a0860b001a10d429e4027800a12e41c881c100ee152429794890efa0e243b2828d09e613c42b8802f0136095c0138253080611d2037c00507221d743be948911260f6c144832900de08da03fd0ad20ba3d343d880d9026201fa000c0010701033e000833c8197000407d40178002005a063c001085d02ee00080d68157000450e40a980020aca052c0012471028e00087ac813f00045ca40998002285a04bc00115cd02360008a5680e300045ce405d80022c4202cc001169d015e0008ba2809f00041f1404180022a8a01cc001146500de00086aa806b00045b040338002295c2c78a4880272c0c1f08b06800b01043ae8765002600140198571066900ce002801300661e7c04040338eca001400980410eba00cc1d582970b9900ce0408012800b004c020877d0eca00cc1d783ab009e0d3c002803506c1001600986e500820f543b2875d0efa) (ReplayFast.packedGroup 6 0x73c03386a1122254a425881810671002e0bf84b1096a58ac487400980ae132400184f3007a15c437886fb0dd6005426084c3000e1df43cd879f014600c400284d9028e52cc004939f251a57dc03e804d039e4f1c350933b122212c2004c6fb019e002408c817b038212c425a8077121d00260568336800700f400180570982130c946910102e212d48c58009296605bc0b980150efa1e5c1b280408013015c01e84c309824a34001910102e212c493584b5090612b4a6281f9002a001c3cf80a30e920014a59816f02e624cc5ab801702e2462c06684c702de05cc9e380af13c6268c007802f1d86010c7ff4003898644040b2815909824a3401e859900ae0054241848b000e1df42b4800d078205dc0bc84ad096212d420f926b0f2e1e7c0518749000a04e402783090e2e07641aa801f05ba00c42068c1b0c5a0044001924100520b0c013400396ae00244f18295278e02d400140098982191409c802f2ab6552c004819912c626b478c4009898219146d98fbb00123a92001c4c10c8a306c09c801900060a1c0058dbd00663f1a005c4c11fd2306c14387bd0fea1ee443787c30586165c7518d9b06de002a001c0190982191460d8139002611845e7804b008e000c6d488711d2d00661678a0c8027006456e8a0d16ce2c1c12e81b88023130401085e1248248bc19785f70c26177c26784cd043e1ee404387c31b72029c7cd400d89861df401e879b0f2e004c1aa84c1251a120c88092f100f20da4a40818d2676233c02b801502721e7c2cc8007019e193c62a84b706d60034064801112c6087423094b4802700f43cf84c3220213049468057002a001c009801d245e4cec039958b0319007601080c70039004e26184c1220205940b0803d0f2e1df400f802d0a86015c38b879f251a005400380a300620014316964d066605d4258841f002649040208b8300da005c1b740418992156423c8a0480270084014801d141a01b41e38012807b130c93d84c30982028c02b8015007a4a349d384f10de21bac0038031007e05c499d837116ae005c0ac80d307ca28340369607160d00fe24184ad063a12c201ed3a709e2120c0b9817906e212b42588399063a0014929403b960e00f452740399d423a4c0d18df6806729441c28261104e3e7caec8f9a805f1154230906680571a8438a842b0e6a1dec36384012c325354002844d055e13c419040098a02125443885950012044c4374029883a1592013c9d706850096003809c80471e7c04e401dac960b4c9ce8f088033407c0cc8f20800f001c00e8a4f011a00642c88a44803b00740b38080803b0064054401b8082026404f8059006a1c442e440198196120c05b879f0dc9001e00382950c060b84011927d003a33d403f801929ce20e409081252c26006a011c295000e0b8400c81670f3a05340544019800e0a5441c807f05c20484092961307aa00ec3bf950524aa43ac3cf83610dda134c08d8182800f006414a8007296602841ea879f01aa05c4875400780ae001c14a80bb0046028c00c8057000e0b2c00294b300fe00943cf93a700a900964fe829504aa54641049305140a4c1c029402382ce015c01580068033015c00380190f3a1e7c165829500460c0c1d983ab060a557401280272aba0c141818032804b015c003879d0f3e0b2c14a8a0d168a2dd4125831b017216dca2084d7068e3a12011c057000e0b2c00c8025052a1e74011814d2c3602a2012c06d141a2d5cb0d961c804702942c78a068033008c8d98057000e0b2c14a80290046006403f83d501864aba011c019000e1e6c01193b5004a00bc985810300670c6c054402f80ae00ae165829500531904013c0a50b0a282a012c1690b8601fc09640238f36008c2e1952300ae0b2c14a803b140a282403f80d10065008e02b829507aa02ea00cc057000e0a5400c80a30046009401382fd0412084493093b300ea44ac24b86cd17da1f4c0cc819d164d009e14a822d00fe0822012c555052a009a011c0190aaa001c14a80250046009e1818048804700642aa8007052a059c011814307aa018a011c0190aaa057c0b18167000e0314011851901461d2402b82cd05960a5401d877f073a171c1558405004e151409880f3052607cc09f83110ed202ac3b2808b0a7208cc0df8038804f15540af816702c600ec9bb8539037e02ec04d80a8804b09140cc819d0532381200cc295244a015c00382cb087243ac094864109922812007d04b1e5a06bc727400d8f8a00640ce89aa800f0a543bf807f001a1e7c05180072966003c983929303ee353c015802909de08ec3b08077041214ccac68448801f0a54006879f000e0284a5980a30e921e74013807f0efe0e7402b802f007e0ebc0be817f001e01140d881a7004a387474f852f01ba02f41348093061e3dd2022ce8f1de63cd46d180f5262e15ac042815c804b06c40d38e1d0a5e037405e8269004a08240d38f811eee173c1a28a84801f3cdc7c18ec720e2011429780dd017a4c5c134802501261f5c1049009105240c4187800e807f015c013800d0146001c14a879f014200bc02891d7007d01463cf83e51e5e036422e81b1034e01cc728925b1ef500fe01f8064808b3cdc7c181a31cb100bea59879f00761dfc00a87c90ec608349b08095291a055463f80d900ca1324017926f0f1e2a42017c2970195)) (q (ReplayFast.packedGroup 4 0x1c2402a80050ee2232c46488c31122442c2c78399000e2b7417892b500c256445068b83170a09fc114400780aa57ec00280010ee2001c0678a9905de00ecac8827f170a2834a8a81592515001e02a95fb002a000c000868f26b618b436786af0d6a2e140b68a4e800b2c04000858f160d000604e8035000201a42c0806c800301b400380552bf6016c2d380150906000c02e80a30e6a1dec0028001011a0024011879d24f612e486886eb0a0a15fc05290708013024402c4001800e017402a95fb002a01b4002800100b600d427285a7014609fc02c802b013e2b24038852302da18b400d400180da57ec02d85a700124e24000855680130fa404b400580b6150401a4003898657ec26084c3007a000c2b88009000a002c3cf84d880171304261803d000613c437586f100ae00540048399006200fc0028b570906001c0bd800b2c7a00da005c4c1098600f400184f10dd61bc402b801500120e64018803f02f61bec279877d028e00142b8800717860cec3cf8291018e062c99d80390586152a002c057002a002c37586f1073200c42b880070f361e7c002928d009e00344f182e100de228c0934009800600f42b88057002a1304261800709920024005879b0f3e4a3437886eb0146013c0188005001a0b84628832e801b4a3427886f10df6) (q (ReplayFast.packedGroup 3 0x1402a80010906000c00380090016003452486b507da003c503928d2a1602c40f183db083e11bc5ac8431121e0d740598b5f23ae0a2439a83230319003e35a868f05960ec40a5400d8146000402a95fb002a2cfc13f8a070e2e2d4c2d38735006218b415b80bf113a2d6c87b816d256e035a005c007129e000402a80050d1e033c30d8a932c9e58944618a49221609fc50380a301064adc5ac802b15ad00265ab800780aa57ec00280010012001c2c78b668013000438480552bf60054001868f0b1e4c548c6964f0732283454c83c10e6a4a34058827f0e2e078c527803117061ad431693d32bce16d2003c4e50002) (ReplayFast.packedGroup 0 0xae009404e80cb0ef6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30992 : (runProg 6 (evenMask 217) (s30992,get4 s30992 0) p30992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h96 h103 h106 h110 h112 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30992 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3528,Z7503,(R u1 Z6 1)⟩,⟨Z954,(R Z5105 u106 106),Z954,Z954⟩,⟨Z1597,(R (R Z5749 u103 103) u120 120),Z1597,Z1597⟩,⟨Z2601,Z6902,Z2601,Z2601⟩⟩,⟨⟨Z175,Z3776,Z7700,Z175⟩,⟨Z1118,(R (R Z5314 u32 32) u96 96),Z1118,Z1118⟩,⟨(R u117 Z1903 117),Z6050,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),Z7020,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4212 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2149 46),Z6342,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z2948 57),Z7188,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4460 u32 32) u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1418,(R (R Z5631 u32 32) u96 96),Z1418,Z1418⟩,⟨(R u46 Z2349 46),Z6678,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3158,Z7338,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3581,Z7540,(R u65 Z27 65)⟩,⟨(R u4 Z986 4),(R Z5134 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1726,(R (R Z5775 u106 106) u120 120),Z1726,Z1726⟩,⟨Z2649,Z6924,Z2649,Z2649⟩⟩,⟨⟨(R Z250 u14 14),Z3829,Z7756,(R Z250 u14 14)⟩,⟨Z1146,(R (R Z5349 u32 32) u96 96),Z1146,Z1146⟩,⟨Z1963,Z6114,Z1963,Z1963⟩,⟨(R u117 Z2785 117),Z7058,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z517,Z4312,Z517,Z517⟩,⟨Z1320,(R (R Z5538 u103 103) u120 120),Z1320,Z1320⟩,⟨Z2222,Z6418,Z2222,Z2222⟩,⟨(R u57 Z3000 57),Z7210,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z715 15),Z4508,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1469,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1469,Z1469⟩,⟨(R u15 Z2405 15),Z6749,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3263,Z7408,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3641,Z7603,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5201 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1789,Z5826,Z1789,Z1789⟩,⟨Z2679,Z6947,Z2679,Z2679⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3868,Z7806,(R (R Z332 u79 79) u103 103)⟩,⟨Z1178,(R Z5390 u112 112),Z1178,Z1178⟩,⟨Z2030,Z6186,Z2030,Z2030⟩,⟨(R u53 Z2822 53),Z7107,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4422 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1346,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1346,Z1346⟩,⟨Z2243,Z6498,Z2243,Z2243⟩,⟨(R u121 Z3038 121),Z7250,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4584 u106 106),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1500,(R Z5670 u106 106),Z1500,Z1500⟩,⟨(R u15 Z2421 15),Z6791,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3373,Z7434,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3729,Z7658,(R u4 Z158 4)⟩,⟨Z1088,(R (R Z5261 u103 103) u112 112),Z1088,Z1088⟩,⟨(R u4 Z1836 4),Z5974,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),Z6989,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4122,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5438 u32 32) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6270,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z2927 57),Z7139,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1378,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1378,Z1378⟩,⟨(R (R Z2291 u106 106) u112 112),Z6582,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u128 Z3089 128),Z7285,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z899,Z4676,Z899,Z899⟩,⟨(R u78 Z1546 78),(R (R Z5718 u103 103) u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2472,Z6845,Z2472,Z2472⟩,⟨Z3430,Z7462,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3539,Z7509,(R u1 Z12 1)⟩,⟨Z964,(R (R Z5118 u32 32) u96 96),Z964,Z964⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5758 u106 106),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2607,Z6906,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z202 65),Z3784,Z7720,(R u65 Z202 65)⟩,⟨Z1123,(R (R Z5327 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u117 Z1917 117),Z6062,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2752 117),Z7028,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4242,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R (R Z5515 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2194,Z6362,Z2194,Z2194⟩,⟨(R u57 Z2952 57),Z7192,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4465 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1424,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1424,Z1424⟩,⟨(R u46 Z2354 46),Z6716,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R Z3209 u110 110),Z7365,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3586,Z7564,(R u65 Z31 65)⟩,⟨(R u68 Z999 68),(R Z5143 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1744,(R (R Z5783 u106 106) u120 120),Z1744,Z1744⟩,⟨Z2663,Z6930,Z2663,Z2663⟩⟩,⟨⟨(R u78 Z262 78),Z3835,Z7771,(R u78 Z262 78)⟩,⟨Z1158,Z5355,Z1158,Z1158⟩,⟨(R Z1972 u110 110),Z6130,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2789 117),Z7072,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z543,(R Z4328 u103 103),Z543,Z543⟩,⟨Z1328,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1328,Z1328⟩,⟨Z2228,Z6442,Z2228,Z2228⟩,⟨(R u57 Z3010 57),Z7220,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4528 u103 103) u112 112),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1473,(R (R Z5652 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2409,Z6757,Z2409,Z2409⟩,⟨(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),Z7414,(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3682,Z7633,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1814 u103 103),(R (R Z5843 u112 112) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2694,Z6962,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z339 4),Z3876,Z7821,(R u4 Z339 4)⟩,⟨Z1182,Z5407,Z1182,Z1182⟩,⟨Z2038,Z6202,Z2038,Z2038⟩,⟨(R (R Z2857 u103 103) u120 120),Z7120,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1363,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1363,Z1363⟩,⟨Z2249,Z6514,Z2249,Z2249⟩,⟨Z3052,Z7257,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z843 65),Z4638,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1518,(R Z5683 u120 120),Z1518,Z1518⟩,⟨(R (R Z2450 u79 79) u112 112),Z6801,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3380,Z7441,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3738,Z7670,(R u68 Z163 68)⟩,⟨Z1101,(R Z5268 u106 106),Z1101,Z1101⟩,⟨(R u68 Z1851 68),Z5990,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),Z7001,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4128,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5442 u32 32) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u57 Z2095 57),Z6298,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2932 121),Z7158,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z644,(R (R Z4446 u32 32) u96 96),Z644,Z644⟩,⟨Z1386,(R (R Z5619 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2295,Z6610,Z2295,Z2295⟩,⟨(R u128 Z3096 128),Z7298,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z914,Z4704,Z914,Z914⟩,⟨(R u15 Z1565 15),(R Z5726 u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6866,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3471,Z7469,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3548,Z7520,(R u1 Z17 1)⟩,⟨Z969,(R (R Z5122 u32 32) u96 96),Z969,Z969⟩,⟨(R u65 Z1689 65),(R Z5763 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6910,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z212 65),Z3799,Z7736,(R u65 Z212 65)⟩,⟨Z1127,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1127,Z1127⟩,⟨(R u46 Z1935 46),Z6077,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2756 53),Z7042,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4262 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1305,(R (R Z5519 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2210,Z6378,Z2210,Z2210⟩,⟨(R u57 Z2956 57),Z7196,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4472 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1436,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1436,Z1436⟩,⟨(R u46 Z2362 46),Z6721,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R Z3234 u64 64),Z7395,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3594,Z7575,Z35⟩,⟨(R u68 Z1008 68),(R Z5155 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1762 u106 106),Z5802,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2668,Z6935,Z2668,Z2668⟩⟩,⟨⟨(R u78 Z274 78),Z3854,Z7785,(R u78 Z274 78)⟩,⟨Z1164,(R Z5370 u103 103),Z1164,Z1164⟩,⟨(R Z1976 u110 110),Z6146,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2808 53),Z7077,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4369 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1334,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1334,Z1334⟩,⟨Z2235,Z6466,Z2235,Z2235⟩,⟨(R u57 Z3014 57),Z7229,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4548 u103 103),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1479,(R Z5662 u103 103),Z1479,Z1479⟩,⟨Z2413,Z6780,Z2413,Z2413⟩,⟨Z3337,Z7423,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3691,Z7641,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5241 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1818,Z5855,Z1818,Z1818⟩,⟨(R Z2715 u120 120),Z6972,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3881,Z7834,(R u4 Z346 4)⟩,⟨Z1198,(R (R Z5418 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2052,Z6214,Z2052,Z2052⟩,⟨(R Z2881 u64 64),Z7128,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1368,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1368,Z1368⟩,⟨Z2264,Z6538,Z2264,Z2264⟩,⟨(R Z3075 u64 64),Z7263,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z859,(R Z4652 u112 112),Z859,Z859⟩,⟨(R u78 Z1532 78),(R Z5692 u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u46 Z2456 46),Z6820,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3413,Z7448,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3746,Z7679,(R u68 Z167 68)⟩,⟨Z1107,(R Z5275 u106 106),Z1107,Z1107⟩,⟨(R u68 Z1859 68),Z6006,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2738 117),Z7006,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z387,(R (R Z4140 u32 32) u96 96),Z387,Z387⟩,⟨(R u57 Z1248 57),Z5478,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z6310,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2937 121),Z7173,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4452 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1391,(R (R Z5623 u32 32) u96 96),Z1391,Z1391⟩,⟨Z2334,Z6634,Z2334,Z2334⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7304,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z935,Z5076,Z935,Z935⟩,⟨(R u15 Z1569 15),(R (R Z5733 u103 103) u112 112),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6884,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3491,Z7476,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7528,(R u65 Z23 65)⟩,⟨(R u4 Z978 4),(R (R Z5126 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1700 65),(R (R Z5769 u106 106) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z6915,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z219 65),Z3823,Z7745,(R u65 Z219 65)⟩,⟨Z1134,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1134,Z1134⟩,⟨Z1951,Z6094,Z1951,Z1951⟩,⟨(R u53 Z2760 53),Z7047,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4276 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1315,(R Z5528 u120 120),Z1315,Z1315⟩,⟨Z2217,Z6402,Z2217,Z2217⟩,⟨(R u121 Z2977 121),Z7203,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4490,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1445 u96 96),(R (R (R Z5643 u32 32) u96 96) u120 120),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2401,Z6729,Z2401,Z2401⟩,⟨(R u128 Z3244 128),Z7402,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3613,Z7588,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5174 u112 112) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1773,(R (R Z5819 u112 112) u120 120),Z1773,Z1773⟩,⟨Z2672,Z6940,Z2672,Z2672⟩⟩,⟨⟨(R u15 Z301 15),Z3861,Z7797,(R u15 Z301 15)⟩,⟨Z1172,(R Z5380 u106 106),Z1172,Z1172⟩,⟨Z1995,Z6170,Z1995,Z1995⟩,⟨(R u53 Z2818 53),Z7085,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4384 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1338,(R (R Z5595 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2239,Z6482,Z2239,Z2239⟩,⟨(R u121 Z3028 121),Z7239,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4566 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1496,(R Z5666 u106 106),Z1496,Z1496⟩,⟨(R u15 Z2417 15),Z6786,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3353,Z7428,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3719,Z7647,(R u4 Z154 4)⟩,⟨Z1070,(R (R Z5246 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u4 Z1828 4),Z5958,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),Z6979,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3885,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1208 u32 32),(R (R Z5434 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6246,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2920 57),Z7134,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z599,(R (R Z4437 u32 32) u96 96),Z599,Z599⟩,⟨Z1373,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1373,Z1373⟩,⟨Z2276,Z6562,Z2276,Z2276⟩,⟨(R u128 Z3083 128),Z7275,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z887,(R (R Z4659 u112 112) u120 120),Z887,Z887⟩,⟨(R u78 Z1536 78),(R (R Z5709 u103 103) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2463,Z6826,Z2463,Z2463⟩,⟨Z3420,Z7455,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3761,Z7692,(R u68 Z171 68)⟩,⟨Z1114,(R Z5293 u112 112),Z1114,Z1114⟩,⟨(R u68 Z1864 68),Z6034,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),Z7013,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4194,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1270 121),Z5501,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2141 46),Z6322,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2943 121),Z7182,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1396,(R (R Z5627 u32 32) u96 96),Z1396,Z1396⟩,⟨(R Z2344 u110 110),Z6661,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7332,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z942,Z5082,Z942,Z942⟩,⟨(R u15 Z1573 15),(R Z5741 u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2582,Z6892,Z2582,Z2582⟩,⟨Z3500,Z7486,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3530,Z7504,(R u1 Z8 1)⟩,⟨Z956,(R (R Z5115 u32 32) u96 96),Z956,Z956⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5753 u106 106),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2602,Z6903,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z176 1),Z3778,Z7702,(R u1 Z176 1)⟩,⟨Z1119,(R Z5317 u106 106),Z1119,Z1119⟩,⟨(R u117 Z1905 117),Z6053,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2748 117),Z7022,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4214 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R (R Z5512 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,Z6350,Z2151,Z2151⟩,⟨(R u57 Z2949 57),Z7189,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4461 u32 32) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1419 u32 32),(R (R (R Z5632 u32 32) u96 96) u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u46 Z2350 46),Z6682,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3180 u64 64),Z7340,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3582,Z7552,(R u65 Z28 65)⟩,⟨(R u4 Z987 4),(R Z5140 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1729,(R Z5776 u106 106),Z1729,Z1729⟩,⟨Z2658,Z6926,Z2658,Z2658⟩⟩,⟨⟨Z251,Z3830,Z7760,Z251⟩,⟨Z1153,(R (R Z5350 u32 32) u96 96),Z1153,Z1153⟩,⟨Z1966,Z6118,Z1966,Z1966⟩,⟨(R u117 Z2786 117),Z7068,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z535,Z4314,Z535,Z535⟩,⟨Z1322,(R (R Z5544 u106 106) u112 112),Z1322,Z1322⟩,⟨Z2223,Z6422,Z2223,Z2223⟩,⟨(R u57 Z3001 57),Z7215,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4516 u103 103) u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1470,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1470,Z1470⟩,⟨Z2406,Z6752,Z2406,Z2406⟩,⟨(R u128 Z3291 128),Z7409,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z7618,Z88⟩,⟨(R u53 Z1032 53),(R (R Z5222 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1793,Z5835,Z1793,Z1793⟩,⟨Z2680,Z6949,Z2680,Z2680⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3873,Z7809,(R (R Z333 u79 79) u103 103)⟩,⟨Z1179,Z5395,Z1179,Z1179⟩,⟨Z2032,Z6190,Z2032,Z2032⟩,⟨(R u117 Z2843 117),Z7108,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4424 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1347,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1347,Z1347⟩,⟨Z2245,Z6502,Z2245,Z2245⟩,⟨(R u121 Z3039 121),Z7251,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z811,(R Z4596 u112 112),Z811,Z811⟩,⟨Z1505,(R Z5680 u112 112),Z1505,Z1505⟩,⟨Z2439,Z6794,Z2439,Z2439⟩,⟨Z3375,Z7435,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3733,Z7661,(R u68 Z160 68)⟩,⟨Z1090,(R Z5262 u103 103),Z1090,Z1090⟩,⟨(R u4 Z1837 4),Z5978,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),Z6992,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4124,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1231 u120 120),(R (R (R Z5439 u32 32) u96 96) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2083,Z6274,Z2083,Z2083⟩,⟨(R u57 Z2928 57),Z7140,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1379,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1379,Z1379⟩,⟨(R Z2292 u106 106),Z6594,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 Z3090 128),Z7290,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z908,Z4682,Z908,Z908⟩,⟨(R Z1548 u96 96),(R (R Z5721 u103 103) u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2479 u64 64),Z6850,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3441,Z7463,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3540,Z7510,(R u1 Z13 1)⟩,⟨Z966,(R (R Z5119 u32 32) u96 96),Z966,Z966⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5759 u106 106),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2608,Z6907,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z206 65),Z3787,Z7724,(R u65 Z206 65)⟩,⟨Z1124,(R Z5329 u103 103),Z1124,Z1124⟩,⟨Z1924,Z6066,Z1924,Z1924⟩,⟨Z2753,Z7034,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z431 65),Z4256,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1299,(R (R Z5516 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2196,Z6366,Z2196,Z2196⟩,⟨(R u57 Z2953 57),Z7193,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4466 u32 32) u96 96),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1429,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1429,Z1429⟩,⟨(R u46 Z2356 46),Z6717,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3211,Z7367,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z7567,(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),(R (R Z5144 u103 103) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1750,Z5795,Z1750,Z1750⟩,⟨Z2665,Z6932,Z2665,Z2665⟩⟩,⟨⟨(R u78 Z263 78),Z3837,Z7779,(R u78 Z263 78)⟩,⟨Z1160,(R Z5365 u103 103),Z1160,Z1160⟩,⟨Z1973,Z6134,Z1973,Z1973⟩,⟨(R Z2805 u120 120),Z7073,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4344 u112 112),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1329,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1329,Z1329⟩,⟨Z2230,Z6450,Z2230,Z2230⟩,⟨(R u57 Z3011 57),Z7221,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4536 u103 103),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1474,(R Z5657 u103 103),Z1474,Z1474⟩,⟨(R u15 Z2410 15),Z6758,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),Z7417,(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3683,Z7634,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5238 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1815,(R (R Z5848 u112 112) u120 120),Z1815,Z1815⟩,⟨Z2706,Z6964,Z2706,Z2706⟩⟩,⟨⟨(R u4 Z340 4),Z3877,Z7824,(R u4 Z340 4)⟩,⟨Z1186,(R Z5408 u120 120),Z1186,Z1186⟩,⟨Z2044,Z6206,Z2044,Z2044⟩,⟨Z2866,Z7122,Z2866,Z2866⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1364,(R (R (R (R Z5604 u32 32) u96 96) u103 103) u120 120),Z1364,Z1364⟩,⟨Z2254,Z6522,Z2254,Z2254⟩,⟨Z3072,Z7259,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z845 65),Z4642,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5684,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6803,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3384,Z7442,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3739,Z7673,(R u68 Z164 68)⟩,⟨Z1103,(R Z5269 u106 106),Z1103,Z1103⟩,⟨(R u68 Z1853 68),Z5994,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),Z7002,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4134,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1235,Z5449,Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z6301,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2933 121),Z7160,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z645,(R (R Z4448 u32 32) u96 96),Z645,Z645⟩,⟨Z1388,(R (R Z5620 u32 32) u96 96),Z1388,Z1388⟩,⟨(R u46 Z2299 46),Z6618,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u128 Z3097 128),Z7299,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z915,(R Z4716 u120 120),Z915,Z915⟩,⟨Z1566,(R Z5730 u103 103),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6871,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3472,Z7471,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,Z7522,(R u65 Z20 65)⟩,⟨Z970,(R (R (R Z5123 u32 32) u96 96) u120 120),Z970,Z970⟩,⟨(R u65 Z1692 65),(R Z5765 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6911,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z213 65),Z3801,Z7738,(R u65 Z213 65)⟩,⟨Z1128,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1128,Z1128⟩,⟨Z1937,Z6078,Z1937,Z1937⟩,⟨(R u53 Z2757 53),Z7043,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4263 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1310,(R (R Z5520 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2212,Z6382,Z2212,Z2212⟩,⟨(R u121 Z2973 121),Z7197,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4476 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1441 u96 96),(R (R Z5640 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u46 Z2365 46),Z6722,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R Z3235 u64 64),Z7399,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3596,Z7576,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),Z5163,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1763 u106 106),Z5804,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2669,Z6936,Z2669,Z2669⟩⟩,⟨⟨Z277,Z3858,Z7788,Z277⟩,⟨Z1165,(R Z5371 u103 103),Z1165,Z1165⟩,⟨Z1982,Z6150,Z1982,Z1982⟩,⟨(R u53 Z2809 53),Z7079,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4370 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1335,(R (R Z5592 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2236,Z6470,Z2236,Z2236⟩,⟨(R u57 Z3015 57),Z7232,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4556 u106 106),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1485,(R Z5663 u106 106),Z1485,Z1485⟩,⟨(R u15 Z2414 15),Z6781,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3341,Z7424,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3696,Z7643,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1822 4),Z5899,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2716,Z6973,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z347 4),Z3882,Z7835,(R u4 Z347 4)⟩,⟨(R Z1203 u32 32),(R (R Z5431 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2053,Z6226,Z2053,Z2053⟩,⟨(R Z2883 u64 64),Z7129,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4433 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1369,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1369,Z1369⟩,⟨Z2266,Z6542,Z2266,Z2266⟩,⟨Z3076,Z7266,Z3076,Z3076⟩⟩,⟨⟨Z864,(R Z4655 u112 112),Z864,Z864⟩,⟨Z1533,Z5696,Z1533,Z1533⟩,⟨(R u46 Z2458 46),Z6821,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3415,Z7450,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3756,Z7680,(R u68 Z168 68)⟩,⟨Z1108,(R Z5278 u112 112),Z1108,Z1108⟩,⟨(R u68 Z1860 68),Z6010,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2739 117),Z7007,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4148 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1250 57),Z5494,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2128 121),Z6314,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2938 121),Z7176,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z681 78),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1392,(R (R Z5624 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2336,Z6642,Z2336,Z2336⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7305,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z938,(R Z5077 u103 103),Z938,Z938⟩,⟨(R u15 Z1570 15),(R (R (R Z5734 u103 103) u112 112) u120 120),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2560,Z6886,Z2560,Z2560⟩,⟨Z3493,Z7477,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,Z7529,(R u65 Z24 65)⟩,⟨(R u4 Z980 4),(R Z5127 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1703 65),(R (R (R Z5770 u106 106) u112 112) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2639,Z6917,Z2639,Z2639⟩⟩,⟨⟨Z225,Z3826,Z7749,Z225⟩,⟨Z1135,(R (R Z5346 u32 32) u96 96),Z1135,Z1135⟩,⟨Z1954,Z6102,Z1954,Z1954⟩,⟨(R u53 Z2762 53),Z7048,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4292,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1316,Z5530,Z1316,Z1316⟩,⟨Z2219,Z6406,Z2219,Z2219⟩,⟨(R u121 Z2979 121),Z7205,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4496,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1446 u96 96),(R (R Z5644 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2402,Z6733,Z2402,Z2402⟩,⟨(R u128 Z3245 128),Z7404,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3620,Z7599,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5176 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1782,(R Z5821 u112 112),Z1782,Z1782⟩,⟨Z2674,Z6941,Z2674,Z2674⟩⟩,⟨⟨Z304,Z3862,Z7800,Z304⟩,⟨Z1174,Z5384,Z1174,Z1174⟩,⟨Z1998,Z6174,Z1998,Z1998⟩,⟨(R u53 Z2819 53),Z7087,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4398,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1339,(R (R Z5596 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2240,Z6486,Z2240,Z2240⟩,⟨(R u121 Z3029 121),Z7242,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z758,(R Z4567 u106 106),Z758,Z758⟩,⟨Z1497,(R Z5667 u106 106),Z1497,Z1497⟩,⟨Z2418,Z6787,Z2418,Z2418⟩,⟨Z3355,Z7429,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3721,Z7649,(R u4 Z155 4)⟩,⟨Z1076,(R Z5247 u103 103),Z1076,Z1076⟩,⟨(R u4 Z1831 4),Z5962,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2722 53),Z6980,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3886,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1209,(R (R Z5435 u32 32) u96 96),Z1209,Z1209⟩,⟨(R (R Z2079 u103 103) u120 120),Z6254,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z2921 57),Z7135,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4438 u32 32) u96 96),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1374,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1374,Z1374⟩,⟨Z2278,Z6570,Z2278,Z2278⟩,⟨(R u128 Z3084 128),Z7280,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z888,(R (R Z4660 u112 112) u120 120),Z888,Z888⟩,⟨(R u78 Z1543 78),(R (R Z5712 u103 103) u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u46 Z2465 46),Z6833,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3422,Z7456,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3762,Z7694,(R u68 Z172 68)⟩,⟨Z1115,(R (R Z5294 u112 112) u120 120),Z1115,Z1115⟩,⟨Z1871,Z6038,Z1871,Z1871⟩,⟨(R u117 Z2743 117),Z7014,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4198,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R Z5504 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2143 46),Z6326,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2944 121),Z7183,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4457 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1397,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1397,Z1397⟩,⟨(R Z2345 u110 110),Z6662,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7333,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z944,Z5083,Z944,Z944⟩,⟨Z1590,(R Z5744 u103 103),Z1590,Z1590⟩,⟨Z2583,Z6895,Z2583,Z2583⟩,⟨Z3501,Z7499,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3531,Z7506,(R u1 Z9 1)⟩,⟨Z958,(R (R (R Z5116 u32 32) u96 96) u103 103),Z958,Z958⟩,⟨(R Z1601 u96 96),(R Z5755 u106 106),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2605,Z6904,Z2605,Z2605⟩⟩,⟨⟨(R u1 Z180 1),Z3780,Z7707,(R u1 Z180 1)⟩,⟨Z1120,(R Z5320 u112 112),Z1120,Z1120⟩,⟨(R u117 Z1907 117),Z6054,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2749 117),Z7024,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4222,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R (R Z5513 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2154 46),Z6354,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2950 57),Z7190,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4462 u32 32) u96 96),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1420 u32 32),(R (R (R Z5633 u32 32) u96 96) u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 Z2351 46),Z6702,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u128 Z3197 128),Z7350,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3583,Z7555,(R u65 Z29 65)⟩,⟨(R u4 Z989 4),(R (R Z5141 u103 103) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1734,(R (R Z5779 u106 106) u120 120),Z1734,Z1734⟩,⟨Z2660,Z6927,Z2660,Z2660⟩⟩,⟨⟨(R Z253 u14 14),Z3832,Z7766,(R Z253 u14 14)⟩,⟨Z1155,(R (R Z5351 u32 32) u96 96),Z1155,Z1155⟩,⟨Z1969,Z6122,Z1969,Z1969⟩,⟨(R u117 Z2787 117),Z7070,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z540 u79 79),Z4316,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1325,(R Z5559 u112 112),Z1325,Z1325⟩,⟨Z2224,Z6426,Z2224,Z2224⟩,⟨(R u57 Z3002 57),Z7217,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4520 u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1471,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1471,Z1471⟩,⟨Z2407,Z6754,Z2407,Z2407⟩,⟨(R u128 (R (R Z3312 u96 96) u120 120) 128),Z7411,(R u128 (R (R Z3312 u96 96) u120 120) 128),(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3649,Z7620,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5235 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1805,(R Z5838 u112 112),Z1805,Z1805⟩,⟨Z2683,Z6950,Z2683,Z2683⟩⟩,⟨⟨Z334,Z3874,Z7810,Z334⟩,⟨Z1180,(R (R Z5399 u112 112) u120 120),Z1180,Z1180⟩,⟨Z2033,Z6194,Z2033,Z2033⟩,⟨(R u117 Z2845 117),Z7109,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1349,(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),Z1349,Z1349⟩,⟨Z2247,Z6510,Z2247,Z2247⟩,⟨(R u121 Z3040 121),Z7252,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4600,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1507,Z5681,Z1507,Z1507⟩,⟨(R (R Z2448 u103 103) u112 112),Z6797,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3376,Z7438,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3735,Z7667,(R u68 Z161 68)⟩,⟨Z1093,(R Z5263 u103 103),Z1093,Z1093⟩,⟨(R u4 Z1838 4),Z5982,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),Z6995,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4126,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5440 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u57 Z2086 57),Z6286,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2929 57),Z7142,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1381,(R (R Z5617 u32 32) u96 96),Z1381,Z1381⟩,⟨(R Z2293 u112 112),Z6602,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u128 Z3091 128),Z7295,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z911,Z4686,Z911,Z911⟩,⟨Z1553,(R Z5724 u103 103),Z1553,Z1553⟩,⟨Z2507,Z6857,Z2507,Z2507⟩,⟨Z3462,Z7466,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3546,Z7512,(R u1 Z14 1)⟩,⟨Z967,(R (R (R Z5120 u32 32) u96 96) u112 112),Z967,Z967⟩,⟨Z1659,(R (R Z5761 u106 106) u112 112),Z1659,Z1659⟩,⟨Z2609,Z6908,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z207 65),Z3789,Z7730,(R u65 Z207 65)⟩,⟨Z1125,(R Z5330 u106 106),Z1125,Z1125⟩,⟨Z1928,Z6070,Z1928,Z1928⟩,⟨(R u53 Z2754 53),Z7038,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z436,Z4258,Z436,Z436⟩,⟨Z1300,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1300,Z1300⟩,⟨Z2198,Z6370,Z2198,Z2198⟩,⟨(R u57 Z2954 57),Z7194,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4467 u32 32) u96 96),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1430,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1430,Z1430⟩,⟨(R u46 Z2359 46),Z6718,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R Z3232 u64 64),Z7385,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,Z7568,(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),(R Z5149 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1760 u106 106),(R Z5796 u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2666,Z6933,Z2666,Z2666⟩⟩,⟨⟨Z264,Z3840,Z7782,Z264⟩,⟨Z1161,(R Z5367 u103 103),Z1161,Z1161⟩,⟨(R Z1974 u110 110),Z6138,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2806,Z7075,Z2806,Z2806⟩⟩,⟨⟨(R Z545 u79 79),Z4346,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1330,(R (R Z5589 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2233,Z6454,Z2233,Z2233⟩,⟨(R u57 Z3012 57),Z7227,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4542 u103 103),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1475,(R (R Z5659 u103 103) u120 120),Z1475,Z1475⟩,⟨(R u15 Z2411 15),Z6761,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),Z7418,(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3684,Z7638,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5239 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1816 u103 103),(R (R Z5849 u112 112) u120 120),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2713 u120 120),Z6968,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u4 Z341 4),Z3879,Z7825,(R u4 Z341 4)⟩,⟨Z1189,Z5410,Z1189,Z1189⟩,⟨Z2047,Z6210,Z2047,Z2047⟩,⟨Z2878,Z7123,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1366,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1366,Z1366⟩,⟨Z2256,Z6526,Z2256,Z2256⟩,⟨(R Z3073 u64 64),Z7260,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4644,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5685,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z6809,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3385,Z7444,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3741,Z7675,(R u68 Z165 68)⟩,⟨Z1104,(R (R Z5270 u106 106) u112 112),Z1104,Z1104⟩,⟨(R u68 Z1854 68),Z5998,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),Z7003,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4137 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1239 57),(R Z5467 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z6302,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),Z7165,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4449 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1389,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1389,Z1389⟩,⟨Z2321,Z6622,Z2321,Z2321⟩,⟨Z3098,Z7301,Z3098,Z3098⟩⟩,⟨⟨Z916,(R (R Z5060 u32 32) u96 96),Z916,Z916⟩,⟨(R u15 Z1567 15),(R Z5731 u103 103),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6872,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3488,Z7472,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,Z7525,(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R (R Z5124 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1694 65),(R Z5766 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z6912,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z214 65),Z3803,Z7739,(R u65 Z214 65)⟩,⟨Z1129,(R (R Z5343 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u46 Z1939 46),Z6082,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2758 53),Z7044,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4264 u32 32) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1311,(R Z5521 u103 103),Z1311,Z1311⟩,⟨Z2215,Z6390,Z2215,Z2215⟩,⟨(R u121 Z2974 121),Z7199,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4480,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1442 u96 96),(R (R Z5641 u32 32) u96 96),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u46 (R Z2370 u14 14) 46),Z6725,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3237,Z7400,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3599,Z7582,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5165 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1764 u106 106),(R Z5817 u112 112),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2670,Z6937,Z2670,Z2670⟩⟩,⟨⟨Z281,Z3859,Z7789,Z281⟩,⟨Z1166,(R Z5374 u106 106),Z1166,Z1166⟩,⟨Z1984,Z6158,Z1984,Z1984⟩,⟨(R u53 Z2810 53),Z7080,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4372 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1336,(R (R Z5593 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2237,Z6474,Z2237,Z2237⟩,⟨(R u121 Z3026 121),Z7233,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4560 u106 106),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1487,(R Z5664 u106 106),Z1487,Z1487⟩,⟨Z2415,Z6782,Z2415,Z2415⟩,⟨Z3351,Z7425,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3716,Z7645,(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R (R Z5244 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1825 4),Z5923,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2717 u120 120),Z6975,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u4 Z351 4),Z3883,Z7840,(R u4 Z351 4)⟩,⟨Z1205,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1205,Z1205⟩,⟨Z2056,Z6234,Z2056,Z2056⟩,⟨(R u57 Z2914 57),Z7131,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4434 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1370,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1370,Z1370⟩,⟨Z2267,Z6546,Z2267,Z2267⟩,⟨(R Z3077 u64 64),Z7272,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z882,(R Z4656 u112 112),Z882,Z882⟩,⟨(R u78 Z1534 78),(R Z5704 u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2459,Z6823,Z2459,Z2459⟩,⟨Z3417,Z7453,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3758,Z7685,(R u68 Z169 68)⟩,⟨Z1110,(R Z5285 u112 112),Z1110,Z1110⟩,⟨(R u68 Z1862 68),Z6022,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),Z7009,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4152 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),(R Z5495 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2131 u106 106),Z6316,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2939 121),Z7179,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1393,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1393,Z1393⟩,⟨Z2339,Z6646,Z2339,Z2339⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7308,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z940,(R Z5078 u106 106),Z940,Z940⟩,⟨Z1571,(R (R Z5737 u103 103) u112 112),Z1571,Z1571⟩,⟨Z2576,Z6889,Z2576,Z2576⟩,⟨Z3495,Z7480,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,Z7533,(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R Z5128 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1706,(R (R Z5772 u106 106) u112 112),Z1706,Z1706⟩,⟨Z2645,Z6920,Z2645,Z2645⟩⟩,⟨⟨Z228,Z3827,Z7751,Z228⟩,⟨Z1136,(R (R Z5347 u32 32) u96 96),Z1136,Z1136⟩,⟨Z1957,Z6106,Z1957,Z1957⟩,⟨(R u53 Z2763 53),Z7050,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z493,Z4296,Z493,Z493⟩,⟨Z1317,(R (R Z5535 u103 103) u112 112),Z1317,Z1317⟩,⟨Z2220,Z6410,Z2220,Z2220⟩,⟨(R u121 Z2981 121),Z7206,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4504,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1447,(R (R Z5645 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2403,Z6734,Z2403,Z2403⟩,⟨(R u128 Z3246 128),Z7405,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3633,Z7600,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1018,(R Z5183 u120 120),Z1018,Z1018⟩,⟨Z1787,(R Z5822 u112 112),Z1787,Z1787⟩,⟨Z2677,Z6943,Z2677,Z2677⟩⟩,⟨⟨(R Z328 u79 79),Z3863,Z7803,(R Z328 u79 79)⟩,⟨Z1176,Z5387,Z1176,Z1176⟩,⟨Z2001,Z6178,Z2001,Z2001⟩,⟨(R u53 Z2820 53),Z7089,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4410,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1340,(R (R Z5597 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2241,Z6494,Z2241,Z2241⟩,⟨(R u121 Z3036 121),Z7245,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4568 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1498,(R (R Z5668 u106 106) u120 120),Z1498,Z1498⟩,⟨(R u15 Z2419 15),Z6788,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3357,Z7431,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3722,Z7655,(R u4 Z156 4)⟩,⟨Z1077,(R Z5251 u112 112),Z1077,Z1077⟩,⟨(R u4 Z1833 4),Z5966,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),Z6983,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z3923 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1211,(R (R (R Z5436 u32 32) u96 96) u112 112),Z1211,Z1211⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z6262,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2922 57),Z7137,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z624 u14 14),(R (R Z4440 u32 32) u96 96),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1375,(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),Z1375,Z1375⟩,⟨(R (R Z2289 u106 106) u112 112),Z6578,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u128 Z3085 128),Z7281,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z895,(R Z4668 u112 112),Z895,Z895⟩,⟨Z1544,(R (R Z5715 u103 103) u106 106),Z1544,Z1544⟩,⟨(R u46 Z2467 46),Z6839,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3424,Z7458,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3763,Z7695,(R u68 Z173 68)⟩,⟨Z1116,(R Z5296 u112 112),Z1116,Z1116⟩,⟨(R u53 Z1874 53),Z6042,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),Z7016,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4202 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),(R (R Z5509 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2145,Z6330,Z2145,Z2145⟩,⟨(R u121 Z2945 121),Z7185,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4458 u32 32) u96 96),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1398,(R (R Z5629 u32 32) u96 96),Z1398,Z1398⟩,⟨(R Z2346 u110 110),Z6666,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7334,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z948,(R (R Z5089 u32 32) u96 96),Z948,Z948⟩,⟨Z1592,(R Z5745 u103 103),Z1592,Z1592⟩,⟨Z2585,Z6898,Z2585,Z2585⟩,⟨Z3505,Z7501,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3534,Z7507,(R u1 Z11 1)⟩,⟨Z961,(R (R (R Z5117 u32 32) u96 96) u106 106),Z961,Z961⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5756 u106 106),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2606,Z6905,Z2606,Z2606⟩⟩,⟨⟨(R u1 Z186 1),Z3783,Z7718,(R u1 Z186 1)⟩,⟨Z1122,Z5324,Z1122,Z1122⟩,⟨(R u117 Z1914 117),Z6058,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2751 117),Z7025,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4228 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1282,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1282,Z1282⟩,⟨Z2189,Z6358,Z2189,Z2189⟩,⟨(R u57 Z2951 57),Z7191,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4464 u32 32) u96 96),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1423,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),Z1423,Z1423⟩,⟨(R u46 Z2353 46),Z6714,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u128 Z3199 128),Z7364,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,Z7559,(R u65 Z30 65)⟩,⟨(R u4 Z990 4),(R Z5142 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1735,(R Z5780 u106 106),Z1735,Z1735⟩,⟨Z2661,Z6929,Z2661,Z2661⟩⟩,⟨⟨(R Z254 u14 14),Z3833,Z7770,(R Z254 u14 14)⟩,⟨Z1157,(R Z5353 u106 106),Z1157,Z1157⟩,⟨(R Z1971 u110 110),Z6126,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2788 117),Z7071,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4318 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1326,(R (R Z5568 u112 112) u120 120),Z1326,Z1326⟩,⟨Z2225,Z6430,Z2225,Z2225⟩,⟨(R u57 Z3003 57),Z7218,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4524 u103 103),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1472,(R (R Z5651 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u15 Z2408 15),Z6755,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u128 (R (R Z3313 u96 96) u112 112) 128),Z7412,(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3651,Z7625,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1813 u103 103),(R (R Z5839 u112 112) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2690,Z6961,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z335 4),Z3875,Z7820,(R u4 Z335 4)⟩,⟨Z1181,Z5403,Z1181,Z1181⟩,⟨Z2035,Z6198,Z2035,Z2035⟩,⟨(R u117 Z2847 117),Z7115,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1358,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1358,Z1358⟩,⟨Z2248,Z6513,Z2248,Z2248⟩,⟨(R u121 Z3041 121),Z7254,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4624 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1509,Z5682,Z1509,Z1509⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6800,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3378,Z7439,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3737,Z7668,(R u68 Z162 68)⟩,⟨Z1098,(R (R Z5264 u103 103) u120 120),Z1098,Z1098⟩,⟨(R u68 Z1848 68),Z5986,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),Z6998,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4127,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5441 u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u57 Z2089 57),Z6294,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2930 121),Z7155,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4445 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1384,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1384,Z1384⟩,⟨(R (R Z2294 u106 106) u112 112),Z6606,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u128 Z3095 128),Z7296,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z913,Z4702,Z913,Z913⟩,⟨Z1564,(R (R Z5725 u103 103) u112 112),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6860,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3470,Z7468,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,Z7516,(R u1 Z15 1)⟩,⟨Z968,(R (R Z5121 u32 32) u96 96),Z968,Z968⟩,⟨(R u1 Z1663 1),(R Z5762 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,Z6909,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z208 65),Z3794,Z7735,(R u65 Z208 65)⟩,⟨Z1126,(R (R Z5340 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1931,Z6074,Z1931,Z1931⟩,⟨(R u53 Z2755 53),Z7041,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z440,(R (R Z4261 u32 32) u96 96),Z440,Z440⟩,⟨Z1302,(R (R Z5518 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2207,Z6374,Z2207,Z2207⟩,⟨(R u57 Z2955 57),Z7195,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4468 u32 32) u96 96),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1435,(R (R Z5638 u32 32) u96 96),Z1435,Z1435⟩,⟨(R u46 Z2360 46),Z6719,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R Z3233 u64 64),Z7386,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,Z7573,(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),(R (R Z5150 u106 106) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1761,(R Z5801 u112 112),Z1761,Z1761⟩,⟨Z2667,Z6934,Z2667,Z2667⟩⟩,⟨⟨(R u78 Z268 78),Z3841,Z7784,(R u78 Z268 78)⟩,⟨Z1163,(R Z5368 u103 103),Z1163,Z1163⟩,⟨(R Z1975 u110 110),Z6142,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2807 53),Z7076,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z546,Z4362,Z546,Z546⟩,⟨Z1331,(R (R Z5590 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2234,Z6462,Z2234,Z2234⟩,⟨(R u57 Z3013 57),Z7228,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4544 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1476,(R Z5660 u103 103),Z1476,Z1476⟩,⟨Z2412,Z6779,Z2412,Z2412⟩,⟨Z3331,Z7421,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3690,Z7640,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1817 u103 103),Z5854,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2714 u120 120),Z6971,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u4 Z345 4),Z3880,Z7830,(R u4 Z345 4)⟩,⟨Z1195,Z5411,Z1195,Z1195⟩,⟨Z2050,Z6213,Z2050,Z2050⟩,⟨(R Z2880 u64 64),Z7126,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1367,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1367,Z1367⟩,⟨Z2259,Z6534,Z2259,Z2259⟩,⟨(R Z3074 u64 64),Z7262,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4651 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1531,(R Z5691 u112 112),Z1531,Z1531⟩,⟨(R u46 Z2455 46),Z6819,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3412,Z7447,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3745,Z7676,(R u68 Z166 68)⟩,⟨Z1105,(R Z5272 u106 106),Z1105,Z1105⟩,⟨(R u68 Z1857 68),Z6002,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2737 117),Z7004,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z384,(R (R Z4138 u32 32) u96 96),Z384,Z384⟩,⟨(R u57 Z1242 57),(R Z5468 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z6306,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),Z7170,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4450 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1390,(R (R Z5622 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2332,Z6630,Z2332,Z2332⟩,⟨Z3102,Z7302,Z3102,Z3102⟩⟩,⟨⟨Z917,(R (R Z5075 u32 32) u96 96),Z917,Z917⟩,⟨Z1568,(R (R Z5732 u103 103) u112 112),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6875,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,Z7474,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,Z7526,(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R (R Z5125 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1698 65),(R (R Z5768 u106 106) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z6914,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z218 65),Z3806,Z7743,(R u65 Z218 65)⟩,⟨Z1130,(R (R Z5344 u32 32) u96 96),Z1130,Z1130⟩,⟨(R u46 Z1942 46),Z6090,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2759 53),Z7046,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4272 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1313,(R Z5525 u112 112),Z1313,Z1313⟩,⟨Z2216,Z6394,Z2216,Z2216⟩,⟨(R u121 Z2976 121),Z7200,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4488 u112 112),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1443 u96 96),(R (R Z5642 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u46 (R Z2372 u14 14) 46),Z6728,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨(R u128 Z3243 128),Z7401,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3601,Z7586,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),Z5170,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1765,(R Z5818 u112 112),Z1765,Z1765⟩,⟨Z2671,Z6938,Z2671,Z2671⟩⟩,⟨⟨(R u15 Z289 15),Z3860,Z7794,(R u15 Z289 15)⟩,⟨Z1167,(R Z5376 u106 106),Z1167,Z1167⟩,⟨Z1986,Z6162,Z1986,Z1986⟩,⟨(R u53 Z2817 53),Z7083,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4380 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1337,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1337,Z1337⟩,⟨Z2238,Z6481,Z2238,Z2238⟩,⟨(R u121 Z3027 121),Z7235,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4564 u106 106) u112 112),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1495,(R (R Z5665 u106 106) u112 112),Z1495,Z1495⟩,⟨(R u15 Z2416 15),Z6784,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3352,Z7426,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3718,Z7646,(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R (R Z5245 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1827 4),Z5954,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2718 u120 120),Z6976,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u4 Z352 4),Z3884,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1207 u32 32),(R (R (R Z5433 u32 32) u96 96) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z6238,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2918 57),Z7132,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4436 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1372,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1372,Z1372⟩,⟨Z2268,Z6550,Z2268,Z2268⟩,⟨(R Z3078 u64 64),Z7273,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z885,(R (R Z4657 u112 112) u120 120),Z885,Z885⟩,⟨Z1535,(R (R Z5708 u103 103) u106 106),Z1535,Z1535⟩,⟨Z2461,Z6824,Z2461,Z2461⟩,⟨Z3418,Z7454,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3760,Z7691,(R u68 Z170 68)⟩,⟨Z1113,Z5290,Z1113,Z1113⟩,⟨(R u68 Z1863 68),Z6030,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),Z7010,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4175 u120 120),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1268 121),Z5500,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2137 46),Z6318,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2942 121),Z7180,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1394,(R (R Z5626 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2342 u110 110),Z6654,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7320,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z941,Z5080,Z941,Z941⟩,⟨(R u15 Z1572 15),(R Z5740 u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2581,Z6891,Z2581,Z2581⟩,⟨Z3498,Z7481,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3577,Z7534,(R u65 Z26 65)⟩,⟨(R u4 Z984 4),(R Z5131 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1712,(R Z5774 u106 106),Z1712,Z1712⟩,⟨Z2647,Z6923,Z2647,Z2647⟩⟩,⟨⟨(R Z249 u14 14),Z3828,Z7754,(R Z249 u14 14)⟩,⟨Z1137,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1137,Z1137⟩,⟨Z1962,Z6110,Z1962,Z1962⟩,⟨(R u117 Z2784 117),Z7056,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4309,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1319,(R Z5536 u103 103),Z1319,Z1319⟩,⟨Z2221,Z6414,Z2221,Z2221⟩,⟨Z2999,Z7209,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z714 15),Z4506,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1450,(R (R Z5646 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2404,Z6740,Z2404,Z2404⟩,⟨(R u128 Z3247 128),Z7406,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3639,Z7602,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R (R Z5195 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1788,Z5823,Z1788,Z1788⟩,⟨Z2678,Z6944,Z2678,Z2678⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3866,Z7805,(R (R Z329 u79 79) u103 103)⟩,⟨Z1177,Z5388,Z1177,Z1177⟩,⟨Z2003,Z6182,Z2003,Z2003⟩,⟨(R u53 Z2821 53),Z7093,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4414,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1341,(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),Z1341,Z1341⟩,⟨Z2242,Z6497,Z2242,Z2242⟩,⟨(R u121 Z3037 121),Z7248,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4572 u106 106),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1499,(R Z5669 u106 106),Z1499,Z1499⟩,⟨(R u15 Z2420 15),Z6790,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3359,Z7432,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3726,Z7657,(R u4 Z157 4)⟩,⟨Z1087,(R (R Z5258 u103 103) u106 106),Z1087,Z1087⟩,⟨(R u4 Z1834 4),Z5970,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),Z6986,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3963,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1229 u96 96),(R (R Z5437 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z6266,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2926 57),Z7138,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1377,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1377,Z1377⟩,⟨(R (R Z2290 u106 106) u112 112),Z6581,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3086,Z7284,Z3086,Z3086⟩⟩,⟨⟨Z897,Z4674,Z897,Z897⟩,⟨(R u78 Z1545 78),(R Z5717 u103 103),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u46 Z2469 46),Z6843,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3428,Z7459,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3775,Z7699,(R u68 Z174 68)⟩,⟨Z1117,(R Z5297 u112 112),Z1117,Z1117⟩,⟨(R u53 Z1885 53),Z6046,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2745 117),Z7019,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4204 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2147 46),Z6338,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2946,Z7186,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4459 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1415 u32 32),(R (R Z5630 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2347,Z6677,Z2347,Z2347⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7335,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z950,(R (R Z5102 u32 32) u96 96),Z950,Z950⟩,⟨Z1594,(R Z5746 u103 103),Z1594,Z1594⟩,⟨Z2598,Z6901,Z2598,Z2598⟩,⟨Z3527,Z7502,Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30992 ok30992)
